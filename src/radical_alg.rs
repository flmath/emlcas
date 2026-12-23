use crate::algebraic::{try_algebraic_integration, verify_on_real_domain};
use crate::ast::Expr;
use crate::num::{BigRat, GaussRat};
use crate::poly::{RecRat, TowerEnv, UniPoly, VarId, VarKind};
use crate::risch::LiouvilleObstruction;
use crate::risch_normalize::expr_has_var;
use crate::spde_rde::solve_risch_de_exact;

/// Outcome of integrating an expression containing simple-radical / algebraic curve extensions `y^q = P(x)`
/// (including fractional-log exponentials `exp((p/q)*ln(P(x)))` isolated from EML trees by `rischNormalize`).
#[derive(Clone, Debug)]
pub enum RadicalOutcome {
    Integrable(Expr),
    NonElementary {
        integrable_part: Expr,
        residual: Expr,
        obstruction: LiouvilleObstruction,
    },
    Unhandled,
}

/// Unified Algebraic Radical & Simple-Radical Trager Engine:
/// 1. Attempts curve rationalization & pseudo-elliptic reductions (`algebraic.rs`: genus-0 Euler, shifted sqrts,
///    nested secant radicals, binomial radicals, palindromic quartics, order-3 biquadratic torsion, and IBP).
/// 2. Runs Kummer / Trager Simple-Radical Algebraic Function Field Decomposition in `Q(i)(x)[y] / (y^q - P(x))`:
///    - Rationalizes arbitrary radical denominators `1 / (A(x) + B(x)*y + ...)` via `ext_gcd` mod `Y^q - P(x)`,
///    - Integrates the `y^0` rational component via Risch + Lazard-Rioboo-Trager,
///    - Solves each Kummer eigenspace `r_j(x) * y^j` (`1 <= j < q`) via the exact Kummer RDE
///      `g_j'(x) + (j * P'(x) / (q * P(x))) * g_j(x) = r_j(x)` using FriCAS's `solve_risch_de_exact` (`spde_rde.rs`)!
///    - Applies Trager algebraic Hermite reduction and certifies non-elementarity whenever a nonzero
///      holomorphic differential of the first kind remains on a curve `y^2 = P(x)` of genus `g >= 1`!
pub fn integrate_radical_or_curve(expr: &Expr) -> RadicalOutcome {
    // Stage 1: Curve rationalization + pseudo-elliptic torsion + transcendental-radical IBP
    if let Some(anti) = try_algebraic_integration(expr) {
        return RadicalOutcome::Integrable(anti);
    }

    // Stage 2: Kummer / Trager Simple-Radical Field `K(x)[y] / (y^q - P(x))`
    if let Some(outcome) = try_simple_radical_trager(expr) {
        return outcome;
    }

    RadicalOutcome::Unhandled
}

/// Detect whether `expr` lives purely in a simple radical extension `Q(i)(x)[y] / (y^q - P(x))` (`2 <= q <= 6`)
/// where `P(x)` is a rational/polynomial function of `x` alone, and run Kummer-Trager integration!
fn try_simple_radical_trager(expr: &Expr) -> Option<RadicalOutcome> {
    let mut env = TowerEnv::new();
    let var_x = env.add_var(VarKind::MainVar);

    // Collect all fractional powers `(base_expr, p, q)` depending on `x`
    let mut rads: Vec<(Expr, i64, usize)> = Vec::new();
    if !collect_pure_x_radicals(expr, &mut rads) || rads.is_empty() {
        return None;
    }

    // Unify all radicals sharing the same base `P(x)` under common root index `q = lcm(q_i)` (`2 <= q <= 6`)
    let base_expr = rads[0].0.clone();
    let base_rat = expr_to_base_rat(&base_expr, var_x)?;
    if base_rat.is_zero() || base_rat.is_constant_in_env(&env) {
        return None;
    }
    let mut q_lcm = 1usize;
    for (b, _, qi) in &rads {
        let br = expr_to_base_rat(b, var_x)?;
        if br != base_rat {
            return None;
        }
        q_lcm = lcm_usize(q_lcm, *qi);
        if q_lcm > 6 {
            return None;
        }
    }
    if q_lcm < 2 {
        return None;
    }

    // Represent `expr` as an exact element `sum_{j=0}^{q-1} r_j(x) * y^j` in `Q(i)(x)[y] / (y^q - base_rat(x))`!
    let elem = eval_in_kummer_field(expr, &base_rat, q_lcm, var_x)?;

    let y_expr = if q_lcm == 2 {
        Expr::Sqrt(Box::new(base_rat.to_expr(&env)))
    } else {
        Expr::pow(base_rat.to_expr(&env), Expr::rat(1, q_lcm as i64))
    };

    let mut total_anti = Expr::zero();
    let mut total_residual = Expr::zero();
    let mut obstructions: Vec<LiouvilleObstruction> = Vec::new();

    // Component `j = 0`: pure rational function `r_0(x) in Q(i)(x)` -> integrate via `dissolve_expr` (includes `RootSumLog`!)
    if !elem.coeffs[0].is_zero() {
        let r0_expr = elem.coeffs[0].to_expr(&env);
        let dec0 = crate::risch::dissolve_expr(&r0_expr);
        if !dec0.residual_rat.is_zero() {
            return None;
        }
        total_anti = Expr::add(total_anti, dec0.integrable_part);
    }

    // Components `1 <= j < q`: Kummer eigenspaces `r_j(x) * y^j` where `D(y^j) = (j * P'(x) / (q * P(x))) * y^j`!
    let dp_over_p = &base_rat.deriv(&env) / &base_rat;
    for j in 1..q_lcm {
        let rj = &elem.coeffs[j];
        if rj.is_zero() {
            continue;
        }
        let y_pow_expr = if j == 1 {
            y_expr.clone()
        } else {
            Expr::pow(y_expr.clone(), Expr::int(j as i64))
        };

        let factor_jq = RecRat::from_gauss(GaussRat::from_rat(BigRat::new_i64(
            j as i64,
            q_lcm as i64,
        )));
        let f_kummer = &dp_over_p * &factor_jq;

        // 1. Exact Kummer RDE test (`g_j'(x) + (j/(q)*P'/P) * g_j(x) = r_j(x)`) via FriCAS SPDE/RDE solver!
        if let Some(gj_sol) = solve_risch_de_exact(&f_kummer, rj, var_x, &env) {
            let term_anti = Expr::mul(gj_sol.to_expr(&env), y_pow_expr);
            total_anti = Expr::add(total_anti, term_anti);
            continue;
        }

        // 2. Trager Kummer Hermite Reduction: peel all repeated normal & ramified poles of `r_j(x) * y^j`!
        let (hermite_gj, rem_rj) = kummer_hermite_reduce(rj, &base_rat, j, q_lcm, var_x, &env);
        if !hermite_gj.is_zero() {
            total_anti = Expr::add(
                total_anti,
                Expr::mul(hermite_gj.to_expr(&env), y_pow_expr.clone()),
            );
        }

        if rem_rj.is_zero() {
            continue;
        }

        // 3. Check Holomorphic 1-Form Non-Elementarity Certificate on Hyperelliptic / Elliptic Curves `y^2 = P(x)`!
        if let Some(obs) =
            certify_holomorphic_hyperelliptic_obstruction(&rem_rj, &base_rat, j, q_lcm, var_x, &env)
        {
            let rem_term = Expr::mul(rem_rj.to_expr(&env), y_pow_expr);
            total_residual = Expr::add(total_residual, rem_term);
            obstructions.push(obs);
        } else {
            return None;
        }
    }

    if total_residual.is_zero() {
        if crate::eml_transform::verify_antideriv_complex(expr, &total_anti)
            || verify_on_real_domain(expr, &total_anti)
        {
            return Some(RadicalOutcome::Integrable(total_anti));
        }
        return None;
    }

    let obs = obstructions.into_iter().next()?;
    Some(RadicalOutcome::NonElementary {
        integrable_part: total_anti,
        residual: total_residual,
        obstruction: obs,
    })
}

/// Element `sum_{j=0}^{q-1} coeffs[j] * y^j` of `Q(i)(x)[y] / (y^q - P(x))`.
#[derive(Clone, Debug)]
struct KummerElem {
    coeffs: Vec<RecRat>,
}

impl KummerElem {
    fn zero(q: usize) -> Self {
        Self {
            coeffs: vec![RecRat::zero(); q],
        }
    }

    fn from_rat(r: RecRat, q: usize) -> Self {
        let mut coeffs = vec![RecRat::zero(); q];
        coeffs[0] = r;
        Self { coeffs }
    }

    fn neg(&self) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|c| -c.clone()).collect(),
        }
    }

    fn add(&self, rhs: &Self) -> Self {
        Self {
            coeffs: self
                .coeffs
                .iter()
                .zip(rhs.coeffs.iter())
                .map(|(a, b)| a + b)
                .collect(),
        }
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self {
            coeffs: self
                .coeffs
                .iter()
                .zip(rhs.coeffs.iter())
                .map(|(a, b)| a - b)
                .collect(),
        }
    }

    fn mul(&self, rhs: &Self, p_rad: &RecRat) -> Self {
        let q = self.coeffs.len();
        let mut out = vec![RecRat::zero(); q];
        for i in 0..q {
            if self.coeffs[i].is_zero() {
                continue;
            }
            for j in 0..q {
                if rhs.coeffs[j].is_zero() {
                    continue;
                }
                let prod = &self.coeffs[i] * &rhs.coeffs[j];
                if i + j < q {
                    out[i + j] = &out[i + j] + &prod;
                } else {
                    out[i + j - q] = &out[i + j - q] + &(&prod * p_rad);
                }
            }
        }
        Self { coeffs: out }
    }

    /// Exact algebraic inverse in `K(x)[Y] / (Y^q - P(x))` via Extended Euclidean GCD over `K(x)[Y]`!
    fn inv(&self, p_rad: &RecRat) -> Option<Self> {
        let q = self.coeffs.len();
        let a_poly = UniPoly::from_coeffs(self.coeffs.clone());
        if a_poly.is_zero() {
            return None;
        }
        let mut mod_coeffs = vec![RecRat::zero(); q + 1];
        mod_coeffs[0] = -p_rad.clone();
        mod_coeffs[q] = RecRat::one();
        let mod_poly = UniPoly::from_coeffs(mod_coeffs);

        let (g, s_inv, _) = a_poly.ext_gcd(&mod_poly);
        if g.deg() != Some(0) {
            return None;
        }
        let rem = s_inv.div_rem(&mod_poly).1;
        let mut coeffs = vec![RecRat::zero(); q];
        for (j, c) in rem.coeffs.into_iter().enumerate() {
            if j < q {
                coeffs[j] = c;
            }
        }
        Some(Self { coeffs })
    }

    fn pow_i32(&self, exp: i32, p_rad: &RecRat) -> Option<Self> {
        let q = self.coeffs.len();
        if exp == 0 {
            return Some(Self::from_rat(RecRat::one(), q));
        }
        let mut base = if exp > 0 {
            self.clone()
        } else {
            self.inv(p_rad)?
        };
        let mut e = exp.unsigned_abs();
        let mut acc = Self::from_rat(RecRat::one(), q);
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&base, p_rad);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base, p_rad);
            }
        }
        Some(acc)
    }
}

fn collect_pure_x_radicals(e: &Expr, out: &mut Vec<(Expr, i64, usize)>) -> bool {
    match e {
        Expr::Rat(_) | Expr::ConstI | Expr::Var => true,
        Expr::ConstE | Expr::ConstPi => false,
        Expr::Exp(_) | Expr::Ln(_) | Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_)
        | Expr::Sinh(_) | Expr::Cosh(_) | Expr::Tanh(_) | Expr::Asin(_) | Expr::Acos(_)
        | Expr::Atan(_) | Expr::Eml(_, _) | Expr::RootSumLog { .. } | Expr::RootSumRat { .. } => {
            !expr_has_var(e)
        }
        Expr::Neg(a) => collect_pure_x_radicals(a, out),
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(|t| collect_pure_x_radicals(t, out)),
        Expr::Sub(a, b) | Expr::Div(a, b) => {
            collect_pure_x_radicals(a, out) && collect_pure_x_radicals(b, out)
        }
        Expr::Sqrt(a) => {
            if !expr_has_var(a) {
                return true;
            }
            let mut inner_rads = Vec::new();
            if !collect_pure_x_radicals(a, &mut inner_rads) || !inner_rads.is_empty() {
                return false;
            }
            out.push(((**a).clone(), 1, 2));
            true
        }
        Expr::Pow(a, b) => {
            let Expr::Rat(r) = &**b else {
                return false;
            };
            if r.is_integer() {
                return collect_pure_x_radicals(a, out);
            }
            if !expr_has_var(a) {
                return true;
            }
            let mut inner_rads = Vec::new();
            if !collect_pure_x_radicals(a, &mut inner_rads) || !inner_rads.is_empty() {
                return false;
            }
            let (Some(p), Some(q)) = (r.num().to_i64(), r.den().to_i64()) else {
                return false;
            };
            if q <= 1 || q > 6 {
                return false;
            }
            out.push(((**a).clone(), p, q as usize));
            true
        }
    }
}

fn expr_to_base_rat(e: &Expr, var_x: VarId) -> Option<RecRat> {
    match e {
        Expr::Rat(r) => Some(RecRat::from_gauss(GaussRat::from_rat(r.clone()))),
        Expr::ConstI => Some(RecRat::from_gauss(GaussRat::i())),
        Expr::Var => Some(RecRat::var(var_x)),
        Expr::Neg(a) => Some(-expr_to_base_rat(a, var_x)?),
        Expr::Add(v) => {
            let mut acc = RecRat::zero();
            for item in v {
                acc = &acc + &expr_to_base_rat(item, var_x)?;
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(&expr_to_base_rat(a, var_x)? - &expr_to_base_rat(b, var_x)?),
        Expr::Mul(v) => {
            let mut acc = RecRat::one();
            for item in v {
                acc = &acc * &expr_to_base_rat(item, var_x)?;
            }
            Some(acc)
        }
        Expr::Div(a, b) => {
            let rb = expr_to_base_rat(b, var_x)?;
            if rb.is_zero() {
                None
            } else {
                Some(&expr_to_base_rat(a, var_x)? / &rb)
            }
        }
        Expr::Pow(a, b) => {
            let Expr::Rat(r) = &**b else { return None };
            let k = r.to_i64()?;
            if !(-32..=32).contains(&k) {
                return None;
            }
            let base = expr_to_base_rat(a, var_x)?;
            Some(base.pow_i32(k as i32))
        }
        _ => None,
    }
}

fn eval_in_kummer_field(
    e: &Expr,
    base_rat: &RecRat,
    q: usize,
    var_x: VarId,
) -> Option<KummerElem> {
    match e {
        Expr::Rat(r) => Some(KummerElem::from_rat(
            RecRat::from_gauss(GaussRat::from_rat(r.clone())),
            q,
        )),
        Expr::ConstI => Some(KummerElem::from_rat(RecRat::from_gauss(GaussRat::i()), q)),
        Expr::Var => Some(KummerElem::from_rat(RecRat::var(var_x), q)),
        Expr::Neg(a) => Some(eval_in_kummer_field(a, base_rat, q, var_x)?.neg()),
        Expr::Add(v) => {
            let mut acc = KummerElem::zero(q);
            for item in v {
                acc = acc.add(&eval_in_kummer_field(item, base_rat, q, var_x)?);
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(
            eval_in_kummer_field(a, base_rat, q, var_x)?
                .sub(&eval_in_kummer_field(b, base_rat, q, var_x)?),
        ),
        Expr::Mul(v) => {
            let mut acc = KummerElem::from_rat(RecRat::one(), q);
            for item in v {
                acc = acc.mul(&eval_in_kummer_field(item, base_rat, q, var_x)?, base_rat);
            }
            Some(acc)
        }
        Expr::Div(a, b) => {
            let num = eval_in_kummer_field(a, base_rat, q, var_x)?;
            let den = eval_in_kummer_field(b, base_rat, q, var_x)?;
            let inv_den = den.inv(base_rat)?;
            Some(num.mul(&inv_den, base_rat))
        }
        Expr::Sqrt(a) => {
            if !expr_has_var(a) {
                return None;
            }
            let br = expr_to_base_rat(a, var_x)?;
            if br != *base_rat || q % 2 != 0 {
                return None;
            }
            let step = q / 2;
            let mut coeffs = vec![RecRat::zero(); q];
            coeffs[step] = RecRat::one();
            Some(KummerElem { coeffs })
        }
        Expr::Pow(a, b) => {
            let Expr::Rat(r) = &**b else { return None };
            if r.is_integer() {
                let k = r.to_i64()?;
                if !(-32..=32).contains(&k) {
                    return None;
                }
                let inner = eval_in_kummer_field(a, base_rat, q, var_x)?;
                return inner.pow_i32(k as i32, base_rat);
            }
            let br = expr_to_base_rat(a, var_x)?;
            if br != *base_rat {
                return None;
            }
            let p_num = r.num().to_i64()?;
            let q_den = r.den().to_i64()? as usize;
            if q % q_den != 0 {
                return None;
            }
            let total_exp = (p_num as i32) * ((q / q_den) as i32);
            let mut y_gen = vec![RecRat::zero(); q];
            y_gen[1] = RecRat::one();
            let y_elem = KummerElem { coeffs: y_gen };
            y_elem.pow_i32(total_exp, base_rat)
        }
        _ => None,
    }
}

/// Trager Kummer Algebraic Hermite Reduction (`intalg.spad` / Blake Part II §4):
/// Reduces `r_j(x) * y^j` (`y^q = P(x)`, `P` polynomial) modulo `D(g_j(x) * y^j)` so that
/// `r_j(x) = (g_j'(x) + (j/q)*(P'/P)*g_j(x)) + rem_rj(x)` where `rem_rj(x)` has at most simple poles!
fn kummer_hermite_reduce(
    rj: &RecRat,
    p_rat: &RecRat,
    j: usize,
    q: usize,
    var_x: VarId,
    env: &TowerEnv,
) -> (RecRat, RecRat) {
    let (p_num, p_den) = UniPoly::split_rat(p_rat, var_x);
    if p_den.deg() != Some(0) || p_num.deg().unwrap_or(0) == 0 {
        return (RecRat::zero(), rj.clone());
    }
    let p_poly = p_num;
    let dp_poly = p_poly.partial_deriv();
    let jq = RecRat::from_gauss(GaussRat::from_rat(BigRat::new_i64(j as i64, q as i64)));

    let mut cur = rj.clone();
    let mut g_acc = RecRat::zero();

    // Peel repeated poles `V^m` (`m >= 2`) from `den(cur)`:
    // Note two cases for squarefree factor `V` of multiplicity `m >= 2` in `den(cur)`:
    // - If `gcd(V, P) == 1`: `D(B / V^{m-1} * y^j)` has top pole `-(m - 1) * B * V' / V^m * y^j` (`gcd(U * V', V) == 1`)!
    // - If `V | P` (ramified pole, assuming `P` squarefree so `P = V * P_cof`):
    //   `D(B / V^{m-1} * y^j)` has top pole `(-(m - 1) + j/q) * B * V' / V^m * y^j` (since `-(m - 1) + j/q != 0` for `1 <= j < q`)!
    for _pass in 0..16 {
        let (a_u, b_u) = UniPoly::split_rat(&cur, var_x);
        let sqf = b_u.squarefree_yun();
        let Some((v_raw, m)) = sqf.into_iter().filter(|(_, k)| *k >= 2).max_by_key(|(_, k)| *k) else {
            break;
        };
        if v_raw.deg().unwrap_or(0) == 0 {
            break;
        }

        // Split `v_raw` into `v_ram = gcd(v_raw, p_poly)` and `v_unram = v_raw / v_ram`
        let v_ram = v_raw.gcd(&p_poly);
        let (v_fac, is_ramified) = if v_ram.deg().unwrap_or(0) > 0 {
            (v_ram, true)
        } else {
            (v_raw, false)
        };

        // Compute `u_cof = b_u / v_fac^m`
        let mut vm = UniPoly::one();
        for _ in 0..m {
            vm = vm.mul(&v_fac);
        }
        let (u_cof, rem_chk) = b_u.div_rem(&vm);
        if !rem_chk.is_zero() {
            break;
        }
        let dv = v_fac.partial_deriv();
        let u_dv = u_cof.mul(&dv);
        let (g_chk, s_bez, _) = u_dv.ext_gcd(&v_fac);
        if g_chk.deg() != Some(0) {
            break;
        }

        // `s_bez * (u_cof * V') === 1 (mod V)`
        let b_mod = s_bez.mul(&a_u).div_rem(&v_fac).1;
        let coeff_pole = if is_ramified {
            &RecRat::from_i64(-((m - 1) as i64)) + &jq
        } else {
            RecRat::from_i64(-((m - 1) as i64))
        };
        if coeff_pole.is_zero() {
            break;
        }
        let b_scaled = b_mod.scale(&coeff_pole.inv());
        let mut vm1 = UniPoly::one();
        for _ in 0..(m - 1) {
            vm1 = vm1.mul(&v_fac);
        }
        let dg_step = &b_scaled.to_rec_rat(var_x) / &vm1.to_rec_rat(var_x);
        let f_kummer = &(&dp_poly.to_rec_rat(var_x) / &p_poly.to_rec_rat(var_x)) * &jq;
        let deriv_step = &dg_step.deriv(env) + &(&f_kummer * &dg_step);

        g_acc = &g_acc + &dg_step;
        cur = &cur - &deriv_step;
    }

    (g_acc, cur)
}

/// Certify non-elementarity via Liouville / Trager's Holomorphic Differential Criterion:
/// On a squarefree curve `y^2 = P(x)` of degree `d >= 3` (genus `g = floor((d - 1) / 2) >= 1`),
/// any differential `rem_r(x) * y dx = (N(x) / P(x)) * sqrt(P(x)) dx = (N(x) / sqrt(P(x))) dx`
/// where `N(x)` is a nonzero polynomial with `deg(N) <= g - 1` is everywhere holomorphic (zero residues
/// at all finite and infinite places) and therefore provably has NO elementary antiderivative!
fn certify_holomorphic_hyperelliptic_obstruction(
    rem_r: &RecRat,
    p_rat: &RecRat,
    j: usize,
    q: usize,
    var_x: VarId,
    env: &TowerEnv,
) -> Option<LiouvilleObstruction> {
    if q != 2 || j != 1 || rem_r.is_zero() {
        return None;
    }
    let (p_num, p_den) = UniPoly::split_rat(p_rat, var_x);
    if p_den.deg() != Some(0) {
        return None;
    }
    // Check `P(x)` is squarefree of degree `d >= 3` => genus `g = (d - 1) / 2 >= 1`
    let d = p_num.deg()?;
    if d < 3 || p_num.gcd(&p_num.partial_deriv()).deg() != Some(0) {
        return None;
    }
    let genus = (d - 1) / 2;

    // Express `rem_r(x) * P(x) = N(x)` (since `(N(x) / P(x)) * sqrt(P(x)) = N(x) / sqrt(P(x))`!)
    let n_rat = rem_r * p_rat;
    let (n_poly, n_den) = UniPoly::split_rat(&n_rat, var_x);
    if n_den.deg() != Some(0) || n_poly.is_zero() {
        return None;
    }
    let deg_n = n_poly.deg().unwrap_or(0);
    if deg_n <= genus - 1 {
        let p_str = p_rat.to_expr(env).to_sympy();
        let n_str = n_poly.to_rec_rat(var_x).to_expr(env).to_sympy();
        return Some(LiouvilleObstruction::AlgebraicRadicalObstruction {
            radical: format!("sqrt({})", p_str),
            reason: format!(
                "reduces via Trager algebraic Hermite reduction to nonzero holomorphic 1-form ({}) / sqrt({}) dx on genus-{} curve y^2 = {} (zero residues everywhere; non-elementary by Liouville's Theorem)",
                n_str, p_str, genus, p_str
            ),
        });
    }
    None
}

fn lcm_usize(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        return 1;
    }
    let mut x = a;
    let mut y = b;
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    (a / x) * b
}
