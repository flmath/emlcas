use std::collections::{BTreeMap, HashMap};
use crate::ast::Expr;
use crate::eml_transform::recover_radicals_from_explog;
use crate::num::{BigInt, BigRat, Complex64, GaussRat};
use crate::poly::{RecPoly, RecRat, TowerEnv, VarId, VarKind};

/// Output of FriCAS `rischNormalize` (`intef.spad` / Risch Structure Theorem) on an `{exp, ln}` expression.
#[derive(Clone, Debug)]
pub struct NormalizedExpr {
    /// Rewritten expression where:
    /// - Commensurable exponentials (`e^x`, `e^(x/2)`, `e^(3x/2)`) share a common base `exp(x/2)`,
    /// - Dependent exponentials (`exp(x + 2*ln(x))`) are expanded to `x^2 * exp(x)`,
    /// - Dependent logarithms (`ln(x^2 * exp(x))`) are expanded to `x + 2*ln(x)`,
    /// - Fractional-log exponentials (`exp((p/q)*ln(u))`) are isolated as explicit radicals `u^(p/q)`.
    pub expr: Expr,
    /// Number of dependent `exp`/`ln` kernels collapsed or rescaled during normalization.
    pub dependencies_resolved: usize,
    /// Whether any algebraic radicals (`u^(p/q)` with `q >= 2` depending on `x`) remain.
    pub has_radicals: bool,
}

#[derive(Clone, Debug)]
struct KernelRecord {
    is_exp: bool,
    /// For `ln(u)`: `u_expr = u`, `deriv = D(u)/u`.
    /// For `exp(a)`: `u_expr = a`, `deriv = D(a)`.
    arg_expr: Expr,
    deriv_rat: RecRat,
    /// Tower variable ID of `ln(u)` or `exp(a)`.
    var_id: VarId,
}

/// Apply FriCAS-style `rischNormalize` (Risch Structure Theorem over `{exp, ln}`) to canonicalize
/// all exponential and logarithmic kernels into an algebraically independent tower, while isolating
/// any fractional-power radicals `u^(p/q)`.
pub fn risch_normalize(input: &Expr) -> NormalizedExpr {
    // Pass 1: Peel obvious rational-log terms inside `exp(...)` and lower trig/hyperbolic/eml
    let lowered = recover_radicals_from_explog(&input.lower_to_explog());

    // Pass 2: Unify commensurable exponential arguments (e.g. `exp(x)`, `exp(x/2)`, `exp(3*x/2)` -> powers of `exp(x/2)`)
    let (commensurable_unified, mut resolved) = unify_commensurable_exponentials(&lowered);

    // Pass 3: Risch Structure Theorem differential Q-linear dependency elimination across `ln` and `exp`
    let mut normalizer = StructureNormalizer::new();
    let final_expr = normalizer.normalize_rec(&commensurable_unified);
    resolved += normalizer.resolved_count;
    let has_radicals = expr_has_var_radical(&final_expr);

    NormalizedExpr {
        expr: final_expr,
        dependencies_resolved: resolved,
        has_radicals,
    }
}

/// Unify commensurable exponential exponents `exp(q_1 * base), exp(q_2 * base), ...` (`q_i in Q \ {0}`)
/// into integer powers of a single common exponential `exp(base / L)` where `L = lcm(den(q_i))`.
fn unify_commensurable_exponentials(expr: &Expr) -> (Expr, usize) {
    let mut exp_args = Vec::new();
    collect_var_exp_args(expr, &mut exp_args);
    if exp_args.len() < 2 {
        return (expr.clone(), 0);
    }

    // Group exponent arguments by `(rational_scale, canonical_core)`
    let mut groups: Vec<(Expr, Vec<(Expr, BigRat)>)> = Vec::new();
    for arg in exp_args {
        let (q, core) = split_rational_multiple(&arg);
        if q.is_zero() {
            continue;
        }
        if let Some((_, list)) = groups.iter_mut().find(|(c, _)| *c == core) {
            if !list.iter().any(|(orig, _)| *orig == arg) {
                list.push((arg, q));
            }
        } else {
            groups.push((core, vec![(arg, q)]));
        }
    }

    let mut replacements: HashMap<Expr, (Expr, i64)> = HashMap::new();
    let mut resolved = 0usize;
    for (core, list) in groups {
        // Compute LCM of all denominators `den(q_i)`
        let mut lcm_den = BigInt::one();
        let mut any_non_int = false;
        for (_, q) in &list {
            if !q.den().is_one() {
                any_non_int = true;
            }
            let g = BigInt::gcd(&lcm_den, q.den());
            lcm_den = &lcm_den.div_rem(&g).0 * q.den();
        }
        if !any_non_int && list.len() < 2 {
            continue;
        }
        let Some(l_i64) = lcm_den.to_i64() else { continue };
        if l_i64 <= 0 || l_i64 > 64 {
            continue;
        }
        if l_i64 == 1 && list.len() < 2 {
            continue;
        }
        let base_arg = if l_i64 == 1 {
            core.clone()
        } else {
            Expr::div(core.clone(), Expr::int(l_i64))
        };
        let base_exp = Expr::exp(base_arg);
        for (orig_arg, q) in list {
            let scaled = &q * &BigRat::from_i64(l_i64);
            if let Some(power) = scaled.to_i64() {
                if power != 1 || Expr::exp(orig_arg.clone()) != base_exp {
                    if Expr::exp(orig_arg.clone()) != base_exp {
                        resolved += 1;
                    }
                    replacements.insert(orig_arg, (base_exp.clone(), power));
                }
            }
        }
    }

    if replacements.is_empty() {
        return (expr.clone(), 0);
    }
    (apply_exp_replacements(expr, &replacements), resolved)
}

fn collect_var_exp_args(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Exp(a) => {
            collect_var_exp_args(a, out);
            if expr_has_var(a) && !out.contains(a) {
                out.push((**a).clone());
            }
        }
        Expr::Ln(a) | Expr::Neg(a) | Expr::Sqrt(a) => collect_var_exp_args(a, out),
        Expr::Add(v) | Expr::Mul(v) => {
            for item in v {
                collect_var_exp_args(item, out);
            }
        }
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            collect_var_exp_args(a, out);
            collect_var_exp_args(b, out);
        }
        _ => {}
    }
}

fn split_rational_multiple(e: &Expr) -> (BigRat, Expr) {
    match e {
        Expr::Neg(a) => {
            let (q, core) = split_rational_multiple(a);
            (-q, core)
        }
        Expr::Div(a, b) => {
            if let Expr::Rat(d) = &**b {
                if !d.is_zero() {
                    let (q, core) = split_rational_multiple(a);
                    return (&q / d, core);
                }
            }
            (BigRat::one(), e.clone())
        }
        Expr::Mul(v) => {
            let mut coeff = BigRat::one();
            let mut rest = Vec::new();
            for item in v {
                if let Expr::Rat(r) = item {
                    coeff = &coeff * r;
                } else {
                    rest.push(item.clone());
                }
            }
            if rest.is_empty() {
                (BigRat::one(), e.clone())
            } else {
                let core = rest.into_iter().fold(Expr::one(), Expr::mul);
                (coeff, core)
            }
        }
        _ => (BigRat::one(), e.clone()),
    }
}

fn apply_exp_replacements(e: &Expr, rep: &HashMap<Expr, (Expr, i64)>) -> Expr {
    match e {
        Expr::Exp(a) => {
            let na = apply_exp_replacements(a, rep);
            if let Some((base_exp, power)) = rep.get(&na) {
                return Expr::pow(base_exp.clone(), Expr::int(*power));
            }
            if let Some((base_exp, power)) = rep.get(a.as_ref()) {
                return Expr::pow(base_exp.clone(), Expr::int(*power));
            }
            Expr::exp(na)
        }
        Expr::Ln(a) => Expr::ln(apply_exp_replacements(a, rep)),
        Expr::Neg(a) => Expr::neg(apply_exp_replacements(a, rep)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(apply_exp_replacements(a, rep))),
        Expr::Add(v) => v
            .iter()
            .fold(Expr::zero(), |acc, t| Expr::add(acc, apply_exp_replacements(t, rep))),
        Expr::Sub(a, b) => Expr::sub(apply_exp_replacements(a, rep), apply_exp_replacements(b, rep)),
        Expr::Mul(v) => v
            .iter()
            .fold(Expr::one(), |acc, f| Expr::mul(acc, apply_exp_replacements(f, rep))),
        Expr::Div(a, b) => Expr::div(apply_exp_replacements(a, rep), apply_exp_replacements(b, rep)),
        Expr::Pow(a, b) => Expr::pow(apply_exp_replacements(a, rep), apply_exp_replacements(b, rep)),
        other => other.clone(),
    }
}

struct StructureNormalizer {
    env: TowerEnv,
    var_x: VarId,
    kernels: Vec<KernelRecord>,
    const_map: HashMap<Expr, VarId>,
    resolved_count: usize,
}

impl StructureNormalizer {
    fn new() -> Self {
        let mut env = TowerEnv::new();
        // Pre-allocate `ConstE` and `ConstPi` before `MainVar` so `VarId` ordering `constants < x < kernels` holds!
        let mut const_map = HashMap::new();
        let ve = env.add_var(VarKind::ConstParam {
            name: "e".into(),
            expr: Expr::ConstE,
        });
        const_map.insert(Expr::ConstE, ve);
        let vpi = env.add_var(VarKind::ConstParam {
            name: "pi".into(),
            expr: Expr::ConstPi,
        });
        const_map.insert(Expr::ConstPi, vpi);
        let var_x = env.add_var(VarKind::MainVar);
        Self {
            env,
            var_x,
            kernels: Vec::new(),
            const_map,
            resolved_count: 0,
        }
    }

    fn normalize_rec(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI | Expr::Var => e.clone(),
            Expr::Neg(a) => Expr::neg(self.normalize_rec(a)),
            Expr::Add(v) => {
                let mut acc = Expr::zero();
                for t in v {
                    acc = Expr::add(acc, self.normalize_rec(t));
                }
                acc
            }
            Expr::Sub(a, b) => {
                let na = self.normalize_rec(a);
                let nb = self.normalize_rec(b);
                Expr::sub(na, nb)
            }
            Expr::Mul(v) => {
                let mut acc = Expr::one();
                for f in v {
                    acc = Expr::mul(acc, self.normalize_rec(f));
                }
                acc
            }
            Expr::Div(a, b) => {
                let na = self.normalize_rec(a);
                let nb = self.normalize_rec(b);
                Expr::div(na, nb)
            }
            Expr::Pow(a, b) => {
                let na = self.normalize_rec(a);
                let nb = self.normalize_rec(b);
                Expr::pow(na, nb)
            }
            Expr::Sqrt(a) => {
                let na = self.normalize_rec(a);
                Expr::Pow(Box::new(na), Box::new(Expr::rat(1, 2)))
            }
            Expr::Ln(a) => {
                let na = self.normalize_rec(a);
                if !expr_has_var(&na) {
                    return Expr::ln(na);
                }
                self.normalize_ln(na)
            }
            Expr::Exp(a) => {
                let na = self.normalize_rec(a);
                if !expr_has_var(&na) {
                    return Expr::exp(na);
                }
                self.normalize_exp(na)
            }
            other => other.clone(),
        }
    }

    /// Try to represent a radical-free normalized `Expr` in the current `RecRat` tower.
    fn try_to_rec_rat(&self, e: &Expr) -> Option<RecRat> {
        match e {
            Expr::Rat(q) => Some(RecRat::from_gauss(GaussRat::from_rat(q.clone()))),
            Expr::ConstI => Some(RecRat::from_gauss(GaussRat::i())),
            Expr::ConstE => self.const_map.get(&Expr::ConstE).map(|&v| RecRat::var(v)),
            Expr::ConstPi => self.const_map.get(&Expr::ConstPi).map(|&v| RecRat::var(v)),
            Expr::Var => Some(RecRat::var(self.var_x)),
            Expr::Neg(a) => Some(-self.try_to_rec_rat(a)?),
            Expr::Add(v) => {
                let mut acc = RecRat::zero();
                for t in v {
                    acc = &acc + &self.try_to_rec_rat(t)?;
                }
                Some(acc)
            }
            Expr::Sub(a, b) => Some(&self.try_to_rec_rat(a)? - &self.try_to_rec_rat(b)?),
            Expr::Mul(v) => {
                let mut acc = RecRat::one();
                for f in v {
                    acc = &acc * &self.try_to_rec_rat(f)?;
                }
                Some(acc)
            }
            Expr::Div(a, b) => {
                let rb = self.try_to_rec_rat(b)?;
                if rb.is_zero() {
                    None
                } else {
                    Some(&self.try_to_rec_rat(a)? / &rb)
                }
            }
            Expr::Pow(a, b) => {
                if let Expr::Rat(q) = &**b {
                    if let Some(k) = q.to_i64() {
                        if (-32..=32).contains(&k) {
                            let base = self.try_to_rec_rat(a)?;
                            if !base.is_zero() || k > 0 {
                                return Some(base.pow_i32(k as i32));
                            }
                        }
                    }
                }
                None
            }
            Expr::Ln(a) => {
                for kr in &self.kernels {
                    if !kr.is_exp && kr.arg_expr == **a {
                        return Some(RecRat::var(kr.var_id));
                    }
                }
                None
            }
            Expr::Exp(a) => {
                for kr in &self.kernels {
                    if kr.is_exp && kr.arg_expr == **a {
                        return Some(RecRat::var(kr.var_id));
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Risch Structure Theorem check for `ln(u)`:
    /// Tests whether `D(u)/u = sum_k c_k * deriv_k` (`c_k in Q`) over existing kernels!
    fn normalize_ln(&mut self, u: Expr) -> Expr {
        // Exact duplicate check first
        for kr in &self.kernels {
            if !kr.is_exp && kr.arg_expr == u {
                return Expr::ln(u);
            }
        }
        let Some(u_rat) = self.try_to_rec_rat(&u) else {
            return Expr::ln(u);
        };
        if u_rat.is_zero() {
            return Expr::ln(u);
        }
        let du_over_u = &u_rat.deriv(&self.env) / &u_rat;

        let basis: Vec<RecRat> = self.kernels.iter().map(|k| k.deriv_rat.clone()).collect();
        if let Some(q_coeffs) = solve_q_linear_combination(&du_over_u, &basis) {
            // Verify constant shift `C = ln(u) - sum_k q_k * kernel_log_equiv_k`!
            // Build `prod_part` from integer powers so `u / prod_part` gives exact constant `c0`!
            if let Some(rewritten) = self.reconstruct_dependent_ln(&u, &u_rat, &q_coeffs) {
                self.resolved_count += 1;
                return rewritten;
            }
        }

        // Independent logarithmic kernel: adjoin to tower!
        let expr_ln = Expr::ln(u.clone());
        let vid = self.env.add_var(VarKind::Log {
            arg: u_rat,
            deriv: du_over_u.clone(),
            expr: expr_ln.clone(),
        });
        self.kernels.push(KernelRecord {
            is_exp: false,
            arg_expr: u,
            deriv_rat: du_over_u,
            var_id: vid,
        });
        expr_ln
    }

    fn reconstruct_dependent_ln(&self, u: &Expr, u_rat: &RecRat, q_coeffs: &[BigRat]) -> Option<Expr> {
        // Check if all coefficients are integers so `u * prod (exp_k)^(-q_k) * prod (u_j)^(-q_j)` is an exact constant in `RecRat`!
        let mut ratio = u_rat.clone();
        let mut symbolic_sum = Expr::zero();
        for (kr, q) in self.kernels.iter().zip(q_coeffs.iter()) {
            if q.is_zero() {
                continue;
            }
            let ki = q.to_i64()?;
            if !(-24..=24).contains(&ki) {
                return None;
            }
            let factor_rat = if kr.is_exp {
                RecRat::var(kr.var_id)
            } else {
                self.try_to_rec_rat(&kr.arg_expr)?
            };
            ratio = &ratio / &factor_rat.pow_i32(ki as i32);

            let term_sym = if kr.is_exp {
                Expr::mul(Expr::Rat(q.clone()), kr.arg_expr.clone())
            } else {
                Expr::mul(Expr::Rat(q.clone()), Expr::ln(kr.arg_expr.clone()))
            };
            symbolic_sum = Expr::add(symbolic_sum, term_sym);
        }

        // `ratio` must be a non-zero constant in `Q(i)` (or `e^m`)!
        let const_ln = if let Some(g) = ratio.as_const_gauss() {
            if g.is_one() {
                Expr::zero()
            } else if g.im.is_zero() && !g.re.is_neg() {
                Expr::ln(Expr::Rat(g.re.clone()))
            } else {
                let cand = Expr::add(
                    Expr::ln(gauss_to_ast(g)),
                    symbolic_sum.clone(),
                );
                if same_principal_branch(&Expr::ln(u.clone()), &cand) {
                    return Some(cand);
                }
                return None;
            }
        } else {
            return None;
        };

        let cand = Expr::add(const_ln, symbolic_sum);
        if same_principal_branch(&Expr::ln(u.clone()), &cand) {
            Some(cand)
        } else {
            None
        }
    }

    /// Risch Structure Theorem check for `exp(a)`:
    /// Tests whether `D(a) = sum_k c_k * deriv_k` (`c_k in Q`) over existing kernels!
    fn normalize_exp(&mut self, a: Expr) -> Expr {
        for kr in &self.kernels {
            if kr.is_exp && kr.arg_expr == a {
                return Expr::exp(a);
            }
        }
        let Some(a_rat) = self.try_to_rec_rat(&a) else {
            return Expr::exp(a);
        };
        let da = a_rat.deriv(&self.env);

        let basis: Vec<RecRat> = self.kernels.iter().map(|k| k.deriv_rat.clone()).collect();
        if let Some(q_coeffs) = solve_q_linear_combination(&da, &basis) {
            if let Some(rewritten) = self.reconstruct_dependent_exp(&a, &a_rat, &q_coeffs) {
                self.resolved_count += 1;
                return rewritten;
            }
        }

        // Independent exponential kernel: adjoin to tower!
        let expr_exp = Expr::exp(a.clone());
        let vid = self.env.add_var(VarKind::Exp {
            arg: a_rat,
            arg_deriv: da.clone(),
            expr: expr_exp.clone(),
        });
        self.kernels.push(KernelRecord {
            is_exp: true,
            arg_expr: a,
            deriv_rat: da,
            var_id: vid,
        });
        expr_exp
    }

    fn reconstruct_dependent_exp(&self, a: &Expr, a_rat: &RecRat, q_coeffs: &[BigRat]) -> Option<Expr> {
        // `a - sum_j q_j * ln(u_j) - sum_k r_k * a_k = C` (constant!)
        // Check that all exponential coefficients `r_k` are integers (commensurable ones were already unified in Pass 2),
        // while logarithmic coefficients `q_j` may be arbitrary rationals `p_j / d_j` (producing algebraic radicals `u_j^(p_j/d_j)`)!
        let mut rem_rat = a_rat.clone();
        let mut prod_expr = Expr::one();
        for (kr, q) in self.kernels.iter().zip(q_coeffs.iter()) {
            if q.is_zero() {
                continue;
            }
            if kr.is_exp {
                let ki = q.to_i64()?;
                if !(-24..=24).contains(&ki) {
                    return None;
                }
                let ak_rat = self.try_to_rec_rat(&kr.arg_expr)?;
                rem_rat = &rem_rat - &(&RecRat::from_gauss(GaussRat::from_rat(q.clone())) * &ak_rat);
                prod_expr = Expr::mul(
                    prod_expr,
                    Expr::pow(Expr::exp(kr.arg_expr.clone()), Expr::int(ki)),
                );
            } else {
                rem_rat = &rem_rat
                    - &(&RecRat::from_gauss(GaussRat::from_rat(q.clone())) * &RecRat::var(kr.var_id));
                prod_expr = Expr::mul(
                    prod_expr,
                    Expr::pow(kr.arg_expr.clone(), Expr::Rat(q.clone())),
                );
            }
        }

        // `rem_rat` must be constant (`D(rem_rat) == 0`)!
        if !rem_rat.deriv(&self.env).is_zero() {
            return None;
        }
        let c_factor = if rem_rat.is_zero() {
            Expr::one()
        } else if let Some(g) = rem_rat.as_const_gauss() {
            Expr::exp(gauss_to_ast(g))
        } else {
            return None;
        };

        let cand = Expr::mul(c_factor, prod_expr);
        if same_principal_branch(&Expr::exp(a.clone()), &cand) {
            Some(cand)
        } else {
            None
        }
    }
}

/// Exact Risch Structure Theorem linear solver over `Q`:
/// Decides whether `target in span_Q(basis[0], ..., basis[m-1])` in the differential field `K`,
/// returning `Some(vec![q_0, ..., q_{m-1}])` (`q_k in Q`) if and only if an exact `Q`-linear relation holds!
pub fn solve_q_linear_combination(target: &RecRat, basis: &[RecRat]) -> Option<Vec<BigRat>> {
    if target.is_zero() {
        return Some(vec![BigRat::zero(); basis.len()]);
    }
    if basis.is_empty() {
        return None;
    }

    // Clear common denominator `D = lcm` (or product reduced by pairwise GCD) of `target.den` and `basis[k].den`
    let mut common_den = target.den.clone();
    for b in basis {
        if !b.is_zero() {
            let g = RecPoly::gcd(&common_den, &b.den);
            let q = b.den.exact_div(&g)?;
            common_den = &common_den * &q;
        }
    }

    let scale_num = |r: &RecRat| -> Option<RecPoly> {
        if r.is_zero() {
            Some(RecPoly::zero())
        } else {
            let mult = common_den.exact_div(&r.den)?;
            Some(&r.num * &mult)
        }
    };

    let target_poly = scale_num(target)?;
    let basis_polys: Vec<RecPoly> = basis.iter().map(scale_num).collect::<Option<Vec<_>>>()?;

    // Collect sparse monomial vectors `Vec<(VarId, usize)> -> GaussRat`
    let mut all_monomials: BTreeMap<Vec<(VarId, usize)>, usize> = BTreeMap::new();
    let mut target_map = BTreeMap::new();
    flatten_rec_poly(&target_poly, &mut Vec::new(), &mut target_map);
    for mon in target_map.keys() {
        let next_id = all_monomials.len();
        all_monomials.entry(mon.clone()).or_insert(next_id);
    }
    let mut basis_maps = Vec::with_capacity(basis.len());
    for bp in &basis_polys {
        let mut m = BTreeMap::new();
        flatten_rec_poly(bp, &mut Vec::new(), &mut m);
        for mon in m.keys() {
            let next_id = all_monomials.len();
            all_monomials.entry(mon.clone()).or_insert(next_id);
        }
        basis_maps.push(m);
    }

    // Build real rational matrix `A * q = rhs` of size `(2 * num_monomials) x m` over `BigRat`
    // (splitting `re` and `im` ensures `q_k in Q` strictly, never `Q(i) \ Q`!)
    let num_mons = all_monomials.len();
    let m = basis.len();
    let num_rows = 2 * num_mons;
    let mut aug = vec![vec![BigRat::zero(); m + 1]; num_rows];

    for (mon, &row_base) in &all_monomials {
        if let Some(gt) = target_map.get(mon) {
            aug[2 * row_base][m] = gt.re.clone();
            aug[2 * row_base + 1][m] = gt.im.clone();
        }
        for (col, bm) in basis_maps.iter().enumerate() {
            if let Some(gb) = bm.get(mon) {
                aug[2 * row_base][col] = gb.re.clone();
                aug[2 * row_base + 1][col] = gb.im.clone();
            }
        }
    }

    // Exact Gauss-Jordan RREF over `BigRat`
    let mut pivot_row = 0usize;
    let mut pivot_col_for_row = Vec::new();
    for col in 0..m {
        let Some(found) = (pivot_row..num_rows).find(|&r| !aug[r][col].is_zero()) else {
            continue;
        };
        aug.swap(pivot_row, found);
        let inv_piv = BigRat::one() / aug[pivot_row][col].clone();
        for c in col..=m {
            aug[pivot_row][c] = &aug[pivot_row][c] * &inv_piv;
        }
        for r in 0..num_rows {
            if r != pivot_row && !aug[r][col].is_zero() {
                let factor = aug[r][col].clone();
                for c in col..=m {
                    let sub = &factor * &aug[pivot_row][c];
                    aug[r][c] = &aug[r][c] - &sub;
                }
            }
        }
        pivot_col_for_row.push((pivot_row, col));
        pivot_row += 1;
    }

    // Consistency check: every non-pivot row must have `rhs == 0`
    for row in aug.iter().skip(pivot_row) {
        if !row[m].is_zero() {
            return None;
        }
    }

    let mut sol = vec![BigRat::zero(); m];
    for (r, col) in pivot_col_for_row {
        sol[col] = aug[r][m].clone();
    }
    Some(sol)
}

fn flatten_rec_poly(
    p: &RecPoly,
    prefix: &mut Vec<(VarId, usize)>,
    out: &mut BTreeMap<Vec<(VarId, usize)>, GaussRat>,
) {
    match p {
        RecPoly::Const(g) => {
            if !g.is_zero() {
                let mut key = prefix.clone();
                key.sort_by_key(|&(v, _)| v);
                out.insert(key, g.clone());
            }
        }
        RecPoly::Poly { var, coeffs } => {
            for (deg, c) in coeffs.iter().enumerate() {
                if c.is_zero() {
                    continue;
                }
                if deg > 0 {
                    prefix.push((*var, deg));
                }
                flatten_rec_poly(c, prefix, out);
                if deg > 0 {
                    prefix.pop();
                }
            }
        }
    }
}

fn gauss_to_ast(g: &GaussRat) -> Expr {
    if g.im.is_zero() {
        Expr::Rat(g.re.clone())
    } else if g.re.is_zero() {
        Expr::mul(Expr::Rat(g.im.clone()), Expr::ConstI)
    } else {
        Expr::add(
            Expr::Rat(g.re.clone()),
            Expr::mul(Expr::Rat(g.im.clone()), Expr::ConstI),
        )
    }
}

fn same_principal_branch(a: &Expr, b: &Expr) -> bool {
    let pts = [
        Complex64::new(0.37, 0.05),
        Complex64::new(0.61, -0.04),
        Complex64::new(1.23, 0.03),
    ];
    let mut ok = 0;
    for z in pts {
        let (Some(va), Some(vb)) = (a.eval_complex(z), b.eval_complex(z)) else {
            continue;
        };
        if !va.is_finite() || !vb.is_finite() {
            continue;
        }
        if va.sub(vb).norm() > 1e-8 * (1.0 + va.norm() + vb.norm()) {
            return false;
        }
        ok += 1;
    }
    ok >= 2
}

pub fn expr_has_var(e: &Expr) -> bool {
    match e {
        Expr::Var => true,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => false,
        Expr::Neg(a)
        | Expr::Exp(a)
        | Expr::Ln(a)
        | Expr::Sqrt(a)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sinh(a)
        | Expr::Cosh(a)
        | Expr::Tanh(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => expr_has_var(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(expr_has_var),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            expr_has_var(a) || expr_has_var(b)
        }
        Expr::RootSumLog { log_coeffs, .. } => log_coeffs.iter().any(expr_has_var),
        Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
            num_coeffs.iter().any(expr_has_var) || den_coeffs.iter().any(expr_has_var)
        }
    }
}

pub fn expr_has_var_radical(e: &Expr) -> bool {
    match e {
        Expr::Sqrt(a) => expr_has_var(a),
        Expr::Pow(a, b) => {
            let is_frac = matches!(&**b, Expr::Rat(q) if !q.is_integer()) && expr_has_var(a);
            is_frac || expr_has_var_radical(a) || expr_has_var_radical(b)
        }
        Expr::Neg(a)
        | Expr::Exp(a)
        | Expr::Ln(a)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sinh(a)
        | Expr::Cosh(a)
        | Expr::Tanh(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => expr_has_var_radical(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(expr_has_var_radical),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Eml(a, b) => {
            expr_has_var_radical(a) || expr_has_var_radical(b)
        }
        _ => false,
    }
}
