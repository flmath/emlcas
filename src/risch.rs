use std::collections::{BTreeMap, HashMap};
use crate::ast::Expr;
use crate::num::{BigInt, BigRat, Complex64, GaussRat};
use crate::poly::{RecPoly, RecRat, TowerEnv, UniPoly, VarId, VarKind};

/// Mathematical proof certificate explaining why an irreducible kernel has no elementary antiderivative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiouvilleObstruction {
    RothsteinTragerNonConstantRoot {
        generator: String,
        fraction: String,
        resultant_factor: String,
    },
    RdeNoSolution {
        generator: String,
        mode: i32,
        equation: String,
        canonical_residual: String,
    },
    LogPolynomialUnintegrableCoeff {
        generator: String,
        degree: usize,
        reason: String,
    },
    AlgebraicRadicalObstruction {
        radical: String,
        reason: String,
    },
}

impl std::fmt::Display for LiouvilleObstruction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LiouvilleObstruction::RothsteinTragerNonConstantRoot {
                generator,
                fraction,
                resultant_factor,
            } => write!(
                f,
                "Rothstein-Trager resultant over {} for ({}) has non-constant root factor ({}) = 0 (D(root) != 0); by Liouville's Theorem no logarithmic extension can cancel this pole.",
                generator, fraction, resultant_factor
            ),
            LiouvilleObstruction::RdeNoSolution {
                generator,
                mode,
                equation,
                canonical_residual,
            } => write!(
                f,
                "Risch Differential Equation ({}) for {}^{} has no rational solution in the base field; reduces modulo exact derivatives to canonical non-integrable kernel ({}).",
                equation, generator, mode, canonical_residual
            ),
            LiouvilleObstruction::LogPolynomialUnintegrableCoeff {
                generator,
                degree,
                reason,
            } => write!(
                f,
                "Logarithmic polynomial term {}^{} cannot be reduced by Liouville's Theorem: {}.",
                generator, degree, reason
            ),
            LiouvilleObstruction::AlgebraicRadicalObstruction { radical, reason } => write!(
                f,
                "Algebraic radical ({}) has no elementary antiderivative: {}.",
                radical, reason
            ),
        }
    }
}

/// Complete quotient decomposition `f = D(integrable_part) + residual` in `K_n`.
#[derive(Clone, Debug)]
pub struct TowerDecomposition {
    pub env: TowerEnv,
    pub var_x: VarId,
    pub input_rat: RecRat,
    pub integrable_part: Expr,
    pub residual_rat: RecRat,
    pub residual_expr: Expr,
    pub obstructions: Vec<LiouvilleObstruction>,
}

/// Phase 3: Regular Differential Tower Builder using Risch's Structure Theorem.
pub struct TowerBuilder {
    pub env: TowerEnv,
    pub var_x: Option<VarId>,
    const_cache: HashMap<Expr, RecRat>,
}

impl TowerBuilder {
    pub fn new() -> Self {
        Self {
            env: TowerEnv::new(),
            var_x: None,
            const_cache: HashMap::new(),
        }
    }

    /// Build a regular differential tower `C(x)(theta_1, ..., theta_n)` for `expr` (already lowered to exp-log).
    /// First collects all constant parameters (`D(c) = 0`) so their `VarId`s strictly precede `var_x`,
    /// then adds `var_x` (`D(x) = 1`), and finally adds algebraically independent `theta_k` extensions.
    pub fn build(expr: &Expr) -> Result<(TowerEnv, VarId, RecRat), LiouvilleObstruction> {
        let lowered = expr.lower_to_explog();
        let mut builder = Self::new();
        builder.collect_constants(&lowered)?;
        let vx = builder.env.add_var(VarKind::MainVar);
        builder.var_x = Some(vx);
        let f_rat = builder.lift_expr(&lowered)?;
        Ok((builder.env, vx, f_rat))
    }

    fn expr_has_var(e: &Expr) -> bool {
        match e {
            Expr::Var => true,
            Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => false,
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
            | Expr::Atan(a)
            | Expr::Sqrt(a) => Self::expr_has_var(a),
            Expr::Add(v) | Expr::Mul(v) => v.iter().any(Self::expr_has_var),
            Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
                Self::expr_has_var(a) || Self::expr_has_var(b)
            }
            Expr::RootSumLog { log_coeffs, .. } => log_coeffs.iter().any(Self::expr_has_var),
            Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
                num_coeffs.iter().any(Self::expr_has_var)
                    || den_coeffs.iter().any(Self::expr_has_var)
            }
        }
    }

    fn register_const_expr(&mut self, e: &Expr) -> RecRat {
        if let Some(r) = self.const_cache.get(e) {
            return r.clone();
        }
        let r = match e {
            Expr::Rat(q) => RecRat::from_gauss(GaussRat::from_rat(q.clone())),
            Expr::ConstI => RecRat::from_gauss(GaussRat::i()),
            Expr::Neg(a) => -self.register_const_expr(a),
            Expr::Add(v) => {
                let mut acc = RecRat::zero();
                for item in v {
                    acc = &acc + &self.register_const_expr(item);
                }
                acc
            }
            Expr::Sub(a, b) => &self.register_const_expr(a) - &self.register_const_expr(b),
            Expr::Mul(v) => {
                let mut acc = RecRat::one();
                for item in v {
                    acc = &acc * &self.register_const_expr(item);
                }
                acc
            }
            Expr::Div(a, b) => &self.register_const_expr(a) / &self.register_const_expr(b),
            Expr::Pow(a, b) => {
                if let Expr::Rat(q) = &**b {
                    if let Some(k) = q.to_i64() {
                        if (-64..=64).contains(&k) {
                            let base = self.register_const_expr(a);
                            return base.pow_i32(k as i32);
                        }
                    }
                }
                let name = format!("c{}", self.env.vars.len());
                let vid = self.env.add_var(VarKind::ConstParam { name, expr: e.clone() });
                RecRat::var(vid)
            }
            Expr::Exp(inner) => {
                if inner.is_zero() {
                    RecRat::one()
                } else if let Expr::Ln(arg) = &**inner {
                    self.register_const_expr(arg)
                } else if let Expr::Rat(q) = &**inner {
                    if let Some(k) = q.to_i64() {
                        if (-16..=16).contains(&k) && k != 1 {
                            let base_e = self.register_const_expr(&Expr::ConstE);
                            return base_e.pow_i32(k as i32);
                        }
                    }
                    let name = format!("c{}", self.env.vars.len());
                    let vid = self.env.add_var(VarKind::ConstParam { name, expr: e.clone() });
                    RecRat::var(vid)
                } else {
                    let name = format!("c{}", self.env.vars.len());
                    let vid = self.env.add_var(VarKind::ConstParam { name, expr: e.clone() });
                    RecRat::var(vid)
                }
            }
            Expr::Ln(inner) => {
                if inner.is_one() {
                    RecRat::zero()
                } else if **inner == Expr::ConstE {
                    RecRat::one()
                } else {
                    let name = format!("c{}", self.env.vars.len());
                    let vid = self.env.add_var(VarKind::ConstParam { name, expr: e.clone() });
                    RecRat::var(vid)
                }
            }
            Expr::ConstE => {
                let vid = self.env.add_var(VarKind::ConstParam {
                    name: "e".into(),
                    expr: Expr::ConstE,
                });
                RecRat::var(vid)
            }
            Expr::ConstPi => {
                let vid = self.env.add_var(VarKind::ConstParam {
                    name: "pi".into(),
                    expr: Expr::ConstPi,
                });
                RecRat::var(vid)
            }
            _ => {
                let name = format!("c{}", self.env.vars.len());
                let vid = self.env.add_var(VarKind::ConstParam { name, expr: e.clone() });
                RecRat::var(vid)
            }
        };
        self.const_cache.insert(e.clone(), r.clone());
        r
    }

    fn collect_constants(&mut self, e: &Expr) -> Result<(), LiouvilleObstruction> {
        if !Self::expr_has_var(e) {
            self.register_const_expr(e);
            return Ok(());
        }
        match e {
            Expr::Var | Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => {}
            Expr::Neg(a) | Expr::Exp(a) | Expr::Ln(a) | Expr::Sqrt(a) => {
                // In `exp(c + f(x))`, also pre-register constant additive parts so `e^c` is available before `var_x`!
                if let Expr::Exp(inner) = e {
                    self.collect_exp_constant_shift(inner);
                }
                self.collect_constants(a)?;
            }
            Expr::Add(v) | Expr::Mul(v) => {
                for item in v {
                    self.collect_constants(item)?;
                }
            }
            Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
                self.collect_constants(a)?;
                self.collect_constants(b)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn collect_exp_constant_shift(&mut self, u: &Expr) {
        match u {
            Expr::Add(v) => {
                for item in v {
                    if !Self::expr_has_var(item) {
                        self.register_const_expr(&Expr::exp(item.clone()));
                    }
                }
            }
            Expr::Sub(a, b) => {
                if !Self::expr_has_var(a) {
                    self.register_const_expr(&Expr::exp((**a).clone()));
                }
                if !Self::expr_has_var(b) {
                    self.register_const_expr(&Expr::exp(Expr::neg((**b).clone())));
                }
            }
            _ => {}
        }
    }

    fn ensure_const_after_x(&mut self, e: &Expr) -> RecRat {
        if let Some(r) = self.const_cache.get(e) {
            return r.clone();
        }
        if let Expr::Rat(q) = e {
            return RecRat::from_gauss(GaussRat::from_rat(q.clone()));
        }
        if *e == Expr::ConstI {
            return RecRat::from_gauss(GaussRat::i());
        }
        // Check if it evaluates to an already-registered constant combination
        match e {
            Expr::Neg(a) => -self.ensure_const_after_x(a),
            Expr::Add(v) => {
                let mut acc = RecRat::zero();
                for t in v {
                    acc = &acc + &self.ensure_const_after_x(t);
                }
                acc
            }
            Expr::Sub(a, b) => &self.ensure_const_after_x(a) - &self.ensure_const_after_x(b),
            Expr::Mul(v) => {
                let mut acc = RecRat::one();
                for t in v {
                    acc = &acc * &self.ensure_const_after_x(t);
                }
                acc
            }
            Expr::Div(a, b) => &self.ensure_const_after_x(a) / &self.ensure_const_after_x(b),
            _ => {
                // Note: constant parameter added dynamically still has VarKind::ConstParam (D = 0)!
                let name = format!("c{}", self.env.vars.len());
                let vid = self.env.add_var(VarKind::ConstParam { name, expr: e.clone() });
                let r = RecRat::var(vid);
                self.const_cache.insert(e.clone(), r.clone());
                r
            }
        }
    }

    fn lift_expr(&mut self, e: &Expr) -> Result<RecRat, LiouvilleObstruction> {
        if !Self::expr_has_var(e) {
            return Ok(self.ensure_const_after_x(e));
        }
        match e {
            Expr::Var => Ok(RecRat::var(self.var_x.unwrap())),
            Expr::Rat(q) => Ok(RecRat::from_gauss(GaussRat::from_rat(q.clone()))),
            Expr::ConstI => Ok(RecRat::from_gauss(GaussRat::i())),
            Expr::ConstE | Expr::ConstPi => Ok(self.ensure_const_after_x(e)),
            Expr::Neg(a) => Ok(-self.lift_expr(a)?),
            Expr::Add(v) => {
                let mut acc = RecRat::zero();
                for item in v {
                    acc = &acc + &self.lift_expr(item)?;
                }
                Ok(acc)
            }
            Expr::Sub(a, b) => Ok(&self.lift_expr(a)? - &self.lift_expr(b)?),
            Expr::Mul(v) => {
                let mut acc = RecRat::one();
                for item in v {
                    acc = &acc * &self.lift_expr(item)?;
                }
                Ok(acc)
            }
            Expr::Div(a, b) => Ok(&self.lift_expr(a)? / &self.lift_expr(b)?),
            Expr::Pow(a, b) => {
                if let Expr::Rat(q) = &**b {
                    if let Some(k) = q.to_i64() {
                        if (-64..=64).contains(&k) {
                            return Ok(self.lift_expr(a)?.pow_i32(k as i32));
                        }
                    }
                    // Non-integer rational exponent u^(p/q) -> algebraic radical!
                    return Err(LiouvilleObstruction::AlgebraicRadicalObstruction {
                        radical: e.to_sympy(),
                        reason: "non-integer algebraic radical over base field".into(),
                    });
                }
                let ua = self.lift_expr(a)?;
                let ub = self.lift_expr(b)?;
                let ln_a = self.adjoin_ln(ua)?;
                self.adjoin_exp(&ub * &ln_a)
            }
            Expr::Exp(a) => {
                // Separate constant additive shifts `exp(c + v(x)) = exp(c) * exp(v(x))` first
                let u = self.lift_expr(a)?;
                self.adjoin_exp(u)
            }
            Expr::Ln(a) => {
                let u = self.lift_expr(a)?;
                self.adjoin_ln(u)
            }
            other => self.lift_expr(&other.lower_to_explog()),
        }
    }

    /// Risch's Structure Theorem check:
    /// Solve `target_deriv = sum_k q_k * basis_derivs[k]` for rational `q_k in Q`!
    fn match_q_linear_deriv(&self, target_deriv: &RecRat) -> Option<Vec<(VarId, BigRat)>> {
        if target_deriv.is_zero() {
            return Some(Vec::new());
        }
        let mut basis: Vec<(VarId, RecRat)> = Vec::new();
        for (vid, vk) in self.env.vars.iter().enumerate() {
            match vk {
                VarKind::Exp { arg_deriv, .. } => basis.push((vid, arg_deriv.clone())),
                VarKind::Log { deriv, .. } => basis.push((vid, deriv.clone())),
                _ => {}
            }
        }
        if basis.is_empty() {
            return None;
        }

        // Sample `m = basis.len()` equations at deterministic Gaussian-rational assignments of variables
        let m = basis.len();
        let num_vars = self.env.vars.len();
        let mut rows: Vec<Vec<GaussRat>> = Vec::new();
        let mut rhs: Vec<GaussRat> = Vec::new();

        for sample_idx in 0..(m + 6) {
            if rows.len() >= m + 2 {
                break;
            }
            let mut pt = Vec::with_capacity(num_vars);
            for v in 0..num_vars {
                let val = GaussRat::from_i64(((sample_idx * 7 + v * 11 + 3) % 29 + 2) as i64);
                pt.push(val);
            }
            let Some(t_val) = eval_rec_rat(target_deriv, &pt) else { continue };
            let mut row = Vec::with_capacity(m);
            let mut ok = true;
            for (_, bd) in &basis {
                if let Some(bv) = eval_rec_rat(bd, &pt) {
                    row.push(bv);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                rows.push(row);
                rhs.push(t_val);
            }
        }

        if rows.len() < m {
            return None;
        }

        let sol = solve_gauss_linear_system(&rows, &rhs, m)?;
        // Verify every coordinate `sol[k]` is a rational number in Q (`im == 0`) AND verify symbolically!
        let mut q_vec = Vec::new();
        let mut sym_check = RecRat::zero();
        for (k, g) in sol.into_iter().enumerate() {
            if !g.is_real() {
                return None;
            }
            if !g.re.is_zero() {
                let (vid, ref bd) = basis[k];
                sym_check = &sym_check + &(bd * &RecRat::from_gauss(GaussRat::from_rat(g.re.clone())));
                q_vec.push((vid, g.re));
            }
        }
        if &sym_check == target_deriv {
            Some(q_vec)
        } else {
            None
        }
    }

    fn adjoin_exp(&mut self, u: RecRat) -> Result<RecRat, LiouvilleObstruction> {
        if u.is_constant_in_env(&self.env) {
            let ce = Expr::exp(u.to_expr(&self.env));
            return Ok(self.ensure_const_after_x(&ce));
        }
        let du = u.deriv(&self.env);
        if let Some(q_comb) = self.match_q_linear_deriv(&du) {
            // Check if all coefficients are integers:
            if q_comb.iter().all(|(_, q)| q.is_integer()) {
                // Reconstruct `u_matched = sum_{i in E} p_i * arg_i + sum_{j in L} q_j * theta_j`
                // and `prod = (prod_{i in E} theta_i^{p_i}) * (prod_{j in L} arg_j^{q_j})`
                let mut u_matched = RecRat::zero();
                let mut prod = RecRat::one();
                let mut small_ints = true;
                for (vid, q) in &q_comb {
                    let Some(k) = q.to_i64() else {
                        small_ints = false;
                        break;
                    };
                    if !(-32..=32).contains(&k) {
                        small_ints = false;
                        break;
                    }
                    let gq = RecRat::from_i64(k);
                    match &self.env.vars[*vid] {
                        VarKind::Exp { arg, .. } => {
                            u_matched = &u_matched + &(arg * &gq);
                            prod = &prod * &RecRat::var(*vid).pow_i32(k as i32);
                        }
                        VarKind::Log { arg, .. } => {
                            u_matched = &u_matched + &(&RecRat::var(*vid) * &gq);
                            prod = &prod * &arg.pow_i32(k as i32);
                        }
                        _ => unreachable!(),
                    }
                }
                if small_ints {
                    let c_rem = &u - &u_matched;
                    let c_factor = if c_rem.is_zero() {
                        RecRat::one()
                    } else {
                        let ce = Expr::exp(c_rem.to_expr(&self.env));
                        self.ensure_const_after_x(&ce)
                    };
                    return Ok(&c_factor * &prod);
                }
            } else {
                // Fractional combination of existing logs/exps -> algebraic radical extension!
                return Err(LiouvilleObstruction::AlgebraicRadicalObstruction {
                    radical: Expr::exp(u.to_expr(&self.env)).to_sympy(),
                    reason: "exponential of fractional multiple of logarithm defines an algebraic radical extension".into(),
                });
            }
        }

        // Peel constant additive offset `u = c0 + u_var` when `u.den == 1` or constant shift exists so tower generator is clean
        let (c_shift, u_clean) = split_constant_offset(&u, &self.env);
        if !c_shift.is_zero() {
            let c_exp = self.ensure_const_after_x(&Expr::exp(c_shift.to_expr(&self.env)));
            let var_exp = self.adjoin_exp_clean(u_clean)?;
            return Ok(&c_exp * &var_exp);
        }
        self.adjoin_exp_clean(u)
    }

    fn adjoin_exp_clean(&mut self, u: RecRat) -> Result<RecRat, LiouvilleObstruction> {
        // 1. If `u` is a polynomial sum mixing top tower variable `tv` with lower-level terms `u_low`
        //    (e.g., `x - exp(x)` or `2*x - exp(x)`), split `exp(u) = exp(u_low) * exp(u - u_low)` so the tower stays height-pure!
        if u.den.is_one() {
            if let RecPoly::Poly { var: tv, coeffs } = &u.num {
                if Some(*tv) > self.var_x && !coeffs[0].is_zero() {
                    let u_low = RecRat::from_poly(coeffs[0].clone());
                    let u_high = &u - &u_low;
                    let e_low = self.adjoin_exp(u_low)?;
                    let e_high = self.adjoin_exp(u_high)?;
                    return Ok(&e_low * &e_high);
                }
            }
        }
        // 2. Normalize leading sign so `exp(-w)` uses `exp(w)^(-1)` (sharing a single positive generator)!
        let lg = u.num.leading_gauss();
        if lg.re.is_neg() || (lg.re.is_zero() && lg.im.is_neg()) {
            let pos = self.adjoin_exp(-u)?;
            return Ok(pos.inv());
        }

        let du = u.deriv(&self.env);
        let expr = Expr::exp(u.to_expr(&self.env));
        let vid = self.env.add_var(VarKind::Exp {
            arg: u,
            arg_deriv: du,
            expr,
        });
        Ok(RecRat::var(vid))
    }

    fn adjoin_ln(&mut self, w: RecRat) -> Result<RecRat, LiouvilleObstruction> {
        if w.is_constant_in_env(&self.env) {
            let ce = Expr::ln(w.to_expr(&self.env));
            return Ok(self.ensure_const_after_x(&ce));
        }
        let log_deriv = &w.deriv(&self.env) / &w;
        if let Some(q_comb) = self.match_q_linear_deriv(&log_deriv) {
            if q_comb.iter().all(|(_, q)| q.is_integer()) {
                let mut lin_sum = RecRat::zero();
                let mut prod = RecRat::one();
                let mut small_ints = true;
                for (vid, q) in &q_comb {
                    let Some(k) = q.to_i64() else {
                        small_ints = false;
                        break;
                    };
                    if !(-32..=32).contains(&k) {
                        small_ints = false;
                        break;
                    }
                    let gq = RecRat::from_i64(k);
                    match &self.env.vars[*vid] {
                        VarKind::Exp { arg, .. } => {
                            lin_sum = &lin_sum + &(arg * &gq);
                            prod = &prod * &RecRat::var(*vid).pow_i32(k as i32);
                        }
                        VarKind::Log { arg, .. } => {
                            lin_sum = &lin_sum + &(&RecRat::var(*vid) * &gq);
                            prod = &prod * &arg.pow_i32(k as i32);
                        }
                        _ => unreachable!(),
                    }
                }
                if small_ints {
                    let c_ratio = &w / &prod;
                    let c_ln = if c_ratio.is_one() {
                        RecRat::zero()
                    } else {
                        self.ensure_const_after_x(&Expr::ln(c_ratio.to_expr(&self.env)))
                    };
                    return Ok(&c_ln + &lin_sum);
                }
            }
        }

        let expr = Expr::ln(w.to_expr(&self.env));
        let vid = self.env.add_var(VarKind::Log {
            arg: w,
            deriv: log_deriv,
            expr,
        });
        Ok(RecRat::var(vid))
    }
}

fn split_constant_offset(u: &RecRat, env: &TowerEnv) -> (RecRat, RecRat) {
    if !u.den.is_constant_in_env(env) {
        return (RecRat::zero(), u.clone());
    }
    let Some(tv) = u.num.top_var() else {
        return (u.clone(), RecRat::zero());
    };
    if env.is_const_var(tv) {
        return (u.clone(), RecRat::zero());
    }
    // Extract constant term by setting all non-constant variables to 0? Careful: only additive constant part!
    let c0_poly = extract_const_part_poly(&u.num, env);
    if c0_poly.is_zero() {
        (RecRat::zero(), u.clone())
    } else {
        let c_shift = RecRat::new(c0_poly, u.den.clone());
        let rem = u - &c_shift;
        (c_shift, rem)
    }
}

fn extract_const_part_poly(p: &RecPoly, env: &TowerEnv) -> RecPoly {
    match p {
        RecPoly::Const(_) => p.clone(),
        RecPoly::Poly { var, coeffs } => {
            if env.is_const_var(*var) {
                p.clone()
            } else {
                extract_const_part_poly(&coeffs[0], env)
            }
        }
    }
}

fn eval_rec_poly(p: &RecPoly, pt: &[GaussRat]) -> GaussRat {
    match p {
        RecPoly::Const(g) => g.clone(),
        RecPoly::Poly { var, coeffs } => {
            let x = &pt[*var];
            let mut acc = GaussRat::zero();
            for c in coeffs.iter().rev() {
                acc = &(&acc * x) + &eval_rec_poly(c, pt);
            }
            acc
        }
    }
}

fn eval_rec_rat(r: &RecRat, pt: &[GaussRat]) -> Option<GaussRat> {
    let d = eval_rec_poly(&r.den, pt);
    if d.is_zero() {
        None
    } else {
        Some(&eval_rec_poly(&r.num, pt) / &d)
    }
}

fn solve_gauss_linear_system(rows: &[Vec<GaussRat>], rhs: &[GaussRat], ncols: usize) -> Option<Vec<GaussRat>> {
    let nrows = rows.len();
    let mut mat: Vec<Vec<GaussRat>> = rows
        .iter()
        .zip(rhs.iter())
        .map(|(r, b)| {
            let mut line = r.clone();
            line.push(b.clone());
            line
        })
        .collect();

    let mut pivot_row = 0usize;
    let mut pivot_cols = Vec::new();
    for col in 0..ncols {
        let mut found = None;
        for r in pivot_row..nrows {
            if !mat[r][col].is_zero() {
                found = Some(r);
                break;
            }
        }
        let r_piv = found?;
        mat.swap(pivot_row, r_piv);
        let inv = mat[pivot_row][col].inv();
        for c in col..=ncols {
            mat[pivot_row][c] = &mat[pivot_row][c] * &inv;
        }
        for r in 0..nrows {
            if r != pivot_row && !mat[r][col].is_zero() {
                let factor = mat[r][col].clone();
                for c in col..=ncols {
                    let sub = &factor * &mat[pivot_row][c];
                    mat[r][c] = &mat[r][c] - &sub;
                }
            }
        }
        pivot_cols.push((col, pivot_row));
        pivot_row += 1;
    }

    for r in pivot_row..nrows {
        if !mat[r][ncols].is_zero() {
            return None;
        }
    }

    let mut sol = vec![GaussRat::zero(); ncols];
    for (col, r) in pivot_cols {
        sol[col] = mat[r][ncols].clone();
    }
    Some(sol)
}

/// Phase 4: Entry point for dissolving an `Expr` into `Integrable Part + Canonical Residual + Proof Certificates`.
pub fn dissolve_expr(expr: &Expr) -> TowerDecomposition {
    // Run FriCAS `rischNormalize` first to eliminate Q-linear dependencies among `exp` and `ln` kernels!
    let lowered = crate::risch_normalize::risch_normalize(expr).expr;

    // Pre-check: Monomial radical substitution `x = t^m` (2 <= m <= 12) when fractional powers `x^(p/q)` occur!
    if let Some(m) = detect_monomial_radical_index(&lowered) {
        if let Some(res) = try_monomial_radical_substitution(&lowered, m) {
            return res;
        }
    }
    // Pre-check: Classic inverse-trig / quadratic radical forms `a / sqrt(b + c*x^2)` vs higher-genus elliptic radicals
    if let Some(res) = try_quadratic_or_elliptic_radical(&lowered) {
        return res;
    }

    match TowerBuilder::build(&lowered) {
        Ok((mut env, var_x, f_rat)) => {
            let mut obstructions = Vec::new();
            let top_level = env.vars.len() - 1;
            let (int_part, res_rat) =
                integrate_at_level(&f_rat, top_level, var_x, &mut env, &mut obstructions);
            let res_expr = res_rat.to_expr(&env);
            TowerDecomposition {
                env,
                var_x,
                input_rat: f_rat,
                integrable_part: int_part,
                residual_rat: res_rat,
                residual_expr: res_expr,
                obstructions,
            }
        }
        Err(obs) => {
            let mut env = TowerEnv::new();
            let vx = env.add_var(VarKind::MainVar);
            TowerDecomposition {
                env,
                var_x: vx,
                input_rat: RecRat::one(),
                integrable_part: Expr::zero(),
                residual_rat: RecRat::one(),
                residual_expr: lowered,
                obstructions: vec![obs],
            }
        }
    }
}

fn detect_monomial_radical_index(e: &Expr) -> Option<i64> {
    let mut denoms = Vec::new();
    let mut has_non_var_radical = false;
    fn walk(e: &Expr, denoms: &mut Vec<i64>, bad: &mut bool) {
        match e {
            Expr::Pow(base, exp) => {
                if let Expr::Rat(q) = &**exp {
                    if !q.is_integer() {
                        if **base == Expr::Var {
                            if let Some(d) = q.den().to_i64() {
                                denoms.push(d);
                            } else {
                                *bad = true;
                            }
                        } else {
                            *bad = true;
                        }
                    }
                }
                walk(base, denoms, bad);
                walk(exp, denoms, bad);
            }
            Expr::Neg(a) | Expr::Exp(a) | Expr::Ln(a) | Expr::Sqrt(a) => walk(a, denoms, bad),
            Expr::Add(v) | Expr::Mul(v) => v.iter().for_each(|x| walk(x, denoms, bad)),
            Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Eml(a, b) => {
                walk(a, denoms, bad);
                walk(b, denoms, bad);
            }
            _ => {}
        }
    }
    walk(e, &mut denoms, &mut has_non_var_radical);
    if has_non_var_radical || denoms.is_empty() {
        return None;
    }
    let mut lcm = 1i64;
    for d in denoms {
        let g = BigInt::gcd(&BigInt::from_i64(lcm), &BigInt::from_i64(d)).to_i64()?;
        lcm = lcm.checked_mul(d / g)?;
    }
    (2..=12).contains(&lcm).then_some(lcm)
}

fn subst_var_power(e: &Expr, m: i64) -> Expr {
    match e {
        Expr::Var => Expr::pow(Expr::Var, Expr::int(m)),
        Expr::Pow(base, exp) => {
            if **base == Expr::Var {
                if let Expr::Rat(q) = &**exp {
                    let new_exp = q * &BigRat::from_i64(m);
                    return Expr::pow(Expr::Var, Expr::Rat(new_exp));
                }
            }
            Expr::pow(subst_var_power(base, m), subst_var_power(exp, m))
        }
        Expr::Ln(inner) if **inner == Expr::Var => Expr::mul(Expr::int(m), Expr::ln(Expr::Var)),
        Expr::Neg(a) => Expr::neg(subst_var_power(a, m)),
        Expr::Exp(a) => Expr::exp(subst_var_power(a, m)),
        Expr::Ln(a) => Expr::ln(subst_var_power(a, m)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for t in v {
                acc = Expr::add(acc, subst_var_power(t, m));
            }
            acc
        }
        Expr::Sub(a, b) => Expr::sub(subst_var_power(a, m), subst_var_power(b, m)),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for f in v {
                acc = Expr::mul(acc, subst_var_power(f, m));
            }
            acc
        }
        Expr::Div(a, b) => Expr::div(subst_var_power(a, m), subst_var_power(b, m)),
        other => other.clone(),
    }
}

fn unsubst_var_root(e: &Expr, m: i64) -> Expr {
    let root = Expr::Pow(Box::new(Expr::Var), Box::new(Expr::rat(1, m)));
    fn replace(e: &Expr, root: &Expr, m: i64) -> Expr {
        match e {
            Expr::Var => root.clone(),
            Expr::Pow(base, exp) if **base == Expr::Var => {
                if let Expr::Rat(q) = &**exp {
                    let scaled = q / &BigRat::from_i64(m);
                    return Expr::pow(Expr::Var, Expr::Rat(scaled));
                }
                Expr::pow(replace(base, root, m), replace(exp, root, m))
            }
            Expr::Ln(inner) if **inner == Expr::Var => {
                Expr::div(Expr::ln(Expr::Var), Expr::int(m))
            }
            Expr::Neg(a) => Expr::neg(replace(a, root, m)),
            Expr::Exp(a) => Expr::exp(replace(a, root, m)),
            Expr::Ln(a) => Expr::ln(replace(a, root, m)),
            Expr::Add(v) => {
                let mut acc = Expr::zero();
                for t in v {
                    acc = Expr::add(acc, replace(t, root, m));
                }
                acc
            }
            Expr::Sub(a, b) => Expr::sub(replace(a, root, m), replace(b, root, m)),
            Expr::Mul(v) => {
                let mut acc = Expr::one();
                for f in v {
                    acc = Expr::mul(acc, replace(f, root, m));
                }
                acc
            }
            Expr::Div(a, b) => Expr::div(replace(a, root, m), replace(b, root, m)),
            other => other.clone(),
        }
    }
    replace(e, &root, m)
}

fn try_monomial_radical_substitution(lowered: &Expr, m: i64) -> Option<TowerDecomposition> {
    // x = t^m, dx = m * t^(m - 1) dt
    let f_t = subst_var_power(lowered, m);
    let jacobian = Expr::mul(Expr::int(m), Expr::pow(Expr::Var, Expr::int(m - 1)));
    let integrand_t = Expr::mul(f_t, jacobian);
    let (mut env, var_x, f_rat) = TowerBuilder::build(&integrand_t).ok()?;
    let mut obstructions = Vec::new();
    let top_level = env.vars.len() - 1;
    let (int_t, res_t) = integrate_at_level(&f_rat, top_level, var_x, &mut env, &mut obstructions);
    let int_x = unsubst_var_root(&int_t, m);
    let res_x = if res_t.is_zero() {
        Expr::zero()
    } else {
        Expr::div(
            unsubst_var_root(&res_t.to_expr(&env), m),
            Expr::mul(
                Expr::int(m),
                Expr::pow(Expr::Var, Expr::rat(m - 1, m)),
            ),
        )
    };
    Some(TowerDecomposition {
        env,
        var_x,
        input_rat: f_rat,
        integrable_part: int_x,
        residual_rat: res_t,
        residual_expr: res_x,
        obstructions,
    })
}

fn try_quadratic_or_elliptic_radical(lowered: &Expr) -> Option<TowerDecomposition> {
    // Handle `1 / sqrt(1 - x^2)` -> `-I * ln(I*x + sqrt(1 - x^2))`, `1 / sqrt(1 + x^2)` -> `ln(x + sqrt(1 + x^2))`,
    // and prove hyperelliptic / elliptic `(P(x))^(-1/2)` with squarefree deg(P) >= 3 non-elementary!
    let rad_base = match lowered {
        Expr::Pow(base, exp) if **exp == Expr::rat(-1, 2) => Some((**base).clone()),
        Expr::Div(num, den) if num.is_one() => match &**den {
            Expr::Pow(base, exp) if **exp == Expr::rat(1, 2) => Some((**base).clone()),
            _ => None,
        },
        _ => None,
    }?;

    let (env, vx, p_rat) = TowerBuilder::build(&rad_base).ok()?;
    if p_rat.den.is_one() && p_rat.num.top_var() == Some(vx) {
        let u = UniPoly::from_rec_poly(&p_rat.num, vx);
        let deg = u.deg().unwrap_or(0);
        if deg == 2 && u.coeff(1).is_zero() {
            // c0 + c2 * x^2
            let c0 = u.coeff(0);
            let c2 = u.coeff(2);
            if c0.is_one() && c2 == RecRat::from_i64(-1) {
                // 1 / sqrt(1 - x^2) -> asin(x) in exp-log form
                let anti = Expr::Asin(Box::new(Expr::Var)).lower_to_explog();
                return Some(TowerDecomposition {
                    env,
                    var_x: vx,
                    input_rat: RecRat::zero(),
                    integrable_part: anti,
                    residual_rat: RecRat::zero(),
                    residual_expr: Expr::zero(),
                    obstructions: Vec::new(),
                });
            }
            if c0.is_one() && c2.is_one() {
                // 1 / sqrt(1 + x^2) -> ln(x + sqrt(1 + x^2))
                let anti = Expr::ln(Expr::add(
                    Expr::Var,
                    Expr::Pow(Box::new(rad_base), Box::new(Expr::rat(1, 2))),
                ));
                return Some(TowerDecomposition {
                    env,
                    var_x: vx,
                    input_rat: RecRat::zero(),
                    integrable_part: anti,
                    residual_rat: RecRat::zero(),
                    residual_expr: Expr::zero(),
                    obstructions: Vec::new(),
                });
            }
        }
        if deg >= 3 && u.squarefree_yun().iter().all(|(_, mult)| *mult == 1) {
            let genus = (deg - 1) / 2;
            return Some(TowerDecomposition {
                env,
                var_x: vx,
                input_rat: RecRat::one(),
                integrable_part: Expr::zero(),
                residual_rat: RecRat::one(),
                residual_expr: lowered.clone(),
                obstructions: vec![LiouvilleObstruction::AlgebraicRadicalObstruction {
                    radical: lowered.to_sympy(),
                    reason: format!(
                        "hyperelliptic/elliptic differential dx/sqrt(P(x)) of algebraic curve y^2 = P(x) (degree {}, genus {} >= 1) has non-zero holomorphic differential and no elementary integral by Liouville's Theorem",
                        deg, genus
                    ),
                }],
            });
        }
    }
    None
}

/// Recursive Quotient Dissolution in `K_{level}` (`level >= var_x`).
fn integrate_at_level(
    f: &RecRat,
    level: VarId,
    var_x: VarId,
    env: &mut TowerEnv,
    obstructions: &mut Vec<LiouvilleObstruction>,
) -> (Expr, RecRat) {
    if f.is_zero() {
        return (Expr::zero(), RecRat::zero());
    }
    if f.is_constant_in_env(env) {
        return (Expr::mul(f.to_expr(env), Expr::Var), RecRat::zero());
    }
    // If `f` does not depend on `level`, drop directly to lower tower variable
    if level > var_x && f.top_var().map(|tv| tv < level).unwrap_or(true) {
        return integrate_at_level(f, level - 1, var_x, env, obstructions);
    }

    match env.vars[level].clone() {
        VarKind::ConstParam { .. } => (Expr::mul(f.to_expr(env), Expr::Var), RecRat::zero()),
        VarKind::MainVar => integrate_base_rat(f, var_x, env, obstructions),
        VarKind::Log { .. } => integrate_log_level(f, level, var_x, env, obstructions),
        VarKind::Exp { arg_deriv, .. } => {
            integrate_exp_level(f, level, &arg_deriv, var_x, env, obstructions)
        }
    }
}

/// Base field `K_0 = C(x)`: Euclidean split + Power rule + Hermite Reduction + Rothstein-Trager Resultant.
fn integrate_base_rat(
    f: &RecRat,
    var_x: VarId,
    env: &mut TowerEnv,
    obstructions: &mut Vec<LiouvilleObstruction>,
) -> (Expr, RecRat) {
    let (num_u, den_u) = UniPoly::split_rat(f, var_x);
    let (poly_part, proper_num) = num_u.div_rem(&den_u);

    // 1. Polynomial part in C[x]: always 100% integrable via power rule!
    let mut total_anti = Expr::zero();
    for (deg, c) in poly_part.coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let coeff = c / &RecRat::from_i64((deg + 1) as i64);
        let mon = if deg == 0 {
            Expr::Var
        } else {
            Expr::pow(Expr::Var, Expr::int((deg + 1) as i64))
        };
        total_anti = Expr::add(total_anti, Expr::mul(coeff.to_expr(env), mon));
    }

    if proper_num.is_zero() {
        return (total_anti, RecRat::zero());
    }

    // 2. Hermite Reduction on proper_num / den_u
    let (hermite_rat, sqfree_num, sqfree_den) = hermite_reduce(&proper_num, &den_u, var_x, env);
    if !hermite_rat.is_zero() {
        total_anti = Expr::add(total_anti, hermite_rat.to_expr(env));
    }

    if sqfree_num.is_zero() {
        return (total_anti, RecRat::zero());
    }

    // 3. Rothstein-Trager Resultant on squarefree `sqfree_num / sqfree_den`
    let (log_anti, rem_after_logs, bad_res) =
        rothstein_trager(&sqfree_num, &sqfree_den, var_x, env, obstructions);
    total_anti = Expr::add(total_anti, log_anti);

    let final_res = &rem_after_logs + &bad_res;
    (total_anti, final_res)
}

/// Hermite Reduction in `F[t]` where `t = var`:
/// Rewrites `A / B = D(hermite_part) + A_1 / B_1` with `B_1` monic squarefree and `deg(A_1) < deg(B_1)`.
fn hermite_reduce(
    a_in: &UniPoly,
    b_in: &UniPoly,
    var: VarId,
    env: &TowerEnv,
) -> (RecRat, UniPoly, UniPoly) {
    let mut a = a_in.clone();
    let factors = b_in.squarefree_yun();
    if factors.iter().all(|(_, k)| *k <= 1) {
        return (RecRat::zero(), a, b_in.make_monic());
    }

    // Map multiplicity -> monic factor
    let max_m = factors.iter().map(|(_, k)| *k).max().unwrap_or(1);
    let mut v_by_m = vec![UniPoly::one(); max_m + 1];
    for (fac, k) in factors {
        v_by_m[k] = fac;
    }

    let mut g_part = RecRat::zero();
    for m in (2..=max_m).rev() {
        let vm = v_by_m[m].clone();
        if vm.deg().unwrap_or(0) == 0 {
            continue;
        }
        // Compute U = prod_{i != m} V_i^i
        let mut u = UniPoly::one();
        for (i, vi) in v_by_m.iter().enumerate().skip(1) {
            if i != m && vi.deg().unwrap_or(0) > 0 {
                for _ in 0..i {
                    u = u.mul(vi);
                }
            }
        }
        let d_vm = vm.total_deriv(env, var);
        let u_dvm = u.mul(&d_vm);
        // Solve B_bez * (U * D(V_m)) + C_bez * V_m = A with deg(B_bez) < deg(V_m)
        let (gcd_check, s_bez, t_bez) = u_dvm.ext_gcd(&vm);
        debug_assert_eq!(gcd_check.deg(), Some(0));
        let b_raw = s_bez.mul(&a);
        let (q_shift, b_poly) = b_raw.div_rem(&vm);
        let c_poly = t_bez.mul(&a).add(&q_shift.mul(&u_dvm));

        let neg_m1 = RecRat::from_i64(-((m - 1) as i64));
        let b_scaled = b_poly.scale(&neg_m1.inv()); // -B / (m - 1)

        // Peel rational piece `(-B / (m-1)) / V_m^{m-1}`
        let mut vm_pow = UniPoly::one();
        for _ in 0..(m - 1) {
            vm_pow = vm_pow.mul(&vm);
        }
        let piece = &b_scaled.to_rec_rat(var) / &vm_pow.to_rec_rat(var);
        g_part = &g_part + &piece;

        // Update numerator A <- C - U * D(-B / (m-1))? Careful:
        // A / (U * V_m^m) = D(b_scaled / V_m^{m-1}) + [C - D(b_scaled)*U] / (U * V_m^{m-1})!
        // Let's check sign: D(b_scaled / V_m^{m-1}) = D(b_scaled)/V_m^{m-1} - (m-1)*b_scaled*D(V_m)/V_m^m
        // Since -(m-1)*b_scaled = B, the second term is +B*D(V_m)/V_m^m = B*U*D(V_m)/(U*V_m^m) = (A - C*V_m)/(U*V_m^m) = A/(U*V_m^m) - C/(U*V_m^{m-1}).
        // Moving D(b_scaled)/V_m^{m-1} to the right gives:
        // A/(U*V_m^m) - D(b_scaled / V_m^{m-1}) = (C - U * D(b_scaled)) / (U * V_m^{m-1})! Exact!
        let d_bscaled = b_scaled.total_deriv(env, var);
        a = c_poly.sub(&u.mul(&d_bscaled));

        // Fold V_m into multiplicity m - 1
        v_by_m[m - 1] = v_by_m[m - 1].mul(&vm);
        v_by_m[m] = UniPoly::one();
    }

    let b1 = v_by_m[1].make_monic();
    let (poly_extra, a1) = a.div_rem(&b1);
    debug_assert!(poly_extra.is_zero());
    (g_part, a1, b1)
}

/// Formal-degree Sylvester resultant `SylRes_{m, d}(P, Q)` for monic `Q` of degree `d` and `deg(P) <= m`.
/// Accounts for the `(-1)^{(m - deg(P)) * d}` Sylvester row-order sign whenever leading coefficients of `P` vanish!
fn sylvester_resultant_monic(p: &UniPoly, q_monic: &UniPoly, formal_deg_p: usize) -> RecRat {
    if p.is_zero() || q_monic.is_zero() {
        return RecRat::zero();
    }
    let actual_deg_p = p.deg().unwrap();
    let dq = q_monic.deg().unwrap_or(0);
    let mut r = UniPoly::resultant(p, q_monic);
    if ((formal_deg_p - actual_deg_p) * dq) & 1 == 1 {
        r = -&r;
    }
    r
}

/// Element `a + b * sqrt(delta)` in the quadratic extension field `F(sqrt(delta))`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct QuadElem {
    a: RecRat,
    b: RecRat,
}

impl QuadElem {
    fn zero() -> Self {
        Self { a: RecRat::zero(), b: RecRat::zero() }
    }
    fn from_base(a: RecRat) -> Self {
        Self { a, b: RecRat::zero() }
    }
    fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
    fn sub(&self, rhs: &Self) -> Self {
        Self { a: &self.a - &rhs.a, b: &self.b - &rhs.b }
    }
    fn mul(&self, rhs: &Self, delta: &RecRat) -> Self {
        Self {
            a: &(&self.a * &rhs.a) + &(&(&self.b * &rhs.b) * delta),
            b: &(&self.a * &rhs.b) + &(&self.b * &rhs.a),
        }
    }
    fn inv(&self, delta: &RecRat) -> Self {
        let norm = &(&self.a * &self.a) - &(&(&self.b * &self.b) * delta);
        Self {
            a: &self.a / &norm,
            b: &(-&self.b) / &norm,
        }
    }
}

/// Univariate polynomial over `F(sqrt(delta))` for exact algebraic Rothstein-Trager GCD!
#[derive(Clone, Debug)]
struct QuadPoly {
    coeffs: Vec<QuadElem>,
}

impl QuadPoly {
    fn from_coeffs(mut coeffs: Vec<QuadElem>) -> Self {
        while coeffs.last().map(|c| c.is_zero()).unwrap_or(false) {
            coeffs.pop();
        }
        Self { coeffs }
    }
    fn from_unipoly(p: &UniPoly) -> Self {
        Self::from_coeffs(p.coeffs.iter().cloned().map(QuadElem::from_base).collect())
    }
    fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }
    fn deg(&self) -> Option<usize> {
        (!self.coeffs.is_empty()).then(|| self.coeffs.len() - 1)
    }
    fn make_monic(&self, delta: &RecRat) -> Self {
        if self.is_zero() {
            return Self { coeffs: Vec::new() };
        }
        let inv = self.coeffs.last().unwrap().inv(delta);
        Self::from_coeffs(self.coeffs.iter().map(|c| c.mul(&inv, delta)).collect())
    }
    fn div_rem(&self, rhs: &Self, delta: &RecRat) -> (Self, Self) {
        let db = rhs.deg().unwrap();
        let Some(da) = self.deg() else {
            return (Self { coeffs: Vec::new() }, Self { coeffs: Vec::new() });
        };
        if da < db {
            return (Self { coeffs: Vec::new() }, self.clone());
        }
        let inv_lb = rhs.coeffs[db].inv(delta);
        let mut rem = self.coeffs.clone();
        let mut q = vec![QuadElem::zero(); da - db + 1];
        for k in (0..=(da - db)).rev() {
            let top = rem[k + db].clone();
            if top.is_zero() {
                continue;
            }
            let qk = top.mul(&inv_lb, delta);
            for j in 0..=db {
                let prod = qk.mul(&rhs.coeffs[j], delta);
                rem[k + j] = rem[k + j].sub(&prod);
            }
            q[k] = qk;
        }
        (Self::from_coeffs(q), Self::from_coeffs(rem))
    }
    fn gcd(&self, rhs: &Self, delta: &RecRat) -> Self {
        let mut a = self.clone();
        let mut b = rhs.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b, delta);
            a = b;
            b = r;
        }
        a.make_monic(delta)
    }
    fn split_even_odd(&self) -> (UniPoly, UniPoly) {
        let even = UniPoly::from_coeffs(self.coeffs.iter().map(|c| c.a.clone()).collect());
        let odd = UniPoly::from_coeffs(self.coeffs.iter().map(|c| c.b.clone()).collect());
        (even, odd)
    }
}

/// Quotient-field polynomial in `t` over `E = F[c] / (mod_c(c))` for irreducible higher-degree constant roots (D5 Lazard-Rioboo).
#[derive(Clone, Debug)]
struct ModCPoly {
    coeffs: Vec<UniPoly>, // each coefficient is a polynomial in `c` over `F` with `deg < deg(mod_c)`
}

impl ModCPoly {
    fn from_coeffs(mut coeffs: Vec<UniPoly>, mod_c: &UniPoly) -> Self {
        for c in &mut coeffs {
            *c = c.div_rem(mod_c).1;
        }
        while coeffs.last().map(|c| c.is_zero()).unwrap_or(false) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    fn from_unipoly_t(p: &UniPoly, mod_c: &UniPoly) -> Self {
        Self::from_coeffs(
            p.coeffs.iter().cloned().map(UniPoly::from_const).collect(),
            mod_c,
        )
    }

    fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn deg(&self) -> Option<usize> {
        (!self.coeffs.is_empty()).then(|| self.coeffs.len() - 1)
    }

    fn mod_inv(a_c: &UniPoly, mod_c: &UniPoly) -> UniPoly {
        let (g, s, _) = a_c.ext_gcd(mod_c);
        debug_assert_eq!(g.deg(), Some(0));
        s.div_rem(mod_c).1
    }

    fn make_monic(&self, mod_c: &UniPoly) -> Self {
        if self.is_zero() {
            return Self { coeffs: Vec::new() };
        }
        let inv = Self::mod_inv(self.coeffs.last().unwrap(), mod_c);
        Self::from_coeffs(
            self.coeffs.iter().map(|c| c.mul(&inv)).collect(),
            mod_c,
        )
    }

    fn div_rem(&self, rhs: &Self, mod_c: &UniPoly) -> (Self, Self) {
        let db = rhs.deg().unwrap();
        let Some(da) = self.deg() else {
            return (Self { coeffs: Vec::new() }, Self { coeffs: Vec::new() });
        };
        if da < db {
            return (Self { coeffs: Vec::new() }, self.clone());
        }
        let inv_lb = Self::mod_inv(&rhs.coeffs[db], mod_c);
        let mut rem = self.coeffs.clone();
        let mut q = vec![UniPoly::zero(); da - db + 1];
        for k in (0..=(da - db)).rev() {
            let top = rem[k + db].div_rem(mod_c).1;
            if top.is_zero() {
                rem[k + db] = UniPoly::zero();
                continue;
            }
            let qk = top.mul(&inv_lb).div_rem(mod_c).1;
            for j in 0..=db {
                let prod = qk.mul(&rhs.coeffs[j]).div_rem(mod_c).1;
                rem[k + j] = rem[k + j].sub(&prod).div_rem(mod_c).1;
            }
            q[k] = qk;
        }
        (Self::from_coeffs(q, mod_c), Self::from_coeffs(rem, mod_c))
    }

    fn gcd(&self, rhs: &Self, mod_c: &UniPoly) -> Self {
        let mut a = self.clone();
        let mut b = rhs.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b, mod_c);
            a = b;
            b = r;
        }
        a.make_monic(mod_c)
    }
}

/// Rothstein-Trager Resultant with Bronstein Differential-GCD Constant Root Separation!
/// Given `A_1 / B_1` (`B_1` monic squarefree in `F[var]`, `var` not dividing `B_1` when `var` is exponential),
/// returns `(logarithmic_antiderivative_expr, pole_free_remainder_in_F, irreducible_nonintegrable_fraction)`.
fn rothstein_trager(
    a1: &UniPoly,
    b1: &UniPoly,
    var: VarId,
    env: &mut TowerEnv,
    obstructions: &mut Vec<LiouvilleObstruction>,
) -> (Expr, RecRat, RecRat) {
    let d = b1.deg().unwrap_or(0);
    if a1.is_zero() || d == 0 {
        return (Expr::zero(), RecRat::zero(), RecRat::zero());
    }
    let db1 = b1.total_deriv(env, var);
    let formal_deg_p = a1.deg().unwrap_or(0).max(db1.deg().unwrap_or(0));

    // Compute R(c) = SylRes_{m, d}(A_1(t) - c * D(B_1)(t), B_1(t)) in F[c] (deg_c R <= d) via exact Newton interpolation!
    let mut xs = Vec::with_capacity(d + 1);
    let mut ys = Vec::with_capacity(d + 1);
    for k in 0..=d {
        let ck = RecRat::from_i64(k as i64);
        let p_k = a1.sub(&db1.scale(&ck));
        let yk = sylvester_resultant_monic(&p_k, b1, formal_deg_p);
        xs.push(ck);
        ys.push(yk);
    }
    let r_poly = interpolate_unipoly(&xs, &ys).make_monic();

    // Yun squarefree factorization of R(c) = prod_m S_m(c)^m
    let sqfree_r = r_poly.squarefree_yun();
    let mut log_anti = Expr::zero();
    let mut log_deriv_sum = RecRat::zero();
    let mut has_bad_factor = false;

    for (s_fac, _mult) in sqfree_r {
        if s_fac.deg().unwrap_or(0) == 0 {
            continue;
        }
        // Bronstein's Differential-GCD Separation:
        // D_coeff(S)(c) = sum_j D(s_j) c^j; then gcd(S, D_coeff(S)) = S_const(c) in C[c]!
        let d_coeff_s = UniPoly::from_coeffs(s_fac.coeffs.iter().map(|c| c.deriv(env)).collect());
        let s_const = if d_coeff_s.is_zero() {
            s_fac.clone()
        } else {
            s_fac.gcd(&d_coeff_s)
        };
        let (s_bad, _) = s_fac.div_rem(&s_const);

        if s_bad.deg().unwrap_or(0) > 0 {
            has_bad_factor = true;
            let gen_name = env.var_expr(var).to_sympy();
            let frac_str = (&a1.to_rec_rat(var) / &b1.to_rec_rat(var)).to_expr(env).to_sympy();
            obstructions.push(LiouvilleObstruction::RothsteinTragerNonConstantRoot {
                generator: gen_name,
                fraction: frac_str,
                resultant_factor: format_c_poly(&s_bad, env),
            });
        }

        if s_const.deg().unwrap_or(0) > 0 {
            let (base_roots, quad_pairs, biquads) = factor_constant_roots(&s_const);

            // 1. Roots already in `C` (`Q(i)` and existing constant parameters)
            for root in base_roots {
                if root.is_zero() {
                    continue;
                }
                let diff_poly = a1.sub(&db1.scale(&root));
                let g_factor = diff_poly.gcd(b1);
                if g_factor.deg().unwrap_or(0) > 0 {
                    let g_rat = g_factor.to_rec_rat(var);
                    let term_expr = Expr::mul(root.to_expr(env), Expr::ln(g_rat.to_expr(env)));
                    log_anti = Expr::add(log_anti, term_expr);
                    let dg = &g_rat.deriv(env) / &g_rat;
                    log_deriv_sum = &log_deriv_sum + &(&root * &dg);
                }
            }

            // 2. Irreducible quadratic conjugate root pairs `c = u +/- v * sqrt(delta)` in `C(sqrt(delta))`!
            let qa1 = QuadPoly::from_unipoly(a1);
            let qdb1 = QuadPoly::from_unipoly(&db1);
            let qb1 = QuadPoly::from_unipoly(b1);
            for (u, v, delta) in quad_pairs {
                let root1 = QuadElem { a: u.clone(), b: v.clone() };
                let n_len = qa1.coeffs.len().max(qdb1.coeffs.len());
                let mut diff_coeffs = Vec::with_capacity(n_len);
                for idx in 0..n_len {
                    let ca = qa1.coeffs.get(idx).cloned().unwrap_or_else(QuadElem::zero);
                    let cdb = qdb1.coeffs.get(idx).cloned().unwrap_or_else(QuadElem::zero);
                    diff_coeffs.push(ca.sub(&root1.mul(&cdb, &delta)));
                }
                let q_diff = QuadPoly::from_coeffs(diff_coeffs);
                let g1 = q_diff.gcd(&qb1, &delta);
                if g1.deg().unwrap_or(0) > 0 {
                    let (g_even, g_odd) = g1.split_even_odd();
                    let ge_rat = g_even.to_rec_rat(var);
                    let go_rat = g_odd.to_rec_rat(var);
                    let sqrt_d_expr = branch_safe_const_sqrt(&delta.to_expr(env));

                    let c1_expr = Expr::add(u.to_expr(env), Expr::mul(v.to_expr(env), sqrt_d_expr.clone()));
                    let c2_expr = Expr::sub(u.to_expr(env), Expr::mul(v.to_expr(env), sqrt_d_expr.clone()));
                    let arg1_expr = Expr::add(ge_rat.to_expr(env), Expr::mul(sqrt_d_expr.clone(), go_rat.to_expr(env)));
                    let arg2_expr = Expr::sub(ge_rat.to_expr(env), Expr::mul(sqrt_d_expr, go_rat.to_expr(env)));
                    log_anti = Expr::add(log_anti, Expr::mul(c1_expr, Expr::ln(arg1_expr)));
                    log_anti = Expr::add(log_anti, Expr::mul(c2_expr, Expr::ln(arg2_expr)));

                    let g_elem = QuadElem { a: ge_rat.clone(), b: go_rat.clone() };
                    let dg_elem = QuadElem { a: ge_rat.deriv(env), b: go_rat.deriv(env) };
                    let log_d1 = dg_elem.mul(&g_elem.inv(&delta), &delta);
                    let weighted = root1.mul(&log_d1, &delta);
                    let trace_deriv = &weighted.a * &RecRat::from_i64(2);
                    log_deriv_sum = &log_deriv_sum + &trace_deriv;
                }
            }

            // 3. Irreducible (possibly shifted) biquadratic factors `(c - r0)^4 + p*(c - r0)^2 + q = 0` via Quotient-Field Lazard-Rioboo!
            for (r0, p, q, mod_c) in biquads {
                let ma1 = ModCPoly::from_unipoly_t(a1, &mod_c);
                let mdb1 = ModCPoly::from_unipoly_t(&db1, &mod_c);
                let mb1 = ModCPoly::from_unipoly_t(b1, &mod_c);
                let c_generator = UniPoly::t(); // polynomial `c`
                let n_len = ma1.coeffs.len().max(mdb1.coeffs.len());
                let mut diff_coeffs = Vec::with_capacity(n_len);
                for idx in 0..n_len {
                    let ca = ma1.coeffs.get(idx).cloned().unwrap_or_else(UniPoly::zero);
                    let cdb = mdb1.coeffs.get(idx).cloned().unwrap_or_else(UniPoly::zero);
                    diff_coeffs.push(ca.sub(&cdb.mul(&c_generator)));
                }
                let m_diff = ModCPoly::from_coeffs(diff_coeffs, &mod_c);
                let g_c_t = m_diff.gcd(&mb1, &mod_c);
                if g_c_t.deg().unwrap_or(0) > 0 {
                    // Convert `G(c, t) = sum_{j=0}^m g_j(c) t^j` into a degree-<4 polynomial in `c` over `K_k = F(var)`:
                    // `G_in_c(c) = sum_{r=0}^3 H_r(t) * c^r`
                    let mut h_by_c = vec![RecRat::zero(); 4];
                    let t_rat = RecRat::var(var);
                    for (j, gj_c) in g_c_t.coeffs.iter().enumerate() {
                        let t_pow = t_rat.pow_i32(j as i32);
                        for r in 0..4 {
                            if !gj_c.coeff(r).is_zero() {
                                h_by_c[r] = &h_by_c[r] + &(&gj_c.coeff(r) * &t_pow);
                            }
                        }
                    }

                    // Four explicit radical roots `r0 +/- sqrt((-p +/- sqrt(p^2 - 4*q))/2)`:
                    let disc = &(&p * &p) - &(&RecRat::from_i64(4) * &q);
                    let sqrt_disc_e = branch_safe_const_sqrt(&disc.to_expr(env));
                    let neg_p_e = (-&p).to_expr(env);
                    let z1_e = Expr::div(Expr::add(neg_p_e.clone(), sqrt_disc_e.clone()), Expr::int(2));
                    let z2_e = Expr::div(Expr::sub(neg_p_e, sqrt_disc_e), Expr::int(2));
                    let s_z1 = branch_safe_const_sqrt(&z1_e);
                    let s_z2 = branch_safe_const_sqrt(&z2_e);
                    let r0_e = r0.to_expr(env);
                    let four_roots = [
                        Expr::add(r0_e.clone(), s_z1.clone()),
                        Expr::sub(r0_e.clone(), s_z1),
                        Expr::add(r0_e.clone(), s_z2.clone()),
                        Expr::sub(r0_e, s_z2),
                    ];
                    let h_exprs: Vec<Expr> = h_by_c.iter().map(|hr| hr.to_expr(env)).collect();
                    for alpha_e in four_roots {
                        let mut g_eval = Expr::zero();
                        for (r, he) in h_exprs.iter().enumerate() {
                            if h_by_c[r].is_zero() {
                                continue;
                            }
                            let c_pow = match r {
                                0 => Expr::one(),
                                1 => alpha_e.clone(),
                                _ => Expr::pow(alpha_e.clone(), Expr::int(r as i64)),
                            };
                            g_eval = Expr::add(g_eval, Expr::mul(he.clone(), c_pow));
                        }
                        log_anti = Expr::add(log_anti, Expr::mul(alpha_e, Expr::ln(g_eval)));
                    }

                    // Exact rational Galois trace in `K_k` via Newton's power sums of `mod_c(c) = c^4 + a3*c^3 + a2*c^2 + a1*c + a0`:
                    // `s_0 = 4`, `s_1 = -a3`, `s_2 = a3^2 - 2*a2`, `s_3 = -a3^3 + 3*a3*a2 - 3*a1`.
                    let g_poly_c = UniPoly::from_coeffs(h_by_c.clone());
                    let dg_poly_c = UniPoly::from_coeffs(h_by_c.iter().map(|hr| hr.deriv(env)).collect());
                    let (_, g_inv_c, _) = g_poly_c.ext_gcd(&mod_c);
                    let w_poly_c = c_generator
                        .mul(&dg_poly_c)
                        .mul(&g_inv_c)
                        .div_rem(&mod_c)
                        .1;
                    let a3 = mod_c.coeff(3);
                    let a2 = mod_c.coeff(2);
                    let a1_c = mod_c.coeff(1);
                    let s1 = -&a3;
                    let s2 = &(&a3 * &a3) - &(&RecRat::from_i64(2) * &a2);
                    let s3 = &(&(-&(&(&a3 * &a3) * &a3)) + &(&(&RecRat::from_i64(3) * &a3) * &a2))
                        - &(&RecRat::from_i64(3) * &a1_c);
                    let trace_deriv = &(&(&(&w_poly_c.coeff(0) * &RecRat::from_i64(4))
                        + &(&s1 * &w_poly_c.coeff(1)))
                        + &(&s2 * &w_poly_c.coeff(2)))
                        + &(&s3 * &w_poly_c.coeff(3));
                    log_deriv_sum = &log_deriv_sum + &trace_deriv;
                }
            }
        }
    }

    let orig_frac = &a1.to_rec_rat(var) / &b1.to_rec_rat(var);
    let mut rem = &orig_frac - &log_deriv_sum;

    // FriCAS Lazard-Rioboo-Trager (`lrt.rs`) fallback for any remaining constant-residue factors
    // of degree >= 3 (irreducible cubics, unsolvable quartics, quintics `x^5 - x + 1`, etc.)!
    if !has_bad_factor && !rem.is_zero() {
        let (rem_n, rem_d) = UniPoly::split_rat(&rem, var);
        let (poly_q, proper_n) = rem_n.div_rem(&rem_d);
        if poly_q.is_zero() && proper_n.deg().is_some() && rem_d.deg().unwrap_or(0) >= 3 {
            let g = proper_n.gcd(&rem_d);
            let clean_n = proper_n.div_rem(&g).0;
            let clean_d = rem_d.div_rem(&g).0.make_monic();
            if clean_d.gcd(&clean_d.total_deriv(env, var)).deg() == Some(0) {
                if let Ok(lrt_expr) =
                    crate::lrt::lazard_rioboo_trager_logpart(env, var, &clean_n, &clean_d, None)
                {
                    if !lrt_expr.is_zero() {
                        log_anti = Expr::add(log_anti, lrt_expr);
                        rem = RecRat::zero();
                    }
                }
            }
        }
    }

    if !has_bad_factor {
        return (log_anti, rem, RecRat::zero());
    }

    let (rem_num, rem_den) = UniPoly::split_rat(&rem, var);
    let (rem_poly, rem_proper) = rem_num.div_rem(&rem_den);
    let f_shift = rem_poly.to_rec_rat(var);
    let bad_kernel = &rem_proper.to_rec_rat(var) / &rem_den.to_rec_rat(var);
    (log_anti, f_shift, bad_kernel)
}

fn branch_safe_const_sqrt(rad: &Expr) -> Expr {
    if !TowerBuilder::expr_has_var(rad) {
        if let Some(c) = rad.eval_complex(Complex64::new(0.0, 0.0)) {
            if c.re < -1e-12 && c.im.abs() < 1e-12 {
                let pos_rad = Expr::neg(rad.clone());
                return Expr::mul(
                    Expr::ConstI,
                    Expr::Sqrt(Box::new(pos_rad)).lower_to_explog(),
                );
            }
        }
    }
    Expr::Sqrt(Box::new(rad.clone())).lower_to_explog()
}

fn format_c_poly(p: &UniPoly, env: &TowerEnv) -> String {
    let mut parts = Vec::new();
    for (deg, c) in p.coeffs.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        let cs = c.to_expr(env).to_sympy();
        let term = match deg {
            0 => cs,
            1 => format!("({})*c", cs),
            _ => format!("({})*c**{}", cs, deg),
        };
        parts.push(term);
    }
    parts.join(" + ")
}

fn interpolate_unipoly(xs: &[RecRat], ys: &[RecRat]) -> UniPoly {
    let n = xs.len();
    let mut dd = ys.to_vec();
    for j in 1..n {
        for i in (j..n).rev() {
            let num = &dd[i] - &dd[i - 1];
            let den = &xs[i] - &xs[i - j];
            dd[i] = &num / &den;
        }
    }
    let mut poly = UniPoly::from_const(dd[n - 1].clone());
    for i in (0..(n - 1)).rev() {
        // poly = poly * (c - xs[i]) + dd[i]
        let lin = UniPoly::from_coeffs(vec![-&xs[i], RecRat::one()]);
        poly = poly.mul(&lin).add(&UniPoly::from_const(dd[i].clone()));
    }
    poly
}

/// Extract constant roots of monic squarefree `S(c) in C[c]`:
/// Returns `(base_roots_in_C, irreducible_quadratics, irreducible_shifted_biquadratics)`.
fn factor_constant_roots(
    s_const: &UniPoly,
) -> (
    Vec<RecRat>,
    Vec<(RecRat, RecRat, RecRat)>,
    Vec<(RecRat, RecRat, RecRat, UniPoly)>,
) {
    let mut roots = Vec::new();
    let mut quads = Vec::new();
    let mut biquads = Vec::new();
    let mut cur = s_const.make_monic();

    if cur.deg().unwrap_or(0) >= 2 && cur.coeffs.iter().all(|c| c.as_const_gauss().is_some()) {
        loop {
            let d = cur.deg().unwrap_or(0);
            if d <= 1 {
                break;
            }
            if let Some(g_root) = find_gauss_rat_root(&cur) {
                let r_rat = RecRat::from_gauss(g_root);
                roots.push(r_rat.clone());
                let lin = UniPoly::from_coeffs(vec![-&r_rat, RecRat::one()]);
                cur = cur.div_rem(&lin).0;
            } else {
                break;
            }
        }
    }

    let push_quad = |p: RecRat,
                     q: RecRat,
                     roots: &mut Vec<RecRat>,
                     quads: &mut Vec<(RecRat, RecRat, RecRat)>| {
        let disc = &(&p * &p) - &(&RecRat::from_i64(4) * &q);
        let half = RecRat::from_gauss(GaussRat::from_rat(BigRat::new_i64(1, 2)));
        if let Some(exact_sqrt) = try_exact_gauss_sqrt(&disc) {
            roots.push(&(&(-&p) + &exact_sqrt) * &half);
            roots.push(&(&(-&p) - &exact_sqrt) * &half);
        } else {
            let u = &(-&p) * &half;
            let v = half;
            quads.push((u, v, disc));
        }
    };

    // Helper: unshift `u^2 + pk*u + qk = 0` (`u = c - r0`) to `c^2 + (pk - 2*r0)*c + (r0^2 - pk*r0 + qk) = 0`.
    let push_shifted_quad = |r0: &RecRat,
                             pk: RecRat,
                             qk: RecRat,
                             roots: &mut Vec<RecRat>,
                             quads: &mut Vec<(RecRat, RecRat, RecRat)>| {
        let two_r0 = r0 * &RecRat::from_i64(2);
        let p_c = &pk - &two_r0;
        let q_c = &(&(r0 * r0) - &(&pk * r0)) + &qk;
        push_quad(p_c, q_c, roots, quads);
    };

    match cur.deg().unwrap_or(0) {
        0 => {}
        1 => {
            roots.push(-cur.coeff(0));
        }
        2 => {
            push_quad(cur.coeff(1), cur.coeff(0), &mut roots, &mut quads);
        }
        4 => {
            // General monic quartic `S(c) = c^4 + a3*c^3 + a2*c^2 + a1*c + a0`:
            // Tschirnhaus shift `c = u + r0` (`r0 = -a3/4`) yields depressed quartic `u^4 + p*u^2 + a1_tilde*u + q = 0`!
            let quarter = RecRat::from_gauss(GaussRat::from_rat(BigRat::new_i64(1, 4)));
            let half = RecRat::from_gauss(GaussRat::from_rat(BigRat::new_i64(1, 2)));
            let r0 = -&(&cur.coeff(3) * &quarter);
            // Evaluate `U(u) = cur(u + r0)` via Taylor / Horner shift:
            let shift_lin = UniPoly::from_coeffs(vec![r0.clone(), RecRat::one()]); // u + r0
            let mut dep = UniPoly::zero();
            for c_k in cur.coeffs.iter().rev() {
                dep = dep.mul(&shift_lin).add(&UniPoly::from_const(c_k.clone()));
            }
            let p = dep.coeff(2);
            let a1_tilde = dep.coeff(1);
            let q = dep.coeff(0);

            if a1_tilde.is_zero() {
                // Shifted even biquadratic `(c - r0)^4 + p*(c - r0)^2 + q = 0`!
                let disc = &(&p * &p) - &(&RecRat::from_i64(4) * &q);
                if let Some(d1) = try_exact_gauss_sqrt(&disc) {
                    let z1 = &(&(-&p) + &d1) * &half;
                    let z2 = &(&(-&p) - &d1) * &half;
                    push_shifted_quad(&r0, RecRat::zero(), -&z1, &mut roots, &mut quads);
                    push_shifted_quad(&r0, RecRat::zero(), -&z2, &mut roots, &mut quads);
                } else if let Some(b_sq) = try_exact_gauss_sqrt(&q) {
                    let cand_a2_pos = &(&b_sq * &RecRat::from_i64(2)) - &p;
                    let cand_a2_neg = &(&(-&b_sq) * &RecRat::from_i64(2)) - &p;
                    if let Some(a_sq) = try_exact_gauss_sqrt(&cand_a2_pos) {
                        push_shifted_quad(&r0, -&a_sq, b_sq.clone(), &mut roots, &mut quads);
                        push_shifted_quad(&r0, a_sq, b_sq, &mut roots, &mut quads);
                    } else if let Some(a_sq) = try_exact_gauss_sqrt(&cand_a2_neg) {
                        push_shifted_quad(&r0, -&a_sq, -&b_sq, &mut roots, &mut quads);
                        push_shifted_quad(&r0, a_sq, -b_sq, &mut roots, &mut quads);
                    } else {
                        biquads.push((r0, p, q, cur));
                    }
                } else {
                    biquads.push((r0, p, q, cur));
                }
            } else {
                // Ferrari's resolvent cubic `z^3 + 2*p*z^2 + (p^2 - 4*q)*z - a1_tilde^2 = 0`
                // splits `U(u) = (u^2 + alpha*u + beta)*(u^2 - alpha*u + gamma)` whenever `z = alpha^2 in Q(i)`!
                let res_cubic = UniPoly::from_coeffs(vec![
                    -&(&a1_tilde * &a1_tilde),
                    &(&p * &p) - &(&RecRat::from_i64(4) * &q),
                    &p * &RecRat::from_i64(2),
                    RecRat::one(),
                ]);
                if let Some(z0_g) = find_gauss_rat_root(&res_cubic) {
                    let z0 = RecRat::from_gauss(z0_g);
                    if !z0.is_zero() {
                        if let Some(alpha) = try_exact_gauss_sqrt(&z0) {
                            let sum_bg = &p + &z0;
                            let diff_bg = &a1_tilde / &alpha;
                            let beta = &(&sum_bg - &diff_bg) * &half;
                            let gamma = &(&sum_bg + &diff_bg) * &half;
                            push_shifted_quad(&r0, alpha.clone(), beta, &mut roots, &mut quads);
                            push_shifted_quad(&r0, -alpha, gamma, &mut roots, &mut quads);
                        }
                    }
                }
            }
        }
        _ => {}
    }
    (roots, quads, biquads)
}

fn exact_isqrt_i128(n: i128) -> Option<i128> {
    if n < 0 {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    let s = (n as f64).sqrt().round() as i128;
    for cand in [s.saturating_sub(1), s, s.saturating_add(1)] {
        if cand >= 0 && cand.checked_mul(cand) == Some(n) {
            return Some(cand);
        }
    }
    None
}

fn try_exact_gauss_sqrt(disc: &RecRat) -> Option<RecRat> {
    let g = disc.as_const_gauss()?;
    if g.is_zero() {
        return Some(RecRat::zero());
    }
    if g.is_real() {
        let r = &g.re;
        let neg = r.is_neg();
        let abs_r = r.abs();
        let (n, d) = (abs_r.num().to_i64()? as i128, abs_r.den().to_i64()? as i128);
        let sn = exact_isqrt_i128(n)? as i64;
        let sd = exact_isqrt_i128(d)? as i64;
        let root_rat = BigRat::new_i64(sn, sd);
        let gr = if neg {
            GaussRat::new(BigRat::zero(), root_rat)
        } else {
            GaussRat::from_rat(root_rat)
        };
        return Some(RecRat::from_gauss(gr));
    }
    // General complex Gaussian rational `g = re + i*im`:
    // Scale by common denominator `q` squared so `q^2 * g = A + i*B` with `A, B in Z`!
    let q_re = g.re.den().to_i64()?;
    let q_im = g.im.den().to_i64()?;
    let q = lcm_i64(q_re, q_im)?;
    let q2 = (q as i128).checked_mul(q as i128)?;
    let a_int = (&g.re * &BigRat::from_i64(q * q)).to_i64()? as i128;
    let b_int = (&g.im * &BigRat::from_i64(q * q)).to_i64()? as i128;
    let _ = q2;
    let norm2 = a_int.checked_mul(a_int)?.checked_add(b_int.checked_mul(b_int)?)?;
    let m = exact_isqrt_i128(norm2)?;
    if (m + a_int) % 2 != 0 || (m - a_int) % 2 != 0 {
        return None;
    }
    let x = exact_isqrt_i128((m + a_int) / 2)? as i64;
    let mut y = exact_isqrt_i128((m - a_int) / 2)? as i64;
    if b_int < 0 {
        y = -y;
    }
    Some(RecRat::from_gauss(GaussRat::new(
        BigRat::new_i64(x, q),
        BigRat::new_i64(y, q),
    )))
}

fn smallest_prime_factor_i64(mut n: i64) -> i64 {
    n = n.abs();
    if n <= 1 {
        return 1;
    }
    if n % 2 == 0 {
        return 2;
    }
    let mut d = 3i64;
    while d * d <= n {
        if n % d == 0 {
            return d;
        }
        d += 2;
    }
    n
}

fn find_gauss_rat_root(poly: &UniPoly) -> Option<GaussRat> {
    let d = poly.deg()?;
    if d == 0 {
        return None;
    }
    let c0 = poly.coeff(0).as_const_gauss()?.clone();
    if c0.is_zero() {
        return Some(GaussRat::zero());
    }

    // 1. Fast pure-real and pure-imaginary rational root scan
    let mut num_bound = 1i64;
    let mut den_bound = 1i64;
    for c in &poly.coeffs {
        let g = c.as_const_gauss()?;
        if !g.re.is_zero() {
            den_bound = lcm_i64(den_bound, g.re.den().to_i64()?.abs())?;
            num_bound = num_bound.max(g.re.num().to_i64()?.abs());
        }
        if !g.im.is_zero() {
            den_bound = lcm_i64(den_bound, g.im.den().to_i64()?.abs())?;
            num_bound = num_bound.max(g.im.num().to_i64()?.abs());
        }
    }
    if den_bound <= 256 && num_bound <= 4096 {
        let c0_scaled_re = (&c0.re * &BigRat::from_i64(den_bound)).to_i64().unwrap_or(0).abs();
        let c0_scaled_im = (&c0.im * &BigRat::from_i64(den_bound)).to_i64().unwrap_or(0).abs();
        let max_n = c0_scaled_re.max(c0_scaled_im).max(1);
        if max_n <= 1024 {
            let p_divs = small_divisors(max_n);
            let q_divs = small_divisors(den_bound);
            for &p in &p_divs {
                for &q in &q_divs {
                    for sign in [-1i64, 1i64] {
                        let r = BigRat::new_i64(sign * p, q);
                        let cand_real = GaussRat::from_rat(r.clone());
                        if poly.eval_at(&RecRat::from_gauss(cand_real.clone())).is_zero() {
                            return Some(cand_real);
                        }
                        let cand_imag = GaussRat::new(BigRat::zero(), r);
                        if poly.eval_at(&RecRat::from_gauss(cand_imag.clone())).is_zero() {
                            return Some(cand_imag);
                        }
                    }
                }
            }
        }
    }

    // 2. Full Gaussian-rational root finder in Q(i) via minimal integral scaling `w = m * c in Z[i]`:
    //    For monic `poly(c)` of degree `d`, find minimal `m >= 1` such that `m^k * coeff(d - k) in Z[i]` for `k = 1..=d`.
    let monic = poly.make_monic();
    let mut m: i64 = 1;
    for k in 1..=d {
        let g = monic.coeff(d - k).as_const_gauss()?.clone();
        loop {
            let mk = BigRat::from_i64(m).pow_i32(k as i32);
            let re_scaled = &g.re * &mk;
            let im_scaled = &g.im * &mk;
            let rem_re = re_scaled.den().to_i64()?;
            let rem_im = im_scaled.den().to_i64()?;
            let rem_den = lcm_i64(rem_re, rem_im)?;
            if rem_den <= 1 {
                break;
            }
            let pf = smallest_prime_factor_i64(rem_den);
            m = m.checked_mul(pf)?;
            if m > 64 {
                return None;
            }
        }
    }

    let md = BigRat::from_i64(m).pow_i32(d as i32);
    let g0 = monic.coeff(0).as_const_gauss()?.clone();
    let b0_re = (&g0.re * &md).to_i64()? as i128;
    let b0_im = (&g0.im * &md).to_i64()? as i128;
    let norm_b0 = b0_re.checked_mul(b0_re)?.checked_add(b0_im.checked_mul(b0_im)?)?;
    if norm_b0 == 0 || norm_b0 > 16_777_216 {
        return None;
    }
    let max_ab = ((norm_b0 as f64).sqrt().floor() as i64).min(512);
    for a in 1..=max_ab {
        let a2 = (a as i128) * (a as i128);
        let rem_norm = norm_b0 - a2;
        if rem_norm <= 0 {
            break;
        }
        let max_b = ((rem_norm as f64).sqrt().floor() as i64).min(512);
        for b in 1..=max_b {
            let dn = a2 + (b as i128) * (b as i128);
            if norm_b0 % dn != 0 {
                continue;
            }
            for sa in [a as i128, -(a as i128)] {
                for sb in [b as i128, -(b as i128)] {
                    // Exact divisibility `(sa + i*sb) | (b0_re + i*b0_im)` in Z[i]!
                    if (b0_re * sa + b0_im * sb) % dn == 0 && (b0_im * sa - b0_re * sb) % dn == 0 {
                        let cand = GaussRat::new(
                            BigRat::new_i64(sa as i64, m),
                            BigRat::new_i64(sb as i64, m),
                        );
                        if monic.eval_at(&RecRat::from_gauss(cand.clone())).is_zero() {
                            return Some(cand);
                        }
                    }
                }
            }
        }
    }
    None
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    if a == 0 || b == 0 {
        return Some(1);
    }
    let g = BigInt::gcd(&BigInt::from_i64(a), &BigInt::from_i64(b)).to_i64()?;
    a.checked_mul(b / g)
}

fn small_divisors(n: i64) -> Vec<i64> {
    let mut out = vec![1];
    for d in 2..=n {
        if n % d == 0 {
            out.push(d);
        }
    }
    out
}

/// Logarithmic extension `K_k = K_{k-1}(theta_k)` with `theta_k = ln(u_k)`:
/// 1. Hermite Reduction + Rothstein-Trager on proper fraction `A(theta_k) / B(theta_k)`.
/// 2. Top-down integration-by-parts degree reduction on polynomial `P(theta_k) = sum_{j=0}^d p_j theta_k^j`.
fn integrate_log_level(
    f: &RecRat,
    level: VarId,
    var_x: VarId,
    env: &mut TowerEnv,
    obstructions: &mut Vec<LiouvilleObstruction>,
) -> (Expr, RecRat) {
    let (num_u, den_u) = UniPoly::split_rat(f, level);
    let (poly_part, proper_num) = num_u.div_rem(&den_u);

    let mut total_anti = Expr::zero();
    let mut total_res = RecRat::zero();

    // 1. Fractional part in theta_k
    if !proper_num.is_zero() {
        let (hermite_rat, sq_num, sq_den) = hermite_reduce(&proper_num, &den_u, level, env);
        if !hermite_rat.is_zero() {
            total_anti = Expr::add(total_anti, hermite_rat.to_expr(env));
        }
        if !sq_num.is_zero() {
            let (log_anti, rem_f, bad_res) =
                rothstein_trager(&sq_num, &sq_den, level, env, obstructions);
            total_anti = Expr::add(total_anti, log_anti);
            total_res = &total_res + &(&rem_f + &bad_res);
        }
    }

    // 2. Polynomial part `sum_{j=0}^d p_j * theta_k^j`
    if poly_part.is_zero() {
        return (total_anti, total_res);
    }

    let d_theta = match &env.vars[level] {
        VarKind::Log { deriv, .. } => deriv.clone(),
        _ => unreachable!(),
    };
    let theta_expr = env.var_expr(level);

    let mut coeffs = poly_part.coeffs.clone();
    for j in (1..coeffs.len()).rev() {
        let pj = coeffs[j].clone();
        if pj.is_zero() {
            continue;
        }
        // Integrate `pj in K_{k-1}`! By Bronstein Theorem 5.2.1 (Liouville's Theorem for Logarithmic Extensions),
        // `pj * theta_k^j` (j >= 1) is integrable IFF `pj = D(Pj) + c * D(theta_k)` with `Pj in K_{k-1}` and constant `c in C`!
        let mut sub_obs = Vec::new();
        let (anti_pj_expr, res_pj) = integrate_at_level(&pj, level - 1, var_x, env, &mut sub_obs);
        let lifted_pair = if res_pj.is_zero() {
            lift_antideriv_mod_outer_logs(&anti_pj_expr, &pj, level, &d_theta, env)
        } else {
            None
        };

        if let Some((big_pj, c_theta)) = lifted_pair {
            // Peel `D(BigPj * theta_k^j + (c / (j+1)) * theta_k^{j+1}) = pj * theta_k^j + j * BigPj * D(theta_k) * theta_k^{j-1}`!
            if !big_pj.is_zero() {
                let mon_expr = if j == 1 {
                    theta_expr.clone()
                } else {
                    Expr::pow(theta_expr.clone(), Expr::int(j as i64))
                };
                total_anti = Expr::add(total_anti, Expr::mul(big_pj.to_expr(env), mon_expr));
            }
            if !c_theta.is_zero() {
                let scaled_c = &c_theta / &RecRat::from_i64((j + 1) as i64);
                let mon_up = Expr::pow(theta_expr.clone(), Expr::int((j + 1) as i64));
                total_anti = Expr::add(total_anti, Expr::mul(scaled_c.to_expr(env), mon_up));
            }
            let shift = &(&big_pj * &RecRat::from_i64(j as i64)) * &d_theta;
            coeffs[j - 1] = &coeffs[j - 1] - &shift;
            coeffs[j] = RecRat::zero();
        } else {
            // Cannot integrate pj inside K_{k-1} -> irreducible degree-j logarithmic term!
            let theta_pow = RecRat::var(level).pow_i32(j as i32);
            total_res = &total_res + &(&pj * &theta_pow);
            obstructions.push(LiouvilleObstruction::LogPolynomialUnintegrableCoeff {
                generator: theta_expr.to_sympy(),
                degree: j,
                reason: format!(
                    "coefficient ({}) has no antiderivative inside base field K_{}",
                    pj.to_expr(env).to_sympy(),
                    level - 1
                ),
            });
            coeffs[j] = RecRat::zero();
        }
    }

    // Degree-0 coefficient `coeffs[0] in K_{k-1}` recurses directly into `K_{k-1}` (here new outer logs ARE allowed!)
    let p0 = coeffs.first().cloned().unwrap_or_else(RecRat::zero);
    if !p0.is_zero() {
        let (anti_0, res_0) = integrate_at_level(&p0, level - 1, var_x, env, obstructions);
        total_anti = Expr::add(total_anti, anti_0);
        total_res = &total_res + &res_0;
    }

    // Subtle Liouville coupling check for degree-1 log: `D((BigP1 + c)*theta_k)` adds `c * D(theta_k)` into `p0`!
    // Wait: if `BigP1` succeeded above (with c = 0), e.g. `ln(e - ln(x))` had `BigP1 = x`, then `p0` got `-x * D(ln(e - ln x)) = x / (x*(e - ln x)) = 1 / (e - ln x)`.
    // Could adding a free constant `c * theta_k` (`-c * D(theta_k)` in `p0`) ever cancel a pole in `res_0`?
    // Check: if `BigP1` existed at `j = 1` AND `!total_res.is_zero()`, could `(p0 - c * D(theta_k))` become integrable for some constant `c`?
    // Notice `c * D(theta_k) = D(c * theta_k)` IS ALREADY elementary integrable (since `theta_k in K_k`!), so `p0` and `p0 - c * D(theta_k)` differ by `D(c * theta_k) in D(K_k)`, meaning `p0` is elementary integrable IFF `p0 - c * D(theta_k)` is elementary integrable for `c = 0`!
    // Wait: `theta_k` lives in `K_k`, NOT `K_{k-1}`! In `K_{k-1}`, `D(theta_k) = D(u_k)/u_k` IS a logarithmic derivative `D(u_k)/u_k` in `K_{k-1}`, which Rothstein-Trager in `K_{k-1}` ALREADY integrates as `ln(u_k)`! So `c = 0` NEVER misses an integrable case!

    (total_anti, total_res)
}

/// Given an exact antiderivative `anti_pj_expr` of `pj in K_{level-1}`, decompose its derivative into
/// `pj = D(BigPj) + c * D(theta_{level})` with `BigPj in K_{level-1}` and constant `c in C`!
/// Crucially, handles split logarithms such as `-ln(t + i) + ln(t - i)` matching `theta = ln((1 + i*t)/(1 - i*t))`
/// by testing the COMBINED remaining logarithmic derivative `pj - D(P_rat)`!
fn lift_antideriv_mod_outer_logs(
    anti_pj_expr: &Expr,
    pj: &RecRat,
    level: VarId,
    d_theta: &RecRat,
    env: &TowerEnv,
) -> Option<(RecRat, RecRat)> {
    let p_rat = extract_subfield_part_ignoring_new_logs(anti_pj_expr, level, env)?;
    let rem_deriv = pj - &p_rat.deriv(env);
    let (p_logs, c_theta) = if rem_deriv.is_zero() {
        (RecRat::zero(), RecRat::zero())
    } else {
        match_log_deriv_up_to_level(&rem_deriv, level, d_theta, env)?
    };
    if !c_theta.is_constant_in_env(env) {
        return None;
    }
    let big_pj = &p_rat + &p_logs;
    if (&(&big_pj.deriv(env) + &(&c_theta * d_theta)) - pj).is_zero() {
        Some((big_pj, c_theta))
    } else {
        None
    }
}

fn extract_subfield_part_ignoring_new_logs(
    expr: &Expr,
    bound_level: VarId,
    env: &TowerEnv,
) -> Option<RecRat> {
    if let Some(r) = try_lift_into_existing_subfield(expr, bound_level, env) {
        return Some(r);
    }
    match expr {
        Expr::Ln(_) => Some(RecRat::zero()),
        Expr::Neg(a) => Some(-extract_subfield_part_ignoring_new_logs(a, bound_level, env)?),
        Expr::Add(v) => {
            let mut acc = RecRat::zero();
            for item in v {
                acc = &acc + &extract_subfield_part_ignoring_new_logs(item, bound_level, env)?;
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(
            &extract_subfield_part_ignoring_new_logs(a, bound_level, env)?
                - &extract_subfield_part_ignoring_new_logs(b, bound_level, env)?,
        ),
        Expr::Mul(v) => {
            // If a factor is a constant multiple of a new `Ln(...)`, the whole product is a new outer log term -> 0
            if v.iter().any(|f| matches!(f, Expr::Ln(_)) && try_lift_into_existing_subfield(f, bound_level, env).is_none()) {
                return Some(RecRat::zero());
            }
            let mut acc = RecRat::one();
            for item in v {
                acc = &acc * &extract_subfield_part_ignoring_new_logs(item, bound_level, env)?;
            }
            Some(acc)
        }
        Expr::Div(a, b) => {
            let pa = extract_subfield_part_ignoring_new_logs(a, bound_level, env)?;
            let pb = try_lift_into_existing_subfield(b, bound_level, env)?;
            Some(&pa / &pb)
        }
        _ => None,
    }
}

fn match_log_deriv_up_to_level(
    target_deriv: &RecRat,
    level: VarId,
    d_theta: &RecRat,
    env: &TowerEnv,
) -> Option<(RecRat, RecRat)> {
    // Quick direct ratio check `target_deriv / d_theta in C`
    let direct_ratio = target_deriv / d_theta;
    if direct_ratio.is_constant_in_env(env) {
        return Some((RecRat::zero(), direct_ratio));
    }

    // General Q-linear combination across all exp/log tower generators `<= level`
    let mut basis: Vec<(VarId, RecRat)> = Vec::new();
    for v in 0..=level {
        match &env.vars[v] {
            VarKind::Exp { arg_deriv, .. } => basis.push((v, arg_deriv.clone())),
            VarKind::Log { deriv, .. } => basis.push((v, deriv.clone())),
            _ => {}
        }
    }
    let m = basis.len();
    let num_vars = env.vars.len();
    let mut rows = Vec::new();
    let mut rhs = Vec::new();
    for sample_idx in 0..(m + 6) {
        if rows.len() >= m + 2 {
            break;
        }
        let mut pt = Vec::with_capacity(num_vars);
        for v in 0..num_vars {
            pt.push(GaussRat::from_i64(((sample_idx * 7 + v * 11 + 5) % 29 + 2) as i64));
        }
        let Some(tv) = eval_rec_rat(target_deriv, &pt) else { continue };
        let mut row = Vec::with_capacity(m);
        let mut ok = true;
        for (_, bd) in &basis {
            if let Some(bv) = eval_rec_rat(bd, &pt) {
                row.push(bv);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            rows.push(row);
            rhs.push(tv);
        }
    }
    if rows.len() < m {
        return None;
    }
    let sol = solve_gauss_linear_system(&rows, &rhs, m)?;
    let mut p_part = RecRat::zero();
    let mut c_level = RecRat::zero();
    let mut check = RecRat::zero();
    for (k, g) in sol.into_iter().enumerate() {
        if g.is_zero() {
            continue;
        }
        let (vid, ref bd) = basis[k];
        let g_rat = RecRat::from_gauss(g);
        check = &check + &(bd * &g_rat);
        if vid == level {
            c_level = g_rat;
        } else {
            match &env.vars[vid] {
                VarKind::Exp { arg, .. } => {
                    p_part = &p_part + &(arg * &g_rat);
                }
                VarKind::Log { .. } => {
                    p_part = &p_part + &(&RecRat::var(vid) * &g_rat);
                }
                _ => unreachable!(),
            }
        }
    }
    if &check == target_deriv {
        Some((p_part, c_level))
    } else {
        None
    }
}

/// Attempt to express `expr` as a rational `RecRat` using ONLY existing variables `< bound_level` in `env`
/// (with no new outer logarithmic extensions).
fn try_lift_into_existing_subfield(expr: &Expr, bound_level: VarId, env: &TowerEnv) -> Option<RecRat> {
    match expr {
        Expr::Rat(q) => Some(RecRat::from_gauss(GaussRat::from_rat(q.clone()))),
        Expr::ConstI => Some(RecRat::from_gauss(GaussRat::i())),
        Expr::Var => {
            for v in 0..bound_level {
                if matches!(env.vars[v], VarKind::MainVar) {
                    return Some(RecRat::var(v));
                }
            }
            None
        }
        Expr::Neg(a) => Some(-try_lift_into_existing_subfield(a, bound_level, env)?),
        Expr::Add(v) => {
            let mut acc = RecRat::zero();
            for item in v {
                acc = &acc + &try_lift_into_existing_subfield(item, bound_level, env)?;
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(
            &try_lift_into_existing_subfield(a, bound_level, env)?
                - &try_lift_into_existing_subfield(b, bound_level, env)?,
        ),
        Expr::Mul(v) => {
            let mut acc = RecRat::one();
            for item in v {
                acc = &acc * &try_lift_into_existing_subfield(item, bound_level, env)?;
            }
            Some(acc)
        }
        Expr::Div(a, b) => Some(
            &try_lift_into_existing_subfield(a, bound_level, env)?
                / &try_lift_into_existing_subfield(b, bound_level, env)?,
        ),
        Expr::Pow(a, b) => {
            if let Expr::Rat(q) = &**b {
                if let Some(k) = q.to_i64() {
                    if (-32..=32).contains(&k) {
                        return Some(try_lift_into_existing_subfield(a, bound_level, env)?.pow_i32(k as i32));
                    }
                }
            }
            None
        }
        other => {
            for v in 0..bound_level {
                if &env.var_expr(v) == other {
                    return Some(RecRat::var(v));
                }
            }
            None
        }
    }
}

/// Exponential extension `K_k = K_{k-1}(theta_k)` with `theta_k = exp(u_k)`, `D(theta_k) = arg_deriv * theta_k`:
/// 1. Factor `theta_k^m` out of denominator `B(theta_k)` so `theta_k` does not divide `B_tilde(theta_k)`.
/// 2. Partial fraction split into Laurent polynomial `sum_{m=-M}^N p_m theta_k^m` + proper fraction `A_tilde / B_tilde` (`theta_k \nmid B_tilde`).
/// 3. Hermite + Rothstein-Trager on `A_tilde / B_tilde` (adding any degree-0 remainder into `p_0`).
/// 4. Solve RDE `D(y_m) + m * arg_deriv * y_m = p_m` in `K_{k-1}` for each `m != 0`, and recurse on `p_0`!
fn integrate_exp_level(
    f: &RecRat,
    level: VarId,
    arg_deriv: &RecRat,
    var_x: VarId,
    env: &mut TowerEnv,
    obstructions: &mut Vec<LiouvilleObstruction>,
) -> (Expr, RecRat) {
    let (num_u, den_u) = UniPoly::split_rat(f, level);

    // Count power `val_0` of `t = theta_k` dividing `den_u`
    let mut val_0 = 0usize;
    while val_0 < den_u.coeffs.len() && den_u.coeffs[val_0].is_zero() {
        val_0 += 1;
    }
    let b_tilde = UniPoly::from_coeffs(den_u.coeffs[val_0..].to_vec()).make_monic();
    let b_scale = den_u.coeffs[val_0..].last().cloned().unwrap_or_else(RecRat::one);
    let num_scaled = num_u.scale(&b_scale.inv());

    // Split `num_scaled / (t^{val_0} * b_tilde) = laurent_num / t^{val_0} + proper_tilde / b_tilde`
    let (laurent_num, proper_tilde) = if val_0 == 0 {
        num_scaled.div_rem(&b_tilde)
    } else if b_tilde.deg() == Some(0) {
        (num_scaled, UniPoly::zero())
    } else {
        let mut t_pow = vec![RecRat::zero(); val_0 + 1];
        t_pow[val_0] = RecRat::one();
        let t_poly = UniPoly::from_coeffs(t_pow);
        // s * t^{val_0} + r * b_tilde = 1
        let (g_chk, s_bez, r_bez) = t_poly.ext_gcd(&b_tilde);
        debug_assert_eq!(g_chk.deg(), Some(0));
        // num_scaled = (num_scaled * s) * t^{val_0} + (num_scaled * r) * b_tilde
        let (q_adj, a_tilde) = num_scaled.mul(&s_bez).div_rem(&b_tilde);
        let l_num = num_scaled.mul(&r_bez).add(&q_adj.mul(&t_poly));
        (l_num, a_tilde)
    };

    let mut total_anti = Expr::zero();
    let mut total_res = RecRat::zero();
    let mut extra_p0 = RecRat::zero();

    // 1. Proper fraction `proper_tilde / b_tilde` with `theta_k \nmid b_tilde`
    if !proper_tilde.is_zero() {
        let (hermite_rat, sq_num, sq_den) = hermite_reduce(&proper_tilde, &b_tilde, level, env);
        if !hermite_rat.is_zero() {
            total_anti = Expr::add(total_anti, hermite_rat.to_expr(env));
        }
        if !sq_num.is_zero() {
            let (log_anti, f_shift, bad_res) =
                rothstein_trager(&sq_num, &sq_den, level, env, obstructions);
            total_anti = Expr::add(total_anti, log_anti);
            extra_p0 = &extra_p0 + &f_shift;
            total_res = &total_res + &bad_res;
        }
    }

    // 2. Collect Laurent modes `m in Z`: `laurent_num.coeffs[idx]` corresponds to `m = idx - val_0`
    let mut modes: BTreeMap<i32, RecRat> = BTreeMap::new();
    for (idx, coeff) in laurent_num.coeffs.into_iter().enumerate() {
        if !coeff.is_zero() {
            let m = (idx as i32) - (val_0 as i32);
            modes.insert(m, coeff);
        }
    }
    if !extra_p0.is_zero() {
        let cur = modes.remove(&0).unwrap_or_else(RecRat::zero);
        let sum = &cur + &extra_p0;
        if !sum.is_zero() {
            modes.insert(0, sum);
        }
    }

    let theta_expr = env.var_expr(level);

    for (m, pm) in modes {
        if m == 0 {
            let (anti_0, res_0) = integrate_at_level(&pm, level - 1, var_x, env, obstructions);
            total_anti = Expr::add(total_anti, anti_0);
            total_res = &total_res + &res_0;
        } else {
            let f_coeff = arg_deriv * &RecRat::from_i64(m as i64);
            let (y_part, r_rem) = solve_rde_quotient(&f_coeff, &pm, level - 1, env);
            if !y_part.is_zero() {
                let theta_pow_expr = if m == 1 {
                    theta_expr.clone()
                } else {
                    Expr::pow(theta_expr.clone(), Expr::int(m as i64))
                };
                total_anti = Expr::add(total_anti, Expr::mul(y_part.to_expr(env), theta_pow_expr));
            }
            if !r_rem.is_zero() {
                let theta_pow_rat = RecRat::var(level).pow_i32(m);
                let term_res = &r_rem * &theta_pow_rat;
                total_res = &total_res + &term_res;
                obstructions.push(LiouvilleObstruction::RdeNoSolution {
                    generator: theta_expr.to_sympy(),
                    mode: m,
                    equation: format!(
                        "D(y) + ({})*y = {}",
                        f_coeff.to_expr(env).to_sympy(),
                        pm.to_expr(env).to_sympy()
                    ),
                    canonical_residual: term_res.to_expr(env).to_sympy(),
                });
            }
        }
    }

    (total_anti, total_res)
}

/// Risch-Norman Bounded Linear RDE Solver & Canonical Quotient Projection:
/// Given `D(y) + f_coeff * y = g` in `K_{max_var}`, decomposes `g` uniquely inside the Risch-Norman
/// bounded candidate space into:
/// `g = (D(y_part) + f_coeff * y_part) + r_canonical`
/// so that:
/// - whenever an exact solution `y in K_{max_var}` exists, `y_part = y` and `r_canonical = 0`;
/// - whenever no solution exists, `r_canonical != 0` is the minimal-complexity canonical residual!
fn solve_rde_quotient(
    f_coeff: &RecRat,
    g: &RecRat,
    max_var: VarId,
    env: &TowerEnv,
) -> (RecRat, RecRat) {
    if g.is_zero() {
        return (RecRat::zero(), RecRat::zero());
    }

    // Primary Solver: FriCAS's exact, uncapped Rothstein SPDE + Weak/Normal Denominator RDE solver (`spde_rde.rs`)!
    if let Some(y_exact) = crate::spde_rde::solve_risch_de_exact(f_coeff, g, max_var, env) {
        return (y_exact, RecRat::zero());
    }

    // Collect non-constant variables `<= max_var` active in `f_coeff`, `g`, or their derivatives (always include MainVar `x`)
    let mut active_vars = Vec::new();
    for v in 0..=max_var {
        if !env.is_const_var(v) {
            active_vars.push(v);
        }
    }

    // Candidate denominator `Q`: `den(g)` plus Risch special-pole factor `theta_j` for any exponential generator appearing in `f_coeff`
    let mut q_den = g.den.clone();
    for &v in &active_vars {
        if matches!(env.vars[v], VarKind::Exp { .. })
            && (f_coeff.num.deg_in(v) > 0 || f_coeff.den.deg_in(v) > 0)
            && q_den.deg_in(v) == 0
        {
            q_den = &q_den * &RecPoly::var(v);
        }
    }

    // Degree bound per active variable `v` in numerator `P` of `y = P / Q`:
    let mut deg_bounds = Vec::with_capacity(active_vars.len());
    let mut total_basis = 1usize;
    for &v in &active_vars {
        let df_n = f_coeff.num.deg_in(v);
        let df_d = f_coeff.den.deg_in(v);
        let dg_n = g.num.deg_in(v);
        let dg_d = g.den.deg_in(v);
        let dq = q_den.deg_in(v);
        let b = (dg_n + df_d + dq).max(dg_d + df_n) + 2;
        let capped = b.min(8);
        deg_bounds.push(capped);
        total_basis = total_basis.saturating_mul(capped + 1);
    }

    // Keep basis size tractable if many active variables exist simultaneously
    if total_basis > 160 {
        for b in &mut deg_bounds {
            *b = (*b).min(3);
        }
    }

    // Enumerate candidate monomials `M_j / Q` ordered from LOWEST degree to HIGHEST degree
    let mut basis_polys: Vec<(Vec<usize>, RecPoly)> = Vec::new();
    fn gen_monomials(
        idx: usize,
        vars: &[VarId],
        bounds: &[usize],
        cur_exps: &mut Vec<usize>,
        cur_poly: RecPoly,
        out: &mut Vec<(Vec<usize>, RecPoly)>,
    ) {
        if idx == vars.len() {
            out.push((cur_exps.clone(), cur_poly));
            return;
        }
        let v = vars[idx];
        let mut p_pow = RecPoly::one();
        let vp = RecPoly::var(v);
        for e in 0..=bounds[idx] {
            cur_exps.push(e);
            gen_monomials(idx + 1, vars, bounds, cur_exps, &cur_poly * &p_pow, out);
            cur_exps.pop();
            if e < bounds[idx] {
                p_pow = &p_pow * &vp;
            }
        }
    }
    gen_monomials(
        0,
        &active_vars,
        &deg_bounds,
        &mut Vec::new(),
        RecPoly::one(),
        &mut basis_polys,
    );

    // Compute image `L(y_j) = D(y_j) + f_coeff * y_j` for each basis candidate `y_j = P_j / Q`
    let mut y_candidates: Vec<RecRat> = Vec::with_capacity(basis_polys.len());
    let mut images: Vec<RecRat> = Vec::with_capacity(basis_polys.len());
    let mut common_den = g.den.clone();

    for (_, p_poly) in &basis_polys {
        let yj = RecRat::new(p_poly.clone(), q_den.clone());
        let ly = &yj.deriv(env) + &(f_coeff * &yj);
        if !ly.is_zero() {
            let gcd_d = RecPoly::gcd(&common_den, &ly.den);
            let extra = ly.den.exact_div(&gcd_d).unwrap();
            common_den = &common_den * &extra;
        }
        y_candidates.push(yj);
        images.push(ly);
    }

    // Express every `images[j]` and target `g` over `common_den`: `N_j / common_den` and `N_g / common_den`
    // where each numerator `N` is expanded into monomials in `active_vars` with coefficients in the constant field `C`!
    let mut all_monomials: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    let mut img_maps: Vec<BTreeMap<Vec<usize>, RecRat>> = Vec::with_capacity(images.len());

    for ly in &images {
        let scale = common_den.exact_div(&ly.den).unwrap();
        let num_scaled = &ly.num * &scale;
        let mut mmap = BTreeMap::new();
        extract_active_monomials(&num_scaled, &active_vars, &mut vec![0; active_vars.len()], &mut mmap);
        for k in mmap.keys() {
            all_monomials.entry(k.clone()).or_insert(0);
        }
        img_maps.push(mmap);
    }

    let g_scale = common_den.exact_div(&g.den).unwrap();
    let g_num_scaled = &g.num * &g_scale;
    let mut g_map = BTreeMap::new();
    extract_active_monomials(&g_num_scaled, &active_vars, &mut vec![0; active_vars.len()], &mut g_map);
    for k in g_map.keys() {
        all_monomials.entry(k.clone()).or_insert(0);
    }

    // Order monomials by Complexity DESCENDING so Gaussian elimination eliminates complex / high-degree terms
    // in favor of minimal-complexity canonical residual terms!
    // Wait: what distinguishes high-pole vs high-degree over `common_den`?
    // Notice `common_den` has degrees `d_c(v)`. For a term `t = c * prod v_i^{e_i} / common_den`,
    // its net exponent is `n_i = e_i - d_c(v_i)`!
    // Complexity of net exponent `n_i`:
    // - A pole `n_i < 0` of order `|n_i|` has complexity `(1, |n_i|)` (so `1/x^2` is eliminated in favor of `1/x`!)
    // - A polynomial power `n_i >= 0` has complexity `(0, n_i)` (so `x^2` is eliminated in favor of `1`!).
    let den_degs: Vec<i64> = active_vars.iter().map(|&v| common_den.deg_in(v) as i64).collect();
    let mut mon_list: Vec<Vec<usize>> = all_monomials.into_keys().collect();
    mon_list.sort_by(|a, b| {
        let key_fn = |exps: &[usize]| -> (i64, i64, Vec<i64>) {
            let mut max_pole = 0i64;
            let mut sum_pos = 0i64;
            let mut profile = Vec::with_capacity(exps.len());
            for (i, &e) in exps.iter().enumerate() {
                let net = (e as i64) - den_degs[i];
                if net < 0 {
                    max_pole = max_pole.max(-net);
                } else {
                    sum_pos += net;
                }
                profile.push(net.abs());
            }
            (max_pole, sum_pos, profile)
        };
        // Descending order: highest pole order / highest polynomial degree comes FIRST (column 0..)!
        key_fn(b).cmp(&key_fn(a))
    });

    let mon_index: HashMap<Vec<usize>, usize> = mon_list
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let num_mons = mon_list.len();

    // Build operator rows: each candidate `j` gives a row `row_j` of length `num_mons` over constant field `C`,
    // tracking `comb_j = y_candidates[j]` alongside `row_j` so row operations track the exact preimage `y`!
    let mut op_rows: Vec<(Vec<RecRat>, RecRat)> = Vec::new();
    for (j, mmap) in img_maps.into_iter().enumerate() {
        if mmap.is_empty() {
            continue;
        }
        let mut row = vec![RecRat::zero(); num_mons];
        for (m, coeff) in mmap {
            row[mon_index[&m]] = coeff;
        }
        op_rows.push((row, y_candidates[j].clone()));
    }

    // Row-reduce `op_rows` into Reduced Row Echelon Form over the exact constant field `C`!
    let mut piv_row = 0usize;
    let mut pivots: Vec<(usize, usize)> = Vec::new(); // (col, row)
    for col in 0..num_mons {
        let mut found = None;
        for r in piv_row..op_rows.len() {
            if !op_rows[r].0[col].is_zero() {
                found = Some(r);
                break;
            }
        }
        let Some(r_best) = found else { continue };
        op_rows.swap(piv_row, r_best);
        let inv = op_rows[piv_row].0[col].inv();
        for c in col..num_mons {
            op_rows[piv_row].0[c] = &op_rows[piv_row].0[c] * &inv;
        }
        op_rows[piv_row].1 = &op_rows[piv_row].1 * &inv;

        for r in 0..op_rows.len() {
            if r != piv_row && !op_rows[r].0[col].is_zero() {
                let factor = op_rows[r].0[col].clone();
                let piv_y = op_rows[piv_row].1.clone();
                for c in col..num_mons {
                    let sub = &factor * &op_rows[piv_row].0[c];
                    op_rows[r].0[c] = &op_rows[r].0[c] - &sub;
                }
                op_rows[r].1 = &op_rows[r].1 - &(&factor * &piv_y);
            }
        }
        pivots.push((col, piv_row));
        piv_row += 1;
    }

    // Project target vector `g_vec` modulo the RREF pivot rows!
    let mut g_vec = vec![RecRat::zero(); num_mons];
    for (m, coeff) in g_map {
        g_vec[mon_index[&m]] = coeff;
    }

    let mut y_peeled = RecRat::zero();
    for (col, r) in pivots {
        let factor = g_vec[col].clone();
        if !factor.is_zero() {
            for c in col..num_mons {
                let sub = &factor * &op_rows[r].0[c];
                g_vec[c] = &g_vec[c] - &sub;
            }
            y_peeled = &y_peeled + &(&factor * &op_rows[r].1);
        }
    }

    // Canonical residual `r_rat = g - L(y_peeled)` (equals `(sum g_vec[c] * mon_c) / common_den` by linearity)
    let _ = common_den;
    let ly_peeled = &y_peeled.deriv(env) + &(f_coeff * &y_peeled);
    let r_rat = g - &ly_peeled;

    (y_peeled, r_rat)
}

/// Decompose a `RecPoly` into active non-constant monomials `exps` with constant coefficients `RecRat` in `C`.
fn extract_active_monomials(
    p: &RecPoly,
    active_vars: &[VarId],
    cur_exps: &mut Vec<usize>,
    out: &mut BTreeMap<Vec<usize>, RecRat>,
) {
    if p.is_zero() {
        return;
    }
    match p {
        RecPoly::Const(_) => {
            let entry = out.entry(cur_exps.clone()).or_insert_with(RecRat::zero);
            *entry = &*entry + &RecRat::from_poly(p.clone());
        }
        RecPoly::Poly { var, coeffs } => {
            if let Some(pos) = active_vars.iter().position(|v| v == var) {
                for (deg, c) in coeffs.iter().enumerate() {
                    if !c.is_zero() {
                        cur_exps[pos] += deg;
                        extract_active_monomials(c, active_vars, cur_exps, out);
                        cur_exps[pos] -= deg;
                    }
                }
            } else {
                // Constant parameter `var` (`D(var) = 0`): whole `p` is in `C`!
                let entry = out.entry(cur_exps.clone()).or_insert_with(RecRat::zero);
                *entry = &*entry + &RecRat::from_poly(p.clone());
            }
        }
    }
}

/// Multi-point complex numerical check that `D(integrable_part) + residual_expr == original_expr`!
pub fn verify_decomposition_numerically(orig: &Expr, anti: &Expr, residual: &Expr) -> bool {
    let test_pts = [
        Complex64::new(1.37, 0.23),
        Complex64::new(0.68, 0.41),
        Complex64::new(1.89, -0.31),
        Complex64::new(-0.53, 0.77),
    ];
    let h = 1e-7;
    let mut checked = 0usize;
    for z in test_pts {
        let Some(f_val) = orig.eval_complex(z) else { continue };
        let Some(r_val) = residual.eval_complex(z) else { continue };
        let zp = Complex64::new(z.re + h, z.im);
        let zm = Complex64::new(z.re - h, z.im);
        let (Some(fp), Some(fm)) = (anti.eval_complex(zp), anti.eval_complex(zm)) else { continue };
        if !f_val.is_finite() || !r_val.is_finite() || !fp.is_finite() || !fm.is_finite() {
            continue;
        }
        if f_val.norm() > 1e8 || fp.norm() > 1e8 {
            continue;
        }
        let d_num = Complex64::new((fp.re - fm.re) / (2.0 * h), (fp.im - fm.im) / (2.0 * h));
        let recon = d_num.add(r_val);
        let err = recon.sub(f_val).norm();
        let scale = 1.0 + f_val.norm() + d_num.norm();
        if err > 1e-4 * scale {
            return false;
        }
        checked += 1;
    }
    checked > 0
}
