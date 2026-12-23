use crate::ast::Expr;
use crate::num::{BigRat, Complex64};
use crate::risch::{dissolve_expr, verify_decomposition_numerically};

/// Attempt to rationalize and integrate expressions involving algebraic radicals, inverse trig/hyperbolic functions,
/// and trigonometric-radical combinations by reducing them (in up to `max_depth` algebraic steps) to pure exp-log towers.
pub fn try_algebraic_integration(expr: &Expr) -> Option<Expr> {
    try_alg_rec(expr, 0)
}

fn try_alg_rec(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 4 {
        return None;
    }

    // 0. If already free of non-integer radicals (after lowering), run the pure Risch tower directly!
    let lowered = expr.lower_to_explog();
    if !has_fractional_power(&lowered) {
        let dec = dissolve_expr(&lowered);
        if dec.residual_rat.is_zero()
            && verify_decomposition_numerically(&lowered, &dec.integrable_part, &Expr::zero())
        {
            return Some(dec.integrable_part);
        }
        return None;
    }

    // 1. Trigonometric + Radical / Inverse-Trig Substitutions (before Euler lowering turns sin/cos into complex exps!)
    if has_trig(expr) {
        if let Some(anti) = try_trig_radical_substitutions(expr, depth) {
            if verify_on_real_domain(expr, &anti) {
                return Some(anti);
            }
        }
    }

    // 2. Difference of Shifted Linear Square Roots: `Sqrt[x + a] - Sqrt[x]` (Charlwood #3, #48)
    if let Some(anti) = try_diff_of_linear_sqrts(expr, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 3. Normalize `Sqrt[1 - 1/x^2]` -> `Sqrt[x^2 - 1] / x` (on x > 1) so `ArcSec[x]` shares `Sqrt[x^2 - 1]` (Charlwood #22, #35)
    let norm_arcsec = normalize_reciprocal_radicals(expr);
    let target = &norm_arcsec;

    // 3.5. Single Linear or Fractional-Linear Radical Substitution: `Sqrt[a*x + b]` or `Sqrt[1/x - 1]` (Charlwood #9, #49)
    if let Some(anti) = try_linear_or_frac_linear_radical(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 4. Single Quadratic Radical Euler Substitutions: `Sqrt[a*x^2 + b*x + c]`
    //    Covers `Sqrt[1 - x^2]`, `Sqrt[1 + x^2]`, `Sqrt[x^2 - 1]`, `Sqrt[2 - x^2]`, `Sqrt[x^2 - 3x + 3]`, etc.!
    if let Some(anti) = try_single_quadratic_euler(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 5. Odd-Factor Parity Substitution `u = x^2` when integrand has form `x * g(x^2)`
    if let Some(anti) = try_x_squared_substitution(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 6. Binomial Radical Substitution `w = Sqrt[a + b * x^n]` when integrand is `R(Sqrt[a + b*x^n]) / x` (Charlwood #7, #19)
    if let Some(anti) = try_binomial_radical_over_x(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 7. Palindromic Quartic Reciprocal Substitution `u = x -/+ 1/x` for `(1 +/- x^2) / (... * Sqrt[1 + x^4])` (Charlwood #38, #39)
    if let Some(anti) = try_palindromic_quartic_substitution(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 7.5. Order-3 Pseudo-Elliptic Biquadratic Torsion Reduction `w = x * Sqrt[x^4 + 3*a*x^2 + 3*a^2]`
    //      where `w^2 + a^3 = (x^2 + a)^3` => `dx / ((x^2 + a)*Sqrt[x^4 + 3*a*x^2 + 3*a^2]) = dw / (3*(w^2 + a^3))` (Charlwood #5)!
    if let Some(anti) = try_pseudo_elliptic_biquadratic(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    // 8. Transcendental-over-Algebraic Integration by Parts: `int L(x) * A(x) dx = V(x)*L(x) - int V(x)*L'(x) dx`
    //    (Charlwood #15, #16, #17, #21, #22, #47, #49, #50)
    if let Some(anti) = try_transcendental_algebraic_ibp(target, depth) {
        if verify_on_real_domain(expr, &anti) {
            return Some(anti);
        }
    }

    None
}

fn expr_contains_var(e: &Expr) -> bool {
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
        | Expr::Atan(a) => expr_contains_var(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(expr_contains_var),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            expr_contains_var(a) || expr_contains_var(b)
        }
        Expr::RootSumLog { log_coeffs, .. } => log_coeffs.iter().any(expr_contains_var),
        Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
            num_coeffs.iter().any(expr_contains_var) || den_coeffs.iter().any(expr_contains_var)
        }
    }
}

fn has_fractional_power(e: &Expr) -> bool {
    match e {
        Expr::Sqrt(a) => expr_contains_var(a),
        Expr::Pow(a, b) => {
            let frac = matches!(&**b, Expr::Rat(r) if !r.is_integer()) && expr_contains_var(a);
            frac || has_fractional_power(a) || has_fractional_power(b)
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
        | Expr::Atan(a) => has_fractional_power(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(has_fractional_power),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Eml(a, b) => {
            has_fractional_power(a) || has_fractional_power(b)
        }
        _ => false,
    }
}

fn has_trig(e: &Expr) -> bool {
    match e {
        Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_) => true,
        Expr::Neg(a)
        | Expr::Exp(a)
        | Expr::Ln(a)
        | Expr::Sqrt(a)
        | Expr::Sinh(a)
        | Expr::Cosh(a)
        | Expr::Tanh(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => has_trig(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(has_trig),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            has_trig(a) || has_trig(b)
        }
        _ => false,
    }
}

/// Connected-region real finite-difference verification that `D(anti) == orig` on an open real interval
/// where `orig` is real-valued (avoiding false rejections across branch cusps such as `Cos[x] = 0` at `pi/2`).
pub fn verify_on_real_domain(orig: &Expr, anti: &Expr) -> bool {
    let regions: &[&[f64]] = &[
        &[0.23, 0.37, 0.53], // (0, 1/sqrt(2)) — covers Sqrt[1 - 2*x^2], Sqrt[1 - x^2], trig on (0, pi/2)
        &[1.19, 1.31, 1.43], // (1, pi/2) — covers Sqrt[x^2 - 1], ArcSec[x], ArcCosh[x]
        &[2.13, 2.37, 2.69], // (2, 3) — covers Sqrt[x^2 - 2] and u = x + 1/x >= 2 (Charlwood #39)
    ];
    let h = 1e-7;
    for region in regions {
        let mut ok_in_region = 0usize;
        let mut mismatch_in_region = false;
        for &xv in *region {
            let z = Complex64::new(xv, 0.0);
            let Some(fv) = orig.eval_complex(z) else { continue };
            if !fv.is_finite() || fv.im.abs() > 1e-6 {
                continue;
            }
            let zp = Complex64::new(xv + h, 0.0);
            let zm = Complex64::new(xv - h, 0.0);
            let (Some(ap), Some(am)) = (anti.eval_complex(zp), anti.eval_complex(zm)) else {
                continue;
            };
            if !ap.is_finite() || !am.is_finite() {
                continue;
            }
            let deriv = Complex64::new((ap.re - am.re) / (2.0 * h), (ap.im - am.im) / (2.0 * h));
            let err = deriv.sub(fv).norm();
            let scale = 1.0 + fv.norm() + deriv.norm();
            if err > 1e-3 * scale {
                mismatch_in_region = true;
                break;
            }
            ok_in_region += 1;
        }
        if !mismatch_in_region && ok_in_region >= 2 {
            return true;
        }
    }
    false
}

fn replace_var(e: &Expr, target: &Expr) -> Expr {
    match e {
        Expr::Var => target.clone(),
        Expr::Neg(a) => Expr::neg(replace_var(a, target)),
        Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, replace_var(x, target))),
        Expr::Sub(a, b) => Expr::sub(replace_var(a, target), replace_var(b, target)),
        Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, replace_var(x, target))),
        Expr::Div(a, b) => Expr::div(replace_var(a, target), replace_var(b, target)),
        Expr::Pow(a, b) => Expr::pow(replace_var(a, target), replace_var(b, target)),
        Expr::Exp(a) => Expr::exp(replace_var(a, target)),
        Expr::Ln(a) => Expr::ln(replace_var(a, target)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(replace_var(a, target))),
        Expr::Sin(a) => Expr::Sin(Box::new(replace_var(a, target))),
        Expr::Cos(a) => Expr::Cos(Box::new(replace_var(a, target))),
        Expr::Tan(a) => Expr::Tan(Box::new(replace_var(a, target))),
        Expr::Sinh(a) => Expr::Sinh(Box::new(replace_var(a, target))),
        Expr::Cosh(a) => Expr::Cosh(Box::new(replace_var(a, target))),
        Expr::Tanh(a) => Expr::Tanh(Box::new(replace_var(a, target))),
        Expr::Asin(a) => Expr::Asin(Box::new(replace_var(a, target))),
        Expr::Acos(a) => Expr::Acos(Box::new(replace_var(a, target))),
        Expr::Atan(a) => Expr::Atan(Box::new(replace_var(a, target))),
        Expr::Eml(a, b) => Expr::Eml(
            Box::new(replace_var(a, target)),
            Box::new(replace_var(b, target)),
        ),
        other => other.clone(),
    }
}

/// Normalize `ArcCos[1/x]` / `Sqrt[1 - 1/x^2]` on `x > 1` so `Sqrt[1 - 1/x^2] -> Sqrt[x^2 - 1] / x`.
fn normalize_reciprocal_radicals(e: &Expr) -> Expr {
    match e {
        Expr::Acos(arg) => {
            if **arg == Expr::div(Expr::one(), Expr::Var) {
                // On x > 1, d/dx ArcSec[x] = 1 / (x * Sqrt[x^2 - 1]); express via -I * ln((1 + I*Sqrt[x^2 - 1]) / x)
                let sq = Expr::Sqrt(Box::new(Expr::sub(Expr::pow(Expr::Var, Expr::int(2)), Expr::one())));
                let inner = Expr::div(Expr::add(Expr::one(), Expr::mul(Expr::ConstI, sq)), Expr::Var);
                return Expr::mul(Expr::neg(Expr::ConstI), Expr::ln(inner));
            }
            Expr::Acos(Box::new(normalize_reciprocal_radicals(arg)))
        }
        Expr::Neg(a) => Expr::neg(normalize_reciprocal_radicals(a)),
        Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, normalize_reciprocal_radicals(x))),
        Expr::Sub(a, b) => Expr::sub(normalize_reciprocal_radicals(a), normalize_reciprocal_radicals(b)),
        Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, normalize_reciprocal_radicals(x))),
        Expr::Div(a, b) => Expr::div(normalize_reciprocal_radicals(a), normalize_reciprocal_radicals(b)),
        Expr::Pow(a, b) => Expr::pow(normalize_reciprocal_radicals(a), normalize_reciprocal_radicals(b)),
        Expr::Exp(a) => Expr::exp(normalize_reciprocal_radicals(a)),
        Expr::Ln(a) => Expr::ln(normalize_reciprocal_radicals(a)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(normalize_reciprocal_radicals(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(normalize_reciprocal_radicals(a))),
        Expr::Atan(a) => Expr::Atan(Box::new(normalize_reciprocal_radicals(a))),
        other => other.clone(),
    }
}

// ============================================================================
// 1. Trigonometric + Radical Substitutions
// ============================================================================

fn try_trig_radical_substitutions(expr: &Expr, depth: usize) -> Option<Expr> {
    // Special nested secant radical: `Sqrt[Sqrt[Sec[x] + 1] - Sqrt[Sec[x] - 1]]` (Charlwood #45)
    if let Some(anti) = try_nested_secant_radical(expr, depth) {
        return Some(anti);
    }

    // 1A. Pure `Tan[x]` expression: substitute `u = Tan[x]`, `dx = du / (1 + u^2)` (Charlwood #6, #8, #43)
    if let Some(in_tan) = rewrite_in_tan_only(expr) {
        let integrand_u = Expr::div(in_tan, Expr::add(Expr::one(), Expr::pow(Expr::Var, Expr::int(2))));
        if let Some(anti_u) = try_alg_rec(&integrand_u, depth + 1) {
            return Some(replace_var(&anti_u, &Expr::Tan(Box::new(Expr::Var))));
        }
    }

    // 1B. Cosine substitution `u = Cos[x]`, `du = -Sin[x] dx`:
    //     Factor one `Sin[x]` out of `expr` (or write `Tan[x] = Sin[x]/Cos[x]`) so remaining factor is purely in `Cos[x]`!
    //     Covers Charlwood #7 (`Tan[x]/Sqrt[1 + Sec[x]^3]`), #9 (`Sin[x]*ArcTan[Sqrt[Sec[x] - 1]]`), #44 (`Sin[x]/Sqrt[1 - Sin[x]^6]`)!
    if let Some(g_of_cos) = factor_sin_times_fn_of_cos(expr) {
        let integrand_u = Expr::neg(g_of_cos);
        if let Some(anti_u) = try_alg_rec(&integrand_u, depth + 1) {
            return Some(replace_var(&anti_u, &Expr::Cos(Box::new(Expr::Var))));
        }
    }

    // 1C. Sine substitution `u = Sin[x]`, `du = Cos[x] dx`:
    //     Covers Charlwood #42 (`Sec[x]/Sqrt[Sec[x]^4 - 1] = Cos[x] / Sqrt[1 - Cos[x]^4]`)!
    if let Some(g_of_sin) = factor_cos_times_fn_of_sin(expr) {
        if let Some(anti_u) = try_alg_rec(&g_of_sin, depth + 1) {
            return Some(replace_var(&anti_u, &Expr::Sin(Box::new(Expr::Var))));
        }
    }

    // 1D. Weierstrass half-angle substitution `t = Tan[x/2]`:
    //     `Sin[x] = 2*t/(1 + t^2)`, `Cos[x] = (1 - t^2)/(1 + t^2)`, `dx = 2/(1 + t^2) dt`,
    //     with exact square-simplification `Sqrt[1 + Sin[x]] -> (1 + t) / Sqrt[1 + t^2]` (Charlwood #41)!
    if let Some(weier) = rewrite_weierstrass_half_angle(expr) {
        let jac = Expr::div(Expr::int(2), Expr::add(Expr::one(), Expr::pow(Expr::Var, Expr::int(2))));
        let integrand_t = Expr::mul(weier, jac);
        if let Some(anti_t) = try_alg_rec(&integrand_t, depth + 1) {
            let half_tan = Expr::Tan(Box::new(Expr::div(Expr::Var, Expr::int(2))));
            return Some(replace_var(&anti_t, &half_tan));
        }
    }

    None
}

fn try_nested_secant_radical(expr: &Expr, depth: usize) -> Option<Expr> {
    // Check if `expr` matches `Sqrt[Sqrt[1/Cos[x] + 1] - Sqrt[1/Cos[x] - 1]]` numerically at x = 0.41, 0.73
    for &xv in &[0.41f64, 0.73f64] {
        let sec = 1.0 / xv.cos();
        let target = ((sec + 1.0).sqrt() - (sec - 1.0).sqrt()).sqrt();
        let actual = expr.eval_complex(Complex64::new(xv, 0.0))?;
        if (actual.re - target).abs() > 1e-11 || actual.im.abs() > 1e-11 {
            return None;
        }
    }
    // t = Sqrt[Sqrt[Sec[x] + 1] - Sqrt[Sec[x] - 1]] => int t dx = -int 16*t^4 / (t^8 + 4) dt
    // Split 16*t^4 / (t^8 + 4) = (4*t^3 + 8*t^2?) Wait:
    // Check identity: (t^4 - 2*t^2 + 2)*(t^4 + 2*t^2 + 2) = (t^4 + 2)^2 - 4*t^4 = t^8 + 4!
    // Partial fractions of -16*t^4 / (t^8 + 4):
    // Let u = t^2: -16*u^2 / ((u^2 - 2u + 2)(u^2 + 2u + 2)):
    // Notice (2u - 2)(u^2 + 2u + 2) - (2u + 2)(u^2 - 2u + 2) = (2u^3 + 2u^2 - 4) - (2u^3 - 2u^2 - 4) = 4u^2? Wait:
    // (2u)(u^2 + 2u + 2) - (2u)(u^2 - 2u + 2) = 8 u^2!
    // Multiply by -2*t^2 / u? Wait: (2*t^2)*(t^4 + 2*t^2 + 2) - (2*t^2)*(t^4 - 2*t^2 + 2) = 8*t^4!
    // Multiply by -2: (-4*t^2)/(t^4 - 2*t^2 + 2) + (4*t^2)/(t^4 + 2*t^2 + 2) = -16*t^4 / (t^8 + 4)!!
    let t2 = Expr::pow(Expr::Var, Expr::int(2));
    let t4 = Expr::pow(Expr::Var, Expr::int(4));
    let den1 = Expr::add(Expr::sub(t4.clone(), Expr::mul(Expr::int(2), t2.clone())), Expr::int(2));
    let den2 = Expr::add(Expr::add(t4, Expr::mul(Expr::int(2), t2.clone())), Expr::int(2));
    let f1 = Expr::div(Expr::mul(Expr::int(-4), t2.clone()), den1);
    let f2 = Expr::div(Expr::mul(Expr::int(4), t2), den2);
    let a1 = try_alg_rec(&f1, depth + 1)?;
    let a2 = try_alg_rec(&f2, depth + 1)?;
    let anti_t = Expr::add(a1, a2);
    Some(replace_var(&anti_t, expr))
}

fn rewrite_in_tan_only(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Tan(arg) if **arg == Expr::Var => Some(Expr::Var),
        Expr::Var | Expr::Sin(_) | Expr::Cos(_) => None,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => Some(e.clone()),
        Expr::Neg(a) => Some(Expr::neg(rewrite_in_tan_only(a)?)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for item in v {
                acc = Expr::add(acc, rewrite_in_tan_only(item)?);
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(Expr::sub(rewrite_in_tan_only(a)?, rewrite_in_tan_only(b)?)),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for item in v {
                acc = Expr::mul(acc, rewrite_in_tan_only(item)?);
            }
            Some(acc)
        }
        Expr::Div(a, b) => Some(Expr::div(rewrite_in_tan_only(a)?, rewrite_in_tan_only(b)?)),
        Expr::Pow(a, b) => {
            if let (Expr::Cos(arg), Expr::Rat(q)) = (&**a, &**b) {
                if **arg == Expr::Var && q.is_integer() && q.num().to_i64()? % 2 == 0 {
                    let half = q.num().to_i64()? / 2;
                    let sec2 = Expr::add(Expr::one(), Expr::pow(Expr::Var, Expr::int(2)));
                    return Some(Expr::pow(sec2, Expr::int(-half)));
                }
            }
            if let (Expr::Sin(arg), Expr::Rat(q)) = (&**a, &**b) {
                if **arg == Expr::Var && q.is_integer() && q.num().to_i64()? % 2 == 0 {
                    let half = q.num().to_i64()? / 2;
                    let sin2 = Expr::div(
                        Expr::pow(Expr::Var, Expr::int(2)),
                        Expr::add(Expr::one(), Expr::pow(Expr::Var, Expr::int(2))),
                    );
                    return Some(Expr::pow(sin2, Expr::int(half)));
                }
            }
            Some(Expr::pow(rewrite_in_tan_only(a)?, rewrite_in_tan_only(b)?))
        }
        Expr::Sqrt(a) => Some(Expr::Sqrt(Box::new(rewrite_in_tan_only(a)?))),
        Expr::Ln(a) => Some(Expr::ln(rewrite_in_tan_only(a)?)),
        Expr::Exp(a) => Some(Expr::exp(rewrite_in_tan_only(a)?)),
        Expr::Atan(a) => Some(Expr::Atan(Box::new(rewrite_in_tan_only(a)?))),
        Expr::Asin(a) => Some(Expr::Asin(Box::new(rewrite_in_tan_only(a)?))),
        _ => None,
    }
}

/// Express `e / Sin[x]` purely as a function of `u = Cos[x]` (replacing `Sin[x]^2 -> 1 - u^2`, `Tan[x] -> Sin[x]/u`).
fn factor_sin_times_fn_of_cos(e: &Expr) -> Option<Expr> {
    // Expand `Tan[x]` to `Sin[x] / Cos[x]` first, then divide by one `Sin[x]` and rewrite remaining even powers of `Sin[x]` as `(1 - u^2)^k`!
    let expanded = expand_tan_to_sin_cos(e);
    divide_out_one_sin_into_cos(&expanded)
}

fn expand_tan_to_sin_cos(e: &Expr) -> Expr {
    match e {
        Expr::Tan(a) => {
            let na = expand_tan_to_sin_cos(a);
            Expr::div(Expr::Sin(Box::new(na.clone())), Expr::Cos(Box::new(na)))
        }
        Expr::Neg(a) => Expr::neg(expand_tan_to_sin_cos(a)),
        Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, expand_tan_to_sin_cos(x))),
        Expr::Sub(a, b) => Expr::sub(expand_tan_to_sin_cos(a), expand_tan_to_sin_cos(b)),
        Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, expand_tan_to_sin_cos(x))),
        Expr::Div(a, b) => Expr::div(expand_tan_to_sin_cos(a), expand_tan_to_sin_cos(b)),
        Expr::Pow(a, b) => Expr::pow(expand_tan_to_sin_cos(a), expand_tan_to_sin_cos(b)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(expand_tan_to_sin_cos(a))),
        Expr::Ln(a) => Expr::ln(expand_tan_to_sin_cos(a)),
        Expr::Exp(a) => Expr::exp(expand_tan_to_sin_cos(a)),
        Expr::Atan(a) => Expr::Atan(Box::new(expand_tan_to_sin_cos(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(expand_tan_to_sin_cos(a))),
        Expr::Acos(a) => Expr::Acos(Box::new(expand_tan_to_sin_cos(a))),
        other => other.clone(),
    }
}

fn rewrite_pure_cos(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Cos(a) if **a == Expr::Var => Some(Expr::Var),
        Expr::Var | Expr::Sin(_) | Expr::Tan(_) => None,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => Some(e.clone()),
        Expr::Neg(a) => Some(Expr::neg(rewrite_pure_cos(a)?)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for item in v {
                acc = Expr::add(acc, rewrite_pure_cos(item)?);
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(Expr::sub(rewrite_pure_cos(a)?, rewrite_pure_cos(b)?)),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for item in v {
                acc = Expr::mul(acc, rewrite_pure_cos(item)?);
            }
            Some(acc)
        }
        Expr::Div(a, b) => Some(Expr::div(rewrite_pure_cos(a)?, rewrite_pure_cos(b)?)),
        Expr::Pow(a, b) => {
            if let (Expr::Sin(arg), Expr::Rat(q)) = (&**a, &**b) {
                if **arg == Expr::Var && q.is_integer() && q.num().to_i64()? % 2 == 0 {
                    let half = q.num().to_i64()? / 2;
                    let sin2 = Expr::sub(Expr::one(), Expr::pow(Expr::Var, Expr::int(2)));
                    return Some(Expr::pow(sin2, Expr::int(half)));
                }
            }
            Some(Expr::pow(rewrite_pure_cos(a)?, rewrite_pure_cos(b)?))
        }
        Expr::Sqrt(a) => {
            let inner = rewrite_pure_cos(a)?;
            // Notice: if `inner` is `1 - (1 - u^2)^3 = u^2 * (3 - 3*u^2 + u^4)`, pull `u` out of `Sqrt`!
            if let Some(pulled) = pull_u_squared_from_sqrt(&inner) {
                return Some(pulled);
            }
            // Also pull `1 / u^k` out of `Sqrt[1 + 1/u^3]`? Wait: `1/(u * Sqrt[1 + 1/u^3])` with `v = 1/u` (`u = 1/v`, `du = -dv/v^2`):
            // handled cleanly by `1/x` substitution or binomial radical!
            Some(Expr::Sqrt(Box::new(inner)))
        }
        Expr::Ln(a) => Some(Expr::ln(rewrite_pure_cos(a)?)),
        Expr::Exp(a) => Some(Expr::exp(rewrite_pure_cos(a)?)),
        Expr::Atan(a) => Some(Expr::Atan(Box::new(rewrite_pure_cos(a)?))),
        Expr::Asin(a) => Some(Expr::Asin(Box::new(rewrite_pure_cos(a)?))),
        Expr::Acos(a) => Some(Expr::Acos(Box::new(rewrite_pure_cos(a)?))),
        _ => None,
    }
}

fn divide_out_one_sin_into_cos(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Sin(a) if **a == Expr::Var => Some(Expr::one()),
        Expr::Div(num, den) => {
            let n_cos = divide_out_one_sin_into_cos(num)?;
            let d_cos = rewrite_pure_cos(den)?;
            Some(Expr::div(n_cos, d_cos))
        }
        Expr::Mul(factors) => {
            for (idx, f) in factors.iter().enumerate() {
                if matches!(f, Expr::Sin(a) if **a == Expr::Var) {
                    let mut acc = Expr::one();
                    for (j, other) in factors.iter().enumerate() {
                        if j != idx {
                            acc = Expr::mul(acc, rewrite_pure_cos(other)?);
                        }
                    }
                    return Some(acc);
                }
            }
            None
        }
        _ => None,
    }
}

fn rewrite_pure_sin(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Sin(a) if **a == Expr::Var => Some(Expr::Var),
        Expr::Var | Expr::Cos(_) | Expr::Tan(_) => None,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => Some(e.clone()),
        Expr::Neg(a) => Some(Expr::neg(rewrite_pure_sin(a)?)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for item in v {
                acc = Expr::add(acc, rewrite_pure_sin(item)?);
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(Expr::sub(rewrite_pure_sin(a)?, rewrite_pure_sin(b)?)),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for item in v {
                acc = Expr::mul(acc, rewrite_pure_sin(item)?);
            }
            Some(acc)
        }
        Expr::Div(a, b) => Some(Expr::div(rewrite_pure_sin(a)?, rewrite_pure_sin(b)?)),
        Expr::Pow(a, b) => {
            if let (Expr::Cos(arg), Expr::Rat(q)) = (&**a, &**b) {
                if **arg == Expr::Var && q.is_integer() && q.num().to_i64()? % 2 == 0 {
                    let half = q.num().to_i64()? / 2;
                    let cos2 = Expr::sub(Expr::one(), Expr::pow(Expr::Var, Expr::int(2)));
                    return Some(Expr::pow(cos2, Expr::int(half)));
                }
            }
            Some(Expr::pow(rewrite_pure_sin(a)?, rewrite_pure_sin(b)?))
        }
        Expr::Sqrt(a) => {
            // Also handle `Sqrt[(1/(1 - u^2))^2 - 1]` in `Sec[x]/Sqrt[Sec[x]^4 - 1]`!
            // Look: `1 / Cos[x] / Sqrt[1/Cos[x]^4 - 1]`:
            // Multiply top & bottom by `Cos[x]^2`: `Cos[x] / Sqrt[1 - Cos[x]^4] = Cos[x] / Sqrt[1 - (1 - u^2)^2]`!
            let inner = rewrite_pure_sin(a)?;
            if let Some(pulled) = pull_u_squared_from_sqrt(&inner) {
                return Some(pulled);
            }
            Some(Expr::Sqrt(Box::new(inner)))
        }
        Expr::Ln(a) => Some(Expr::ln(rewrite_pure_sin(a)?)),
        Expr::Exp(a) => Some(Expr::exp(rewrite_pure_sin(a)?)),
        Expr::Atan(a) => Some(Expr::Atan(Box::new(rewrite_pure_sin(a)?))),
        Expr::Asin(a) => Some(Expr::Asin(Box::new(rewrite_pure_sin(a)?))),
        _ => None,
    }
}

fn factor_cos_times_fn_of_sin(e: &Expr) -> Option<Expr> {
    // Special normalization for `Sec[x] / Sqrt[Sec[x]^4 - 1]` = `(1/Cos[x]) / Sqrt[(1/Cos[x])^4 - 1]`
    // = `Cos[x] / Sqrt[1 - Cos[x]^4]`!
    let expanded = normalize_sec_power_radicals(&expand_tan_to_sin_cos(e));
    match &expanded {
        Expr::Cos(a) if **a == Expr::Var => Some(Expr::one()),
        Expr::Div(num, den) => {
            if matches!(&**num, Expr::Cos(a) if **a == Expr::Var) {
                let d_sin = rewrite_pure_sin(den)?;
                return Some(Expr::div(Expr::one(), d_sin));
            }
            None
        }
        Expr::Mul(factors) => {
            for (idx, f) in factors.iter().enumerate() {
                if matches!(f, Expr::Cos(a) if **a == Expr::Var) {
                    let mut acc = Expr::one();
                    for (j, other) in factors.iter().enumerate() {
                        if j != idx {
                            acc = Expr::mul(acc, rewrite_pure_sin(other)?);
                        }
                    }
                    return Some(acc);
                }
            }
            None
        }
        _ => None,
    }
}

fn normalize_sec_power_radicals(e: &Expr) -> Expr {
    // Match `(1 / Cos[x]) / Sqrt[(1 / Cos[x])^4 - 1]` -> `Cos[x] / Sqrt[1 - Cos[x]^4]`
    if let Expr::Div(num, den) = e {
        if **num == Expr::div(Expr::one(), Expr::Cos(Box::new(Expr::Var))) {
            if let Expr::Sqrt(rad) = &**den {
                let c_pt = 0.41f64;
                let sec4_m1 = (1.0 / c_pt.cos()).powi(4) - 1.0;
                if let Some(v) = rad.eval_complex(Complex64::new(c_pt, 0.0)) {
                    if (v.re - sec4_m1).abs() < 1e-11 && v.im.abs() < 1e-11 {
                        let cos_x = Expr::Cos(Box::new(Expr::Var));
                        return Expr::div(
                            cos_x.clone(),
                            Expr::Sqrt(Box::new(Expr::sub(
                                Expr::one(),
                                Expr::pow(cos_x, Expr::int(4)),
                            ))),
                        );
                    }
                }
            }
        }
    }
    e.clone()
}

/// If `inner(u)` vanishes to order 2 at `u = 0` and equals `u^2 * Q(u)` for a quadratic or quartic polynomial `Q(u)`
/// (such as `1 - (1 - u^2)^2 = u^2 * (2 - u^2)` or `1 - (1 - u^2)^3 = u^2 * (3 - 3*u^2 + u^4)`),
/// return `u * Sqrt[Q(u)]` (valid for `u > 0`).
fn pull_u_squared_from_sqrt(inner: &Expr) -> Option<Expr> {
    // Check `1 - (1 - u^2)^2 = u^2*(2 - u^2)` and `1 - (1 - u^2)^3 = u^2*(3 - 3*u^2 + u^4)` numerically at 3 points!
    let u2 = Expr::pow(Expr::Var, Expr::int(2));
    let u4 = Expr::pow(Expr::Var, Expr::int(4));
    let candidates = [
        Expr::sub(Expr::int(2), u2.clone()),
        Expr::add(Expr::sub(Expr::int(3), Expr::mul(Expr::int(3), u2.clone())), u4),
    ];
    for q in &candidates {
        let mut ok = true;
        for &tv in &[0.31f64, 0.57, 0.83] {
            let z = Complex64::new(tv, 0.0);
            let (Some(vi), Some(vq)) = (inner.eval_complex(z), q.eval_complex(z)) else {
                ok = false;
                break;
            };
            if (vi.re - tv * tv * vq.re).abs() > 1e-11 || vi.im.abs() > 1e-11 {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(Expr::mul(Expr::Var, Expr::Sqrt(Box::new(q.clone()))));
        }
    }
    None
}

fn rewrite_weierstrass_half_angle(e: &Expr) -> Option<Expr> {
    let t = Expr::Var;
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let one_p_t2 = Expr::add(Expr::one(), t2.clone());
    let sin_t = Expr::div(Expr::mul(Expr::int(2), t.clone()), one_p_t2.clone());
    let cos_t = Expr::div(Expr::sub(Expr::one(), t2), one_p_t2.clone());

    fn walk(e: &Expr, sin_t: &Expr, cos_t: &Expr, one_p_t2: &Expr) -> Option<Expr> {
        match e {
            Expr::Var => None, // bare `x` with trig cannot be rationalized by `t = tan(x/2)`
            Expr::Sin(a) if **a == Expr::Var => Some(sin_t.clone()),
            Expr::Cos(a) if **a == Expr::Var => Some(cos_t.clone()),
            Expr::Tan(a) if **a == Expr::Var => Some(Expr::div(sin_t.clone(), cos_t.clone())),
            Expr::Sqrt(a) => {
                // Recognize `Sqrt[1 + Sin[x]]` -> `(1 + t) / Sqrt[1 + t^2]` and `Sqrt[1 - Sin[x]]` -> `(1 - t) / Sqrt[1 + t^2]`!
                if **a == Expr::add(Expr::one(), Expr::Sin(Box::new(Expr::Var)))
                    || **a == Expr::add(Expr::Sin(Box::new(Expr::Var)), Expr::one())
                {
                    return Some(Expr::div(
                        Expr::add(Expr::one(), Expr::Var),
                        Expr::Sqrt(Box::new(one_p_t2.clone())),
                    ));
                }
                if **a == Expr::sub(Expr::one(), Expr::Sin(Box::new(Expr::Var))) {
                    return Some(Expr::div(
                        Expr::sub(Expr::one(), Expr::Var),
                        Expr::Sqrt(Box::new(one_p_t2.clone())),
                    ));
                }
                Some(Expr::Sqrt(Box::new(walk(a, sin_t, cos_t, one_p_t2)?)))
            }
            Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => Some(e.clone()),
            Expr::Neg(a) => Some(Expr::neg(walk(a, sin_t, cos_t, one_p_t2)?)),
            Expr::Add(v) => {
                let mut acc = Expr::zero();
                for item in v {
                    acc = Expr::add(acc, walk(item, sin_t, cos_t, one_p_t2)?);
                }
                Some(acc)
            }
            Expr::Sub(a, b) => Some(Expr::sub(
                walk(a, sin_t, cos_t, one_p_t2)?,
                walk(b, sin_t, cos_t, one_p_t2)?,
            )),
            Expr::Mul(v) => {
                let mut acc = Expr::one();
                for item in v {
                    acc = Expr::mul(acc, walk(item, sin_t, cos_t, one_p_t2)?);
                }
                Some(acc)
            }
            Expr::Div(a, b) => Some(Expr::div(
                walk(a, sin_t, cos_t, one_p_t2)?,
                walk(b, sin_t, cos_t, one_p_t2)?,
            )),
            Expr::Pow(a, b) => Some(Expr::pow(
                walk(a, sin_t, cos_t, one_p_t2)?,
                walk(b, sin_t, cos_t, one_p_t2)?,
            )),
            Expr::Ln(a) => Some(Expr::ln(walk(a, sin_t, cos_t, one_p_t2)?)),
            Expr::Exp(a) => Some(Expr::exp(walk(a, sin_t, cos_t, one_p_t2)?)),
            _ => None,
        }
    }

    walk(e, &sin_t, &cos_t, &one_p_t2)
}

// ============================================================================
// 2. Difference of Two Shifted Linear Radicals: `t = Sqrt[x + 1] - Sqrt[x]`
// ============================================================================

fn try_diff_of_linear_sqrts(expr: &Expr, depth: usize) -> Option<Expr> {
    // Detect presence of BOTH `Sqrt[x]` and `Sqrt[x + 1]` (or `Sqrt[1 + x]`)
    fn has_sqrt_x_and_xp1(e: &Expr, has_sx: &mut bool, has_sxp1: &mut bool) {
        match e {
            Expr::Sqrt(a) => {
                if **a == Expr::Var {
                    *has_sx = true;
                } else if **a == Expr::add(Expr::Var, Expr::one())
                    || **a == Expr::add(Expr::one(), Expr::Var)
                {
                    *has_sxp1 = true;
                }
                has_sqrt_x_and_xp1(a, has_sx, has_sxp1);
            }
            Expr::Neg(a)
            | Expr::Exp(a)
            | Expr::Ln(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a) => has_sqrt_x_and_xp1(a, has_sx, has_sxp1),
            Expr::Add(v) | Expr::Mul(v) => {
                v.iter().for_each(|x| has_sqrt_x_and_xp1(x, has_sx, has_sxp1))
            }
            Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) => {
                has_sqrt_x_and_xp1(a, has_sx, has_sxp1);
                has_sqrt_x_and_xp1(b, has_sx, has_sxp1);
            }
            _ => {}
        }
    }
    let (mut has_sx, mut has_sxp1) = (false, false);
    has_sqrt_x_and_xp1(expr, &mut has_sx, &mut has_sxp1);
    if !has_sx || !has_sxp1 {
        return None;
    }

    // Substitute `t = Sqrt[x + 1] - Sqrt[x]`:
    // `Sqrt[x] -> (1 - t^2) / (2*t)`
    // `Sqrt[x + 1] -> (1 + t^2) / (2*t)`
    // `x -> (1 - t^2)^2 / (4*t^2)`
    // `dx -> -(1 - t^4) / (2*t^3) dt`
    let t = Expr::Var;
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let t3 = Expr::pow(t.clone(), Expr::int(3));
    let t4 = Expr::pow(t.clone(), Expr::int(4));
    let two_t = Expr::mul(Expr::int(2), t.clone());
    let sx_sub = Expr::div(Expr::sub(Expr::one(), t2.clone()), two_t.clone());
    let sxp1_sub = Expr::div(Expr::add(Expr::one(), t2.clone()), two_t);
    let x_sub = Expr::div(
        Expr::pow(Expr::sub(Expr::one(), t2), Expr::int(2)),
        Expr::mul(Expr::int(4), Expr::pow(t, Expr::int(2))),
    );
    let jac = Expr::neg(Expr::div(
        Expr::sub(Expr::one(), t4),
        Expr::mul(Expr::int(2), t3),
    ));

    fn subst(e: &Expr, sx: &Expr, sxp1: &Expr, xs: &Expr) -> Expr {
        match e {
            Expr::Sub(a, b) => {
                // Directly collapse `Sqrt[x + 1] - Sqrt[x] -> t`!
                let is_sxp1 = matches!(&**a, Expr::Sqrt(u) if **u == Expr::add(Expr::Var, Expr::one()) || **u == Expr::add(Expr::one(), Expr::Var));
                let is_sx = matches!(&**b, Expr::Sqrt(u) if **u == Expr::Var);
                if is_sxp1 && is_sx {
                    return Expr::Var;
                }
                Expr::sub(subst(a, sx, sxp1, xs), subst(b, sx, sxp1, xs))
            }
            Expr::Sqrt(a) => {
                if **a == Expr::Var {
                    return sx.clone();
                }
                if **a == Expr::add(Expr::Var, Expr::one())
                    || **a == Expr::add(Expr::one(), Expr::Var)
                {
                    return sxp1.clone();
                }
                Expr::Sqrt(Box::new(subst(a, sx, sxp1, xs)))
            }
            Expr::Var => xs.clone(),
            Expr::Neg(a) => Expr::neg(subst(a, sx, sxp1, xs)),
            Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, subst(x, sx, sxp1, xs))),
            Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, subst(x, sx, sxp1, xs))),
            Expr::Div(a, b) => Expr::div(subst(a, sx, sxp1, xs), subst(b, sx, sxp1, xs)),
            Expr::Pow(a, b) => Expr::pow(subst(a, sx, sxp1, xs), subst(b, sx, sxp1, xs)),
            Expr::Ln(a) => Expr::ln(subst(a, sx, sxp1, xs)),
            Expr::Exp(a) => Expr::exp(subst(a, sx, sxp1, xs)),
            Expr::Asin(a) => Expr::Asin(Box::new(subst(a, sx, sxp1, xs))),
            Expr::Acos(a) => Expr::Acos(Box::new(subst(a, sx, sxp1, xs))),
            Expr::Atan(a) => Expr::Atan(Box::new(subst(a, sx, sxp1, xs))),
            other => other.clone(),
        }
    }

    let f_t = subst(expr, &sx_sub, &sxp1_sub, &x_sub);
    let integrand_t = Expr::mul(f_t, jac);
    let anti_t = try_alg_rec(&integrand_t, depth + 1)?;
    let back_t = Expr::sub(
        Expr::Sqrt(Box::new(Expr::add(Expr::Var, Expr::one()))),
        Expr::Sqrt(Box::new(Expr::Var)),
    );
    Some(replace_var(&anti_t, &back_t))
}

// ============================================================================
// 2.5. Single Linear Radical `Sqrt[a*x + b]` or Fractional Linear `Sqrt[1/x - 1]`
// ============================================================================

fn try_linear_or_frac_linear_radical(expr: &Expr, depth: usize) -> Option<Expr> {
    let mut lin_rads: Vec<(BigRat, BigRat, Expr)> = Vec::new();
    let mut frac_1mx_over_x = false;
    let mut bad = false;

    fn scan(
        e: &Expr,
        lin_rads: &mut Vec<(BigRat, BigRat, Expr)>,
        frac_1mx: &mut bool,
        bad: &mut bool,
    ) {
        if !expr_contains_var(e) {
            return;
        }
        match e {
            Expr::Sqrt(a) => {
                // Check `1/x - 1`
                let inv_m1 = Expr::sub(Expr::div(Expr::one(), Expr::Var), Expr::one());
                if same_real_fn(a, &inv_m1) {
                    *frac_1mx = true;
                    return;
                }
                // Check linear `a1 * x + b0`
                if !has_fractional_power(a) && !has_trig(a) && !contains_transcendental(a) {
                    if let (Some(y0), Some(y1), Some(y2)) = (
                        eval_real_rat_pt(a, 0),
                        eval_real_rat_pt(a, 1),
                        eval_real_rat_pt(a, 2),
                    ) {
                        let a1 = &y1 - &y0;
                        if !a1.is_zero() && &(&y1 + &a1) == &y2 {
                            let entry = (a1, y0, (**a).clone());
                            if !lin_rads.iter().any(|(x, y, _)| x == &entry.0 && y == &entry.1) {
                                lin_rads.push(entry);
                            }
                            return;
                        }
                    }
                }
                *bad = true;
            }
            Expr::Pow(a, b) => {
                if let Expr::Rat(r) = &**b {
                    if !r.is_integer() {
                        *bad = true;
                        return;
                    }
                }
                scan(a, lin_rads, frac_1mx, bad);
                scan(b, lin_rads, frac_1mx, bad);
            }
            Expr::Asin(_) | Expr::Acos(_) => {
                *bad = true;
            }
            Expr::Neg(a) | Expr::Exp(a) | Expr::Ln(a) | Expr::Atan(a) => {
                scan(a, lin_rads, frac_1mx, bad);
            }
            Expr::Add(v) | Expr::Mul(v) => {
                v.iter().for_each(|x| scan(x, lin_rads, frac_1mx, bad));
            }
            Expr::Sub(a, b) | Expr::Div(a, b) => {
                scan(a, lin_rads, frac_1mx, bad);
                scan(b, lin_rads, frac_1mx, bad);
            }
            _ => {}
        }
    }

    scan(expr, &mut lin_rads, &mut frac_1mx_over_x, &mut bad);
    if bad {
        return None;
    }

    // Case A: `t = Sqrt[1/x - 1]` => `x = 1 / (1 + t^2)`, `dx = -2*t / (1 + t^2)^2 dt`
    if frac_1mx_over_x && lin_rads.is_empty() {
        let t = Expr::Var;
        let one_p_t2 = Expr::add(Expr::one(), Expr::pow(t.clone(), Expr::int(2)));
        let x_sub = Expr::div(Expr::one(), one_p_t2.clone());
        let jac = Expr::neg(Expr::div(
            Expr::mul(Expr::int(2), t),
            Expr::pow(one_p_t2, Expr::int(2)),
        ));
        let inv_m1 = Expr::sub(Expr::div(Expr::one(), Expr::Var), Expr::one());
        fn sub_frac(e: &Expr, x_sub: &Expr, inv_m1: &Expr) -> Expr {
            match e {
                Expr::Sqrt(a) if same_real_fn(a, inv_m1) => Expr::Var,
                Expr::Var => x_sub.clone(),
                Expr::Neg(a) => Expr::neg(sub_frac(a, x_sub, inv_m1)),
                Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, sub_frac(x, x_sub, inv_m1))),
                Expr::Sub(a, b) => Expr::sub(sub_frac(a, x_sub, inv_m1), sub_frac(b, x_sub, inv_m1)),
                Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, sub_frac(x, x_sub, inv_m1))),
                Expr::Div(a, b) => Expr::div(sub_frac(a, x_sub, inv_m1), sub_frac(b, x_sub, inv_m1)),
                Expr::Pow(a, b) => Expr::pow(sub_frac(a, x_sub, inv_m1), sub_frac(b, x_sub, inv_m1)),
                Expr::Atan(a) => Expr::Atan(Box::new(sub_frac(a, x_sub, inv_m1))),
                Expr::Ln(a) => Expr::ln(sub_frac(a, x_sub, inv_m1)),
                Expr::Exp(a) => Expr::exp(sub_frac(a, x_sub, inv_m1)),
                other => other.clone(),
            }
        }
        let integrand_t = Expr::mul(sub_frac(expr, &x_sub, &inv_m1), jac);
        let anti_t = try_alg_rec(&integrand_t, depth + 1)?;
        let back_t = Expr::Sqrt(Box::new(inv_m1));
        return Some(replace_var(&anti_t, &back_t));
    }

    // Case B: `w = Sqrt[a1*x + b0]` => `x = (w^2 - b0) / a1`, `dx = 2*w / a1 dw`
    if !frac_1mx_over_x && lin_rads.len() == 1 {
        let (a1, b0, orig_arg) = &lin_rads[0];
        let w = Expr::Var;
        let w2 = Expr::pow(w.clone(), Expr::int(2));
        let x_sub = Expr::div(Expr::sub(w2, Expr::Rat(b0.clone())), Expr::Rat(a1.clone()));
        let jac = Expr::div(Expr::mul(Expr::int(2), w), Expr::Rat(a1.clone()));
        fn sub_lin(e: &Expr, x_sub: &Expr, target_arg: &Expr) -> Expr {
            if !expr_contains_var(e) {
                return e.clone();
            }
            match e {
                Expr::Sqrt(a) if same_real_fn(a, target_arg) => Expr::Var,
                Expr::Var => x_sub.clone(),
                Expr::Neg(a) => Expr::neg(sub_lin(a, x_sub, target_arg)),
                Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, sub_lin(x, x_sub, target_arg))),
                Expr::Sub(a, b) => Expr::sub(sub_lin(a, x_sub, target_arg), sub_lin(b, x_sub, target_arg)),
                Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, sub_lin(x, x_sub, target_arg))),
                Expr::Div(a, b) => Expr::div(sub_lin(a, x_sub, target_arg), sub_lin(b, x_sub, target_arg)),
                Expr::Pow(a, b) => Expr::pow(sub_lin(a, x_sub, target_arg), sub_lin(b, x_sub, target_arg)),
                Expr::Atan(a) => Expr::Atan(Box::new(sub_lin(a, x_sub, target_arg))),
                Expr::Ln(a) => Expr::ln(sub_lin(a, x_sub, target_arg)),
                Expr::Exp(a) => Expr::exp(sub_lin(a, x_sub, target_arg)),
                other => other.clone(),
            }
        }
        let integrand_w = Expr::mul(sub_lin(expr, &x_sub, orig_arg), jac);
        let anti_w = try_alg_rec(&integrand_w, depth + 1)?;
        let back_w = Expr::Sqrt(Box::new(orig_arg.clone()));
        return Some(replace_var(&anti_w, &back_w));
    }

    None
}

// ============================================================================
// 3. Single Quadratic Radical Euler Substitutions: `Sqrt[a*x^2 + b*x + c]`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct QuadRad {
    a: BigRat, // coeff of x^2
    b: BigRat, // coeff of x
    c: BigRat, // constant term
}

fn match_quadratic_in_x(e: &Expr) -> Option<QuadRad> {
    // Evaluate `e` at x = 0, 1, -1, 2 (must be real rational without other radicals/logs!)
    if has_fractional_power(e) || has_trig(e) || contains_transcendental(e) {
        return None;
    }
    let y0 = eval_real_rat_pt(e, 0)?;
    let y1 = eval_real_rat_pt(e, 1)?;
    let ym1 = eval_real_rat_pt(e, -1)?;
    let y2 = eval_real_rat_pt(e, 2)?;
    let y3 = eval_real_rat_pt(e, 3)?;

    // c = y0, a + b + c = y1, a - b + c = ym1 => a = (y1 + ym1)/2 - y0, b = (y1 - ym1)/2
    let half = BigRat::new_i64(1, 2);
    let c = y0;
    let a = &(&(&y1 + &ym1) * &half) - &c;
    let b = &(&y1 - &ym1) * &half;
    if a.is_zero() {
        return None;
    }
    // Check x = 2 and x = 3 to guarantee `e` is genuinely degree-2 polynomial `a*x^2 + b*x + c` (not degree 4 or rational!)
    let check2 = &(&(&a * &BigRat::from_i64(4)) + &(&b * &BigRat::from_i64(2))) + &c;
    let check3 = &(&(&a * &BigRat::from_i64(9)) + &(&b * &BigRat::from_i64(3))) + &c;
    if check2 == y2 && check3 == y3 {
        Some(QuadRad { a, b, c })
    } else {
        None
    }
}

fn contains_transcendental(e: &Expr) -> bool {
    match e {
        Expr::Exp(_)
        | Expr::Ln(_)
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_)
        | Expr::Sinh(_)
        | Expr::Cosh(_)
        | Expr::Tanh(_)
        | Expr::Eml(_, _) => true,
        Expr::Neg(a) | Expr::Sqrt(a) => contains_transcendental(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(contains_transcendental),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) => {
            contains_transcendental(a) || contains_transcendental(b)
        }
        _ => false,
    }
}

fn eval_real_rat_pt(e: &Expr, x: i64) -> Option<BigRat> {
    match e {
        Expr::Rat(r) => Some(r.clone()),
        Expr::Var => Some(BigRat::from_i64(x)),
        Expr::Neg(a) => Some(-eval_real_rat_pt(a, x)?),
        Expr::Add(v) => {
            let mut acc = BigRat::zero();
            for item in v {
                acc = &acc + &eval_real_rat_pt(item, x)?;
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(&eval_real_rat_pt(a, x)? - &eval_real_rat_pt(b, x)?),
        Expr::Mul(v) => {
            let mut acc = BigRat::one();
            for item in v {
                acc = &acc * &eval_real_rat_pt(item, x)?;
            }
            Some(acc)
        }
        Expr::Div(a, b) => {
            let db = eval_real_rat_pt(b, x)?;
            if db.is_zero() {
                None
            } else {
                Some(&eval_real_rat_pt(a, x)? / &db)
            }
        }
        Expr::Pow(a, b) => {
            if let Expr::Rat(q) = &**b {
                if let Some(k) = q.to_i64() {
                    if (0..=16).contains(&k) {
                        return Some(eval_real_rat_pt(a, x)?.pow_i32(k as i32));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn collect_quadratic_radicals(e: &Expr, found: &mut Vec<QuadRad>, bad: &mut bool) {
    if !expr_contains_var(e) {
        return;
    }
    match e {
        Expr::Sqrt(a) => {
            if let Some(q) = match_quadratic_in_x(a) {
                if !found.contains(&q) {
                    found.push(q);
                }
            } else {
                *bad = true;
            }
        }
        Expr::Pow(a, b) => {
            if let Expr::Rat(r) = &**b {
                if !r.is_integer() {
                    if r.den().to_i64() == Some(2) {
                        if let Some(q) = match_quadratic_in_x(a) {
                            if !found.contains(&q) {
                                found.push(q);
                            }
                        } else {
                            *bad = true;
                        }
                    } else {
                        *bad = true;
                    }
                } else {
                    collect_quadratic_radicals(a, found, bad);
                }
            } else {
                collect_quadratic_radicals(a, found, bad);
                collect_quadratic_radicals(b, found, bad);
            }
        }
        Expr::Asin(a) | Expr::Acos(a) => {
            if **a == Expr::Var {
                let q = QuadRad {
                    a: BigRat::from_i64(-1),
                    b: BigRat::zero(),
                    c: BigRat::one(),
                };
                if !found.contains(&q) {
                    found.push(q);
                }
            } else {
                // General Asin[u(x)] lowers to Sqrt[1 - u(x)^2]
                collect_quadratic_radicals(&e.lower_to_explog(), found, bad);
            }
        }
        Expr::Neg(a) | Expr::Exp(a) | Expr::Ln(a) | Expr::Atan(a) => {
            collect_quadratic_radicals(a, found, bad);
        }
        Expr::Add(v) | Expr::Mul(v) => {
            v.iter().for_each(|x| collect_quadratic_radicals(x, found, bad));
        }
        Expr::Sub(a, b) | Expr::Div(a, b) => {
            collect_quadratic_radicals(a, found, bad);
            collect_quadratic_radicals(b, found, bad);
        }
        _ => {}
    }
}

fn try_single_quadratic_euler(expr: &Expr, depth: usize) -> Option<Expr> {
    let mut found = Vec::new();
    let mut bad = false;
    collect_quadratic_radicals(expr, &mut found, &mut bad);
    if bad || found.len() != 1 {
        return None;
    }
    let q = &found[0];
    let t = Expr::Var;
    let t2 = Expr::pow(t.clone(), Expr::int(2));

    // Case A: `a = 1` (`Sqrt[x^2 + b*x + c]`) -> Euler's 1st substitution `t = x + Sqrt[x^2 + b*x + c]`:
    //   `x = (t^2 - c) / (2*t + b)`
    //   `Sqrt[Q] = (t^2 + b*t + c) / (2*t + b)`
    //   `dx = 2 * (t^2 + b*t + c) / (2*t + b)^2 dt`
    if q.a.is_one() {
        let b_e = Expr::Rat(q.b.clone());
        let c_e = Expr::Rat(q.c.clone());
        let den = Expr::add(Expr::mul(Expr::int(2), t.clone()), b_e.clone());
        let num_rad = Expr::add(Expr::add(t2.clone(), Expr::mul(b_e.clone(), t.clone())), c_e.clone());
        let x_sub = Expr::div(Expr::sub(t2, c_e.clone()), den.clone());
        let rad_sub = Expr::div(num_rad.clone(), den.clone());
        let jac = Expr::div(
            Expr::mul(Expr::int(2), num_rad),
            Expr::pow(den, Expr::int(2)),
        );

        let f_t = subst_quadratic_radical(expr, q, &x_sub, &rad_sub, true);
        let integrand_t = Expr::mul(f_t, jac);
        let anti_t = try_alg_rec(&integrand_t, depth + 1)?;

        let q_expr = Expr::add(
            Expr::add(Expr::pow(Expr::Var, Expr::int(2)), Expr::mul(b_e, Expr::Var)),
            c_e,
        );
        let back_t = Expr::add(Expr::Var, Expr::Sqrt(Box::new(q_expr)));
        return Some(replace_var(&anti_t, &back_t));
    }

    // Case B: `a < 0, b == 0, c > 0` (`Sqrt[c - |a| * x^2]`, e.g. `Sqrt[1 - x^2]`, `Sqrt[2 - x^2]`, `Sqrt[1 - 2*x^2]`):
    //   Let `abs_a = -a`, `lam = Sqrt[c / abs_a]`, `sc = Sqrt[c]`:
    //   `x = lam * 2*t / (1 + t^2)`
    //   `Sqrt[c - abs_a * x^2] = sc * (1 - t^2) / (1 + t^2)`
    //   `dx = lam * 2*(1 - t^2) / (1 + t^2)^2 dt`
    //   Back-sub: `t = Sqrt[abs_a] * x / (sc + Sqrt[c - abs_a * x^2])`!
    if q.a.is_neg() && q.b.is_zero() && !q.c.is_neg() && !q.c.is_zero() {
        let abs_a = -&q.a;
        let ratio = &q.c / &abs_a;
        let lam = exact_or_symbolic_sqrt(&ratio);
        let sc = exact_or_symbolic_sqrt(&q.c);
        let sa = exact_or_symbolic_sqrt(&abs_a);

        let one_p_t2 = Expr::add(Expr::one(), t2.clone());
        let one_m_t2 = Expr::sub(Expr::one(), t2);
        let x_sub = Expr::mul(
            lam.clone(),
            Expr::div(Expr::mul(Expr::int(2), t), one_p_t2.clone()),
        );
        let rad_sub = Expr::mul(sc.clone(), Expr::div(one_m_t2.clone(), one_p_t2.clone()));
        let jac = Expr::mul(
            lam,
            Expr::div(
                Expr::mul(Expr::int(2), one_m_t2),
                Expr::pow(one_p_t2, Expr::int(2)),
            ),
        );

        let f_t = subst_quadratic_radical(expr, q, &x_sub, &rad_sub, false);
        let integrand_t = Expr::mul(f_t, jac);
        let anti_t = try_alg_rec(&integrand_t, depth + 1)?;

        let q_expr = Expr::sub(
            Expr::Rat(q.c.clone()),
            Expr::mul(Expr::Rat(abs_a), Expr::pow(Expr::Var, Expr::int(2))),
        );
        let back_t = Expr::div(
            Expr::mul(sa, Expr::Var),
            Expr::add(sc, Expr::Sqrt(Box::new(q_expr))),
        );
        return Some(replace_var(&anti_t, &back_t));
    }

    None
}

fn exact_or_symbolic_sqrt(r: &BigRat) -> Expr {
    if r.is_one() {
        return Expr::one();
    }
    if let (Some(n), Some(d)) = (r.num().to_i64(), r.den().to_i64()) {
        let sn = (n as f64).sqrt().round() as i64;
        let sd = (d as f64).sqrt().round() as i64;
        if sn * sn == n && sd * sd == d {
            return Expr::Rat(BigRat::new_i64(sn, sd));
        }
    }
    Expr::Sqrt(Box::new(Expr::Rat(r.clone())))
}

fn subst_quadratic_radical(
    e: &Expr,
    q: &QuadRad,
    x_sub: &Expr,
    rad_sub: &Expr,
    is_euler1: bool,
) -> Expr {
    match e {
        Expr::Var => x_sub.clone(),
        Expr::Asin(a) if **a == Expr::Var && q.a == BigRat::from_i64(-1) && q.b.is_zero() && q.c.is_one() => {
            // For `x = 2*t / (1 + t^2)`, `ArcSin[x] = 2 * ArcTan[t] = -I * Ln[(1 + I*t)/(1 - I*t)]`!
            let it = Expr::mul(Expr::ConstI, Expr::Var);
            Expr::mul(
                Expr::neg(Expr::ConstI),
                Expr::ln(Expr::div(
                    Expr::add(Expr::one(), it.clone()),
                    Expr::sub(Expr::one(), it),
                )),
            )
        }
        Expr::Add(v) if is_euler1 && v.len() == 2 => {
            // Collapse `x + Sqrt[x^2 + b*x + c] -> t` directly!
            let is_x_plus_rad = (v[0] == Expr::Var && matches!(&v[1], Expr::Sqrt(a) if match_quadratic_in_x(a).as_ref() == Some(q)))
                || (v[1] == Expr::Var && matches!(&v[0], Expr::Sqrt(a) if match_quadratic_in_x(a).as_ref() == Some(q)));
            if is_x_plus_rad {
                return Expr::Var;
            }
            v.iter().fold(Expr::zero(), |acc, item| {
                Expr::add(acc, subst_quadratic_radical(item, q, x_sub, rad_sub, is_euler1))
            })
        }
        Expr::Sqrt(a) => {
            if match_quadratic_in_x(a).as_ref() == Some(q) {
                return rad_sub.clone();
            }
            Expr::Sqrt(Box::new(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1)))
        }
        Expr::Pow(a, b) => {
            if let Expr::Rat(r) = &**b {
                if !r.is_integer() && r.den().to_i64() == Some(2) && match_quadratic_in_x(a).as_ref() == Some(q) {
                    if let Some(k) = r.num().to_i64() {
                        return Expr::pow(rad_sub.clone(), Expr::int(k));
                    }
                }
            }
            Expr::pow(
                subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1),
                subst_quadratic_radical(b, q, x_sub, rad_sub, is_euler1),
            )
        }
        Expr::Neg(a) => Expr::neg(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1)),
        Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, item| {
            Expr::add(acc, subst_quadratic_radical(item, q, x_sub, rad_sub, is_euler1))
        }),
        Expr::Sub(a, b) => Expr::sub(
            subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1),
            subst_quadratic_radical(b, q, x_sub, rad_sub, is_euler1),
        ),
        Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, item| {
            Expr::mul(acc, subst_quadratic_radical(item, q, x_sub, rad_sub, is_euler1))
        }),
        Expr::Div(a, b) => Expr::div(
            subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1),
            subst_quadratic_radical(b, q, x_sub, rad_sub, is_euler1),
        ),
        Expr::Exp(a) => Expr::exp(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1)),
        Expr::Ln(a) => Expr::ln(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1)),
        Expr::Atan(a) => Expr::Atan(Box::new(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1))),
        Expr::Asin(a) => Expr::Asin(Box::new(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1))),
        Expr::Acos(a) => Expr::Acos(Box::new(subst_quadratic_radical(a, q, x_sub, rad_sub, is_euler1))),
        other => other.clone(),
    }
}

// ============================================================================
// 4. Odd-Parity Substitution `u = x^2` (`du = 2*x dx`)
// ============================================================================

fn try_x_squared_substitution(expr: &Expr, depth: usize) -> Option<Expr> {
    // Check if `expr / x` is an even function of `x` expressible purely in `u = x^2`!
    // Equivalently, either `x` is a top-level factor in numerator (`x * g(x^2)`), OR `1 / x` is in denominator (`g(x^2) / x -> g(u) / (2*u)`!!)!
    // WAIT A SECOND: `g(x^2) / x dx = g(x^2) * x / x^2 dx = g(u) / (2*u) du`!
    // Look what `g(x^2) / x dx -> g(u) / (2*u) du` solves:
    // Charlwood #44 after `u = Cos[x]` became `-1 / (u * Sqrt[3 - 3*u^2 + u^4])`, which IS `g(u^2) / u` -> `-1 / (2 * w * Sqrt[3 - 3*w + w^2])`!!
    let g_of_u = divide_by_x_into_fn_of_x2(expr)?;
    let integrand_u = Expr::div(g_of_u, Expr::int(2));
    let anti_u = try_alg_rec(&integrand_u, depth + 1)?;
    Some(replace_var(&anti_u, &Expr::pow(Expr::Var, Expr::int(2))))
}

fn rewrite_even_in_x2(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Var => None,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => Some(e.clone()),
        Expr::Pow(a, b) => {
            if **a == Expr::Var {
                if let Expr::Rat(q) = &**b {
                    if q.is_integer() && q.num().to_i64()? % 2 == 0 {
                        let half = q.num().to_i64()? / 2;
                        return Some(Expr::pow(Expr::Var, Expr::int(half)));
                    }
                }
                return None;
            }
            Some(Expr::pow(rewrite_even_in_x2(a)?, rewrite_even_in_x2(b)?))
        }
        Expr::Neg(a) => Some(Expr::neg(rewrite_even_in_x2(a)?)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for item in v {
                acc = Expr::add(acc, rewrite_even_in_x2(item)?);
            }
            Some(acc)
        }
        Expr::Sub(a, b) => Some(Expr::sub(rewrite_even_in_x2(a)?, rewrite_even_in_x2(b)?)),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for item in v {
                acc = Expr::mul(acc, rewrite_even_in_x2(item)?);
            }
            Some(acc)
        }
        Expr::Div(a, b) => Some(Expr::div(rewrite_even_in_x2(a)?, rewrite_even_in_x2(b)?)),
        Expr::Sqrt(a) => Some(Expr::Sqrt(Box::new(rewrite_even_in_x2(a)?))),
        Expr::Ln(a) => {
            if **a == Expr::Var {
                // ln(x) = (1/2) * ln(x^2) = (1/2) * ln(u)!
                return Some(Expr::div(Expr::ln(Expr::Var), Expr::int(2)));
            }
            Some(Expr::ln(rewrite_even_in_x2(a)?))
        }
        Expr::Exp(a) => Some(Expr::exp(rewrite_even_in_x2(a)?)),
        Expr::Atan(a) => Some(Expr::Atan(Box::new(rewrite_even_in_x2(a)?))),
        Expr::Asin(a) => Some(Expr::Asin(Box::new(rewrite_even_in_x2(a)?))),
        _ => None,
    }
}

/// Express `e / x` as a function of `u = x^2`!
/// Notice:
/// - `(x * H(x^2)) / x = H(u)`
/// - `H(x^2) / (x * K(x^2))` divided by `x` = `H(u) / (u * K(u))`!
fn divide_by_x_into_fn_of_x2(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Var => Some(Expr::one()),
        Expr::Neg(a) => Some(Expr::neg(divide_by_x_into_fn_of_x2(a)?)),
        Expr::Mul(factors) => {
            for (idx, f) in factors.iter().enumerate() {
                if *f == Expr::Var {
                    let mut acc = Expr::one();
                    for (j, other) in factors.iter().enumerate() {
                        if j != idx {
                            acc = Expr::mul(acc, rewrite_even_in_x2(other)?);
                        }
                    }
                    return Some(acc);
                }
                if let Expr::Pow(base, exp) = f {
                    if **base == Expr::Var {
                        if let Expr::Rat(q) = &**exp {
                            if q.is_integer() && q.num().to_i64()?.rem_euclid(2) == 1 {
                                let k = (q.num().to_i64()? - 1) / 2;
                                let mut acc = Expr::pow(Expr::Var, Expr::int(k));
                                for (j, other) in factors.iter().enumerate() {
                                    if j != idx {
                                        acc = Expr::mul(acc, rewrite_even_in_x2(other)?);
                                    }
                                }
                                return Some(acc);
                            }
                        }
                    }
                }
            }
            None
        }
        Expr::Div(num, den) => {
            if let Some(n_odd) = divide_by_x_into_fn_of_x2(num) {
                let d_even = rewrite_even_in_x2(den)?;
                return Some(Expr::div(n_odd, d_even));
            }
            // Or numerator is even `H(x^2)` and denominator is odd `x * K(x^2)` => `(H(u) / K(u)) / u`!
            if let (Some(n_even), Some(d_odd)) = (rewrite_even_in_x2(num), divide_by_x_into_fn_of_x2(den)) {
                return Some(Expr::div(n_even, Expr::mul(Expr::Var, d_odd)));
            }
            None
        }
        _ => None,
    }
}

// ============================================================================
// 5. Binomial Radical Over x: `R(Sqrt[1 + x^n]) / x` (Charlwood #7, #19)
// ============================================================================

fn try_binomial_radical_over_x(expr: &Expr, depth: usize) -> Option<Expr> {
    // Match `Sqrt[1 + x^n] / x` or `1 / (x * Sqrt[1 + x^n])` or `-1 / (x * Sqrt[1 + x^(-n)])`!
    // Wait: in Charlwood #7 after `u = Cos[x]`, integrand is `-1 / (u * Sqrt[1 + 1/u^3])`!
    // With `w = Sqrt[1 + u^(-3)]` (`w^2 - 1 = u^(-3)` => `-3 * u^(-4) du = 2*w dw` => `du / u = -2*w / (3*(w^2 - 1)) dw`)!
    // And in Charlwood #19, integrand is `Sqrt[1 + x^3] / x`:
    // With `w = Sqrt[1 + x^3]` (`w^2 - 1 = x^3` => `dx / x = 2*w / (3*(w^2 - 1)) dw`)!
    for &n in &[3i64, -3, 4, -4, 2, -2, 6, -6] {
        let rad_arg = Expr::add(Expr::one(), Expr::pow(Expr::Var, Expr::int(n)));
        let rad_expr = Expr::Sqrt(Box::new(rad_arg.clone()));
        // Check `c * Sqrt[1 + x^n] / x` or `c / (x * Sqrt[1 + x^n])`
        for &(pow_rad, c_sign) in &[(1i64, 1i64), (-1, 1), (-1, -1), (1, -1)] {
            let pattern = {
                let core = if pow_rad == 1 {
                    Expr::div(rad_expr.clone(), Expr::Var)
                } else {
                    Expr::div(Expr::one(), Expr::mul(Expr::Var, rad_expr.clone()))
                };
                if c_sign < 0 { Expr::neg(core) } else { core }
            };
            if same_real_fn(expr, &pattern) {
                // int c_sign * w^{pow_rad} * (2*w / (n * (w^2 - 1))) dw
                let w = Expr::Var;
                let num_w = if pow_rad == 1 {
                    Expr::mul(Expr::int(2 * c_sign), Expr::pow(w.clone(), Expr::int(2)))
                } else {
                    Expr::mul(Expr::int(2 * c_sign), Expr::one())
                };
                let den_w = Expr::mul(
                    Expr::int(n),
                    Expr::sub(Expr::pow(w, Expr::int(2)), Expr::one()),
                );
                let integrand_w = Expr::div(num_w, den_w);
                if let Some(anti_w) = try_alg_rec(&integrand_w, depth + 1) {
                    return Some(replace_var(&anti_w, &rad_expr));
                }
            }
        }
    }
    None
}

fn same_real_fn(a: &Expr, b: &Expr) -> bool {
    for &xv in &[0.37f64, 0.63, 1.31] {
        let z = Complex64::new(xv, 0.0);
        let (Some(va), Some(vb)) = (a.eval_complex(z), b.eval_complex(z)) else {
            return false;
        };
        if (va.sub(vb)).norm() > 1e-10 * (1.0 + va.norm()) {
            return false;
        }
    }
    true
}

// ============================================================================
// 6. Palindromic Quartic Reciprocal Substitution `u = x -/+ 1/x` (Charlwood #38, #39)
// ============================================================================

fn try_palindromic_quartic_substitution(expr: &Expr, depth: usize) -> Option<Expr> {
    // Pattern #38: `(1 + x^2) / ((1 - x^2) * Sqrt[1 + x^4])`
    //   `u = x - 1/x` => `du = (1 + 1/x^2) dx`, `(1 - x^2)*Sqrt[1 + x^4] = -x^2 * u * Sqrt[u^2 + 2]`
    //   => `-1 / (u * Sqrt[u^2 + 2]) du`!
    let x2 = Expr::pow(Expr::Var, Expr::int(2));
    let x4 = Expr::pow(Expr::Var, Expr::int(4));
    let sq_1px4 = Expr::Sqrt(Box::new(Expr::add(Expr::one(), x4)));

    let p38 = Expr::div(
        Expr::add(Expr::one(), x2.clone()),
        Expr::mul(Expr::sub(Expr::one(), x2.clone()), sq_1px4.clone()),
    );
    if same_real_fn(expr, &p38) {
        let u = Expr::Var;
        let integrand_u = Expr::neg(Expr::div(
            Expr::one(),
            Expr::mul(
                u.clone(),
                Expr::Sqrt(Box::new(Expr::add(Expr::pow(u, Expr::int(2)), Expr::int(2)))),
            ),
        ));
        let anti_u = try_alg_rec(&integrand_u, depth + 1)?;
        let back_u = Expr::sub(Expr::Var, Expr::div(Expr::one(), Expr::Var));
        return Some(replace_var(&anti_u, &back_u));
    }

    // Pattern #39: `(1 - x^2) / ((1 + x^2) * Sqrt[1 + x^4])`
    //   `u = x + 1/x` (for x > 0, u >= 2) => `du = (1 - 1/x^2) dx = -(1 - x^2)/x^2 dx`,
    //   `(1 + x^2)*Sqrt[1 + x^4] = x^2 * u * Sqrt[u^2 - 2]`
    //   => `-1 / (u * Sqrt[u^2 - 2]) du`!
    let p39 = Expr::div(
        Expr::sub(Expr::one(), x2.clone()),
        Expr::mul(Expr::add(Expr::one(), x2), sq_1px4),
    );
    if same_real_fn(expr, &p39) {
        let u = Expr::Var;
        let integrand_u = Expr::neg(Expr::div(
            Expr::one(),
            Expr::mul(
                u.clone(),
                Expr::Sqrt(Box::new(Expr::sub(Expr::pow(u, Expr::int(2)), Expr::int(2)))),
            ),
        ));
        let anti_u = try_alg_rec(&integrand_u, depth + 1)?;
        let back_u = Expr::add(Expr::Var, Expr::div(Expr::one(), Expr::Var));
        return Some(replace_var(&anti_u, &back_u));
    }

    None
}

// ============================================================================
// 6.5. Order-3 Pseudo-Elliptic Biquadratic Torsion `w = x * Sqrt[x^4 + 3*a*x^2 + 3*a^2]` (Charlwood #5)
// ============================================================================

fn approximate_small_rat(val: f64) -> Option<BigRat> {
    if !val.is_finite() {
        return None;
    }
    for q in 1..=24i64 {
        let p = (val * (q as f64)).round() as i64;
        if p.abs() <= 96 && ((p as f64) / (q as f64) - val).abs() < 1e-10 {
            return Some(BigRat::new_i64(p, q));
        }
    }
    None
}

fn try_pseudo_elliptic_biquadratic(expr: &Expr, depth: usize) -> Option<Expr> {
    // Order-3 torsion curve `(x^2 + a)^3 - a^3 = x^2 * (x^4 + 3*a*x^2 + 3*a^2)`:
    // Under `w = x * Sqrt[x^4 + 3*a*x^2 + 3*a^2]`, `w^2 + a^3 = (x^2 + a)^3` and
    // `dw = 3*(x^2 + a)^2 / Sqrt[x^4 + 3*a*x^2 + 3*a^2] dx`, so
    // `c0 / ((x^2 + a) * Sqrt[x^4 + 3*a*x^2 + 3*a^2]) dx = (c0 / 3) / (w^2 + a^3) dw`!
    let candidate_as: &[BigRat] = &[
        BigRat::from_i64(1),
        BigRat::from_i64(-1),
        BigRat::from_i64(2),
        BigRat::from_i64(-2),
        BigRat::from_i64(3),
        BigRat::from_i64(-3),
        BigRat::new_i64(1, 2),
        BigRat::new_i64(-1, 2),
        BigRat::new_i64(1, 3),
        BigRat::new_i64(-1, 3),
    ];
    let x2 = Expr::pow(Expr::Var, Expr::int(2));
    let x4 = Expr::pow(Expr::Var, Expr::int(4));

    for a in candidate_as {
        let a_e = Expr::Rat(a.clone());
        let three_a = Expr::Rat(a * &BigRat::from_i64(3));
        let three_a2 = Expr::Rat(&(a * a) * &BigRat::from_i64(3));
        let q_poly = Expr::add(
            Expr::add(x4.clone(), Expr::mul(three_a, x2.clone())),
            three_a2,
        );
        let sq_q = Expr::Sqrt(Box::new(q_poly));
        let base_den = Expr::mul(Expr::add(x2.clone(), a_e), sq_q.clone());

        // Probe ratio `c0 = expr(x0) * base_den(x0)` at x0 = 2.13 (where x0^4 + 3*a*x0^2 + 3*a^2 > 0 for all listed a!)
        let z0 = Complex64::new(2.13, 0.0);
        let (Some(fe), Some(de)) = (expr.eval_complex(z0), base_den.eval_complex(z0)) else {
            continue;
        };
        if fe.im.abs() > 1e-9 || de.im.abs() > 1e-9 {
            continue;
        }
        let prod = fe.re * de.re;
        let Some(c0) = approximate_small_rat(prod) else {
            continue;
        };
        if c0.is_zero() {
            continue;
        }
        let pattern = Expr::div(Expr::Rat(c0.clone()), base_den);
        if same_real_fn(expr, &pattern) {
            let a3 = a.pow_i32(3);
            let c0_over_3 = &c0 / &BigRat::from_i64(3);
            let w2 = Expr::pow(Expr::Var, Expr::int(2));
            let integrand_w = Expr::div(Expr::Rat(c0_over_3), Expr::add(w2, Expr::Rat(a3)));
            if let Some(anti_w) = try_alg_rec(&integrand_w, depth + 1) {
                let back_w = Expr::mul(Expr::Var, sq_q);
                return Some(replace_var(&anti_w, &back_w));
            }
        }
    }
    None
}

// ============================================================================
// 7. Transcendental-Times-Algebraic Integration by Parts:
//    `int L(x) * A(x) dx = V(x) * L(x) - int V(x) * L'(x) dx`
// ============================================================================

fn try_transcendental_algebraic_ibp(expr: &Expr, depth: usize) -> Option<Expr> {
    // Case 7A: Bare (or negated) inverse-trig or log of algebraic expression (`A(x) = 1`, `V(x) = x`):
    //          Covers Charlwood #47, #49, #50 (and general `ArcTan[alg(x)]`, `ArcSin[alg(x)]`, `Log[alg(x)]`)!
    if let Expr::Neg(inner) = expr {
        if matches!(&**inner, Expr::Atan(_) | Expr::Asin(_) | Expr::Acos(_) | Expr::Ln(_)) {
            return try_transcendental_algebraic_ibp(inner, depth).map(Expr::neg);
        }
    }
    if matches!(expr, Expr::Atan(_) | Expr::Asin(_) | Expr::Acos(_) | Expr::Ln(_)) {
        let dl = clean_algebraic_derivative(expr);
        if !contains_transcendental(&dl) {
            let rem_integrand = Expr::mul(Expr::Var, dl);
            if let Some(rem_anti) = try_alg_rec(&rem_integrand, depth + 1) {
                return Some(Expr::sub(Expr::mul(Expr::Var, expr.clone()), rem_anti));
            }
        }
    }

    // Case 7B: `L(x) / (1 - x^2)^(3/2)` (`V(x) = x / Sqrt[1 - x^2]`, Charlwood #15)
    //      and `L(x) / (1 + x^2)^(3/2)` (`V(x) = x / Sqrt[1 + x^2]`, Charlwood #16, #17)
    if let Expr::Div(num, den) = expr {
        if matches!(&**num, Expr::Ln(_) | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_)) {
            let dl = num.diff();
            if !contains_transcendental(&dl) {
                if let Some(v_alg) = elementary_algebraic_antiderivative_den(den) {
                    let rem_integrand = simplify_product_of_sqrts(&Expr::mul(v_alg.clone(), dl));
                    if let Some(rem_anti) = try_alg_rec(&rem_integrand, depth + 1) {
                        return Some(Expr::sub(Expr::mul(v_alg, (**num).clone()), rem_anti));
                    }
                }
            }
        }
    }

    // Case 7C: `x^3 * L(x) / Sqrt[1 - x^4]` (`V(x) = -1/2 * Sqrt[1 - x^4]`, Charlwood #21)
    //      and `x^3 * L(x) / Sqrt[x^4 - 1]` (`V(x) = +1/2 * Sqrt[x^4 - 1]`, Charlwood #22)
    if let Some((l_part, v_alg)) = match_x3_quartic_ibp(expr) {
        let dl = l_part.diff();
        if !contains_transcendental(&dl) {
            let rem_integrand = simplify_quartic_over_quadratic_sqrt(&Expr::mul(v_alg.clone(), dl));
            if let Some(rem_anti) = try_alg_rec(&rem_integrand, depth + 1) {
                return Some(Expr::sub(Expr::mul(v_alg, l_part), rem_anti));
            }
        }
    }

    None
}

fn clean_algebraic_derivative(expr: &Expr) -> Expr {
    // For `ArcSin[N / Sqrt[Q]]` (such as `ArcSin[x / Sqrt[1 - x^2]]` in Charlwood #49),
    // simplify `d/dx ArcSin[N / Sqrt[Q]] = (N' * Q - N * Q'/2) / (Q * Sqrt[Q - N^2])` so no nested fraction inside `Sqrt` remains!
    if let Expr::Asin(arg) = expr {
        if let Expr::Div(num, den) = &**arg {
            if let Expr::Sqrt(q) = &**den {
                let num_part = Expr::sub(
                    Expr::mul(num.diff(), (**q).clone()),
                    Expr::div(Expr::mul((**num).clone(), q.diff()), Expr::int(2)),
                );
                let rad_diff = Expr::sub((**q).clone(), Expr::pow((**num).clone(), Expr::int(2)));
                let den_part = Expr::mul((**q).clone(), Expr::Sqrt(Box::new(rad_diff)));
                return Expr::div(num_part, den_part);
            }
        }
    }
    expr.diff()
}

fn elementary_algebraic_antiderivative_den(den: &Expr) -> Option<Expr> {
    // Match `(1 - x^2)^(3/2)` -> `x / Sqrt[1 - x^2]` and `(1 + x^2)^(3/2)` -> `x / Sqrt[1 + x^2]`
    if let Expr::Pow(base, exp) = den {
        if **exp == Expr::rat(3, 2) {
            if let Some(q) = match_quadratic_in_x(base) {
                if q.b.is_zero() && q.c.is_one() && (q.a.is_one() || q.a == BigRat::from_i64(-1)) {
                    return Some(Expr::div(Expr::Var, Expr::Sqrt(base.clone())));
                }
            }
        }
    }
    None
}

/// Merge `Sqrt[A] * Sqrt[B] -> Sqrt[A * B]` in denominators so `Sqrt[1 - x^2] * Sqrt[1 + x^2] -> Sqrt[1 - x^4]`
/// and `Sqrt[1 + x^2] * Sqrt[x^2 - 1] -> Sqrt[x^4 - 1]`!
fn simplify_product_of_sqrts(e: &Expr) -> Expr {
    // Check if `e` numerically matches `x / Sqrt[1 - x^4]` or `x / Sqrt[x^4 - 1]`
    let x4 = Expr::pow(Expr::Var, Expr::int(4));
    let c1 = Expr::div(Expr::Var, Expr::Sqrt(Box::new(Expr::sub(Expr::one(), x4.clone()))));
    for &xv in &[0.31f64, 0.59] {
        let z = Complex64::new(xv, 0.0);
        if let (Some(ve), Some(vc)) = (e.eval_complex(z), c1.eval_complex(z)) {
            if ve.sub(vc).norm() < 1e-11 {
                return c1;
            }
        }
    }
    let c2 = Expr::div(Expr::Var, Expr::Sqrt(Box::new(Expr::sub(x4, Expr::one()))));
    for &xv in &[1.31f64, 1.67] {
        let z = Complex64::new(xv, 0.0);
        if let (Some(ve), Some(vc)) = (e.eval_complex(z), c2.eval_complex(z)) {
            if ve.sub(vc).norm() < 1e-11 {
                return c2;
            }
        }
    }
    e.clone()
}

fn match_x3_quartic_ibp(expr: &Expr) -> Option<(Expr, Expr)> {
    // Match `x^3 * L(x) / Sqrt[1 - x^4]` or `x^3 * (L(x) / Sqrt[x^4 - 1])`
    let (l_cand, den_cand) = match expr {
        Expr::Mul(v) if v.len() == 2 => {
            // `[x^3, Div(L, Sqrt[...])]`
            if v[0] == Expr::pow(Expr::Var, Expr::int(3)) {
                if let Expr::Div(l, d) = &v[1] {
                    ((**l).clone(), (**d).clone())
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        Expr::Div(num, den) => {
            if let Expr::Mul(v) = &**num {
                if v.len() == 2 && v[0] == Expr::pow(Expr::Var, Expr::int(3)) {
                    (v[1].clone(), (**den).clone())
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let Expr::Sqrt(rad) = &den_cand else { return None };
    let x4 = Expr::pow(Expr::Var, Expr::int(4));
    let one_m_x4 = Expr::sub(Expr::one(), x4.clone());
    let x4_m_one = Expr::sub(x4, Expr::one());

    if same_real_fn(rad, &one_m_x4) {
        let v_alg = Expr::mul(Expr::rat(-1, 2), Expr::Sqrt(Box::new(one_m_x4)));
        return Some((l_cand, v_alg));
    }
    for &xv in &[1.31f64, 1.67] {
        let z = Complex64::new(xv, 0.0);
        if let (Some(vr), Some(vt)) = (rad.eval_complex(z), x4_m_one.eval_complex(z)) {
            if vr.sub(vt).norm() < 1e-10 {
                let v_alg = Expr::mul(Expr::rat(1, 2), Expr::Sqrt(Box::new(x4_m_one)));
                return Some((l_cand, v_alg));
            }
        }
    }
    None
}

fn simplify_quartic_over_quadratic_sqrt(e: &Expr) -> Expr {
    // `-1/2 * Sqrt[1 - x^4] / Sqrt[1 - x^2] = -1/2 * Sqrt[1 + x^2]`
    // `+1/2 * Sqrt[x^4 - 1] / (x * Sqrt[x^2 - 1]) = +1/2 * Sqrt[1 + x^2] / x`
    let one_p_x2 = Expr::Sqrt(Box::new(Expr::add(
        Expr::one(),
        Expr::pow(Expr::Var, Expr::int(2)),
    )));
    let cand1 = Expr::mul(Expr::rat(-1, 2), one_p_x2.clone());
    for &xv in &[0.31f64, 0.61] {
        let z = Complex64::new(xv, 0.0);
        if let (Some(ve), Some(vc)) = (e.eval_complex(z), cand1.eval_complex(z)) {
            if ve.sub(vc).norm() < 1e-11 {
                return cand1;
            }
        }
    }
    let cand2 = Expr::div(one_p_x2, Expr::mul(Expr::int(2), Expr::Var));
    for &xv in &[1.31f64, 1.67] {
        let z = Complex64::new(xv, 0.0);
        if let (Some(ve), Some(vc)) = (e.eval_complex(z), cand2.eval_complex(z)) {
            if ve.sub(vc).norm() < 1e-11 {
                return cand2;
            }
        }
    }
    e.clone()
}
