use std::collections::BTreeMap;
use crate::ast::Expr;
use crate::num::{BigInt, BigRat, Complex64, GaussRat};

/// Simplify an exp-log / complex-exponential / EML `Expr` back into clean standard elementary functions
/// (`sin`, `cos`, `atan`, `asin`, `sqrt`, `exp`, `log`, rational arithmetic) without spurious imaginary units `I`.
pub fn to_elementary(expr: &Expr) -> Expr {
    let e1 = normalize_powers_and_radicals(expr);
    let e2 = recognize_inverse_trig_patterns(&e1);
    let e3 = reconstruct_trig_and_atan(&e2);
    let e4 = polish_elementary(&e3);

    // Safety invariant: verify numerical agreement at test points (up to an additive integration constant
    // when Lazard-Rioboo atan(A/B) shifts log branches by a constant, so we check BOTH value equality
    // OR derivative equality depending on caller; here `to_elementary` preserves exact value except
    // Rioboo conjugate-log -> atan which shifts by at most a piecewise constant, handled in `to_elementary_antiderivative`!).
    e4
}

/// Convert an antiderivative `F(x)` back into clean real elementary functions (`sin`, `cos`, `atan`, `asin`, `sqrt`, `log`, `exp`),
/// allowing constant-of-integration branch shifts (such as `i/2 * ln((x-i)/(x+i)) = atan(x) + const`)
/// and verifying numerically that `D(F_elem) == D(F)`!
pub fn to_elementary_antiderivative(anti: &Expr) -> Expr {
    let cand = polish_elementary(&reconstruct_rioboo_conjugate_logs(&to_elementary(anti)));
    if same_derivative_numerically(anti, &cand) {
        cand
    } else {
        let fallback = to_elementary(anti);
        if same_derivative_numerically(anti, &fallback) {
            fallback
        } else {
            anti.clone()
        }
    }
}

/// Simplify an integrand / value-preserving expression back to standard elementary functions (strictly preserving values, no `+ C` shift).
pub fn to_elementary_value(expr: &Expr) -> Expr {
    let cand = to_elementary(expr);
    if same_value_numerically(expr, &cand) {
        cand
    } else {
        expr.clone()
    }
}

/// Step 1: Normalize rational radicals `(p/q)**(1/2)` (including negative rationals `(-4/3)**(1/2) -> 2/3*I*sqrt(3)`),
/// flatten `(exp(u))**k -> exp(k*u)`, and rewrite `u**(1/2) -> sqrt(u)`.
fn normalize_powers_and_radicals(e: &Expr) -> Expr {
    match e {
        Expr::Eml(l, r) => {
            let nl = normalize_powers_and_radicals(l);
            let nr = normalize_powers_and_radicals(r);
            Expr::sub(Expr::exp(nl), Expr::ln(nr))
        }
        Expr::Neg(a) => Expr::neg(normalize_powers_and_radicals(a)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for t in v {
                acc = Expr::add(acc, normalize_powers_and_radicals(t));
            }
            acc
        }
        Expr::Sub(a, b) => Expr::sub(
            normalize_powers_and_radicals(a),
            normalize_powers_and_radicals(b),
        ),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for f in v {
                acc = Expr::mul(acc, normalize_powers_and_radicals(f));
            }
            acc
        }
        Expr::Div(a, b) => Expr::div(
            normalize_powers_and_radicals(a),
            normalize_powers_and_radicals(b),
        ),
        Expr::Exp(a) => Expr::exp(normalize_powers_and_radicals(a)),
        Expr::Ln(a) => Expr::ln(normalize_powers_and_radicals(a)),
        Expr::Sqrt(a) => simplify_sqrt(normalize_powers_and_radicals(a)),
        Expr::Sin(a) => Expr::Sin(Box::new(normalize_powers_and_radicals(a))),
        Expr::Cos(a) => Expr::Cos(Box::new(normalize_powers_and_radicals(a))),
        Expr::Tan(a) => Expr::Tan(Box::new(normalize_powers_and_radicals(a))),
        Expr::Sinh(a) => Expr::Sinh(Box::new(normalize_powers_and_radicals(a))),
        Expr::Cosh(a) => Expr::Cosh(Box::new(normalize_powers_and_radicals(a))),
        Expr::Tanh(a) => Expr::Tanh(Box::new(normalize_powers_and_radicals(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(normalize_powers_and_radicals(a))),
        Expr::Acos(a) => Expr::Acos(Box::new(normalize_powers_and_radicals(a))),
        Expr::Atan(a) => Expr::Atan(Box::new(normalize_powers_and_radicals(a))),
        Expr::Pow(a, b) => {
            let na = normalize_powers_and_radicals(a);
            let nb = normalize_powers_and_radicals(b);
            // (exp(u))^k -> exp(k * u) for integer k
            if let (Expr::Exp(u), Expr::Rat(q)) = (&na, &nb) {
                if q.is_integer() {
                    return Expr::exp(Expr::mul(Expr::Rat(q.clone()), (**u).clone()));
                }
            }
            if nb == Expr::rat(1, 2) {
                return simplify_sqrt(na);
            }
            if nb == Expr::rat(-1, 2) {
                return Expr::div(Expr::one(), simplify_sqrt(na));
            }
            if let Expr::Rat(q) = &nb {
                if !q.is_integer() && q.den().to_i64() == Some(2) {
                    if let Some(k) = q.num().to_i64() {
                        if k == 3 {
                            return Expr::mul(na.clone(), simplify_sqrt(na));
                        }
                    }
                }
            }
            Expr::pow(na, nb)
        }
        other => other.clone(),
    }
}

/// Simplify `sqrt(p / q)` into `(sqrt_num / q) * sqrt(squarefree_core) [* I if negative]`.
fn simplify_sqrt(arg: Expr) -> Expr {
    if let Expr::Rat(r) = &arg {
        if r.is_zero() {
            return Expr::zero();
        }
        let is_neg = r.is_neg();
        let abs_r = r.abs();
        if let (Some(n), Some(d)) = (abs_r.num().to_i64(), abs_r.den().to_i64()) {
            if n <= 1_000_000 && d <= 1_000_000 {
                // sqrt(n / d) = sqrt(n * d) / d
                let nd = n * d;
                let (sq_out, sq_rem) = extract_square_factor(nd);
                let coeff = Expr::Rat(BigRat::new_i64(sq_out, d));
                let rad_part = if sq_rem == 1 {
                    coeff
                } else {
                    Expr::mul(coeff, Expr::Sqrt(Box::new(Expr::int(sq_rem))))
                };
                return if is_neg {
                    Expr::mul(Expr::ConstI, rad_part)
                } else {
                    rad_part
                };
            }
        }
    }
    Expr::Sqrt(Box::new(arg))
}

fn extract_square_factor(mut n: i64) -> (i64, i64) {
    let mut out = 1i64;
    let mut rem = 1i64;
    let mut d = 2i64;
    while d * d <= n {
        let mut cnt = 0;
        while n % d == 0 {
            n /= d;
            cnt += 1;
        }
        for _ in 0..(cnt / 2) {
            out *= d;
        }
        if cnt % 2 == 1 {
            rem *= d;
        }
        d += 1;
    }
    rem *= n;
    (out, rem)
}

/// Step 2: Recognize `-I * ln(I * u + sqrt(1 - u^2)) -> asin(u)`.
fn recognize_inverse_trig_patterns(e: &Expr) -> Expr {
    match e {
        Expr::Mul(factors) => {
            // Check `-I * ln(I*x + sqrt(1 - x^2))`
            let mapped: Vec<Expr> = factors.iter().map(recognize_inverse_trig_patterns).collect();
            if mapped.len() == 2 {
                if let Some(u) = match_asin_pair(&mapped[0], &mapped[1])
                    .or_else(|| match_asin_pair(&mapped[1], &mapped[0]))
                {
                    return Expr::Asin(Box::new(u));
                }
            }
            let mut acc = Expr::one();
            for f in mapped {
                acc = Expr::mul(acc, f);
            }
            acc
        }
        Expr::Neg(inner) => {
            let ni = recognize_inverse_trig_patterns(inner);
            if let Expr::Mul(v) = &ni {
                if v.len() == 2 {
                    if let Some(u) = match_pos_i_asin_pair(&v[0], &v[1])
                        .or_else(|| match_pos_i_asin_pair(&v[1], &v[0]))
                    {
                        return Expr::Asin(Box::new(u));
                    }
                }
            }
            Expr::neg(ni)
        }
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for t in v {
                acc = Expr::add(acc, recognize_inverse_trig_patterns(t));
            }
            acc
        }
        Expr::Sub(a, b) => Expr::sub(
            recognize_inverse_trig_patterns(a),
            recognize_inverse_trig_patterns(b),
        ),
        Expr::Div(a, b) => Expr::div(
            recognize_inverse_trig_patterns(a),
            recognize_inverse_trig_patterns(b),
        ),
        Expr::Exp(a) => Expr::exp(recognize_inverse_trig_patterns(a)),
        Expr::Ln(a) => Expr::ln(recognize_inverse_trig_patterns(a)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(recognize_inverse_trig_patterns(a))),
        Expr::Pow(a, b) => Expr::pow(
            recognize_inverse_trig_patterns(a),
            recognize_inverse_trig_patterns(b),
        ),
        other => other.clone(),
    }
}

fn match_asin_pair(c: &Expr, l: &Expr) -> Option<Expr> {
    if *c == Expr::neg(Expr::ConstI) {
        match_asin_ln_arg(l)
    } else {
        None
    }
}

fn match_pos_i_asin_pair(c: &Expr, l: &Expr) -> Option<Expr> {
    if *c == Expr::ConstI {
        match_asin_ln_arg(l)
    } else {
        None
    }
}

fn match_asin_ln_arg(l: &Expr) -> Option<Expr> {
    let Expr::Ln(arg) = l else { return None };
    let Expr::Add(terms) = &**arg else { return None };
    if terms.len() != 2 {
        return None;
    }
    // Match `I * x + sqrt(1 - x^2)` in either order
    let check = |t_ix: &Expr, t_sq: &Expr| -> Option<Expr> {
        let is_ix = matches!(t_ix, Expr::Mul(v) if v.len() == 2 && ((v[0] == Expr::ConstI && v[1] == Expr::Var) || (v[1] == Expr::ConstI && v[0] == Expr::Var)));
        if !is_ix {
            return None;
        }
        let Expr::Sqrt(rad) = t_sq else { return None };
        // `1 - x^2` or `-x^2 + 1`
        let test_pt = Complex64::new(0.37, 0.0);
        let expected = 1.0 - 0.37 * 0.37;
        let actual = rad.eval_complex(test_pt)?;
        if (actual.re - expected).abs() < 1e-12 && actual.im.abs() < 1e-12 && !contains_i(rad) {
            Some(Expr::Var)
        } else {
            None
        }
    };
    check(&terms[0], &terms[1]).or_else(|| check(&terms[1], &terms[0]))
}

/// Step 3: Reconstruct real trigonometric functions from `exp(I * theta)` (`cos(theta) + I*sin(theta)`),
/// expand products over `Q(i)`, and cancel all disappearing imaginary terms!
fn reconstruct_trig_and_atan(e: &Expr) -> Expr {
    // Replace every `Exp(u)` where `u = I * theta` (with `theta` real, i.e., I-free!) by `Cos(theta) + I * Sin(theta)`
    let substituted = replace_imag_exps_with_euler(e);
    // Expand linear combinations of real basis atoms with `GaussRat` coefficients so `I` cancels out cleanly!
    collect_complex_linear_terms(&substituted)
}

fn contains_i(e: &Expr) -> bool {
    match e {
        Expr::ConstI => true,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::Var => false,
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
        | Expr::Atan(a) => contains_i(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(contains_i),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            contains_i(a) || contains_i(b)
        }
        Expr::RootSumLog { poly, log_coeffs, .. } => {
            poly.iter().any(|g| !g.im.is_zero()) || log_coeffs.iter().any(contains_i)
        }
        Expr::RootSumRat { poly, num_coeffs, den_coeffs, .. } => {
            poly.iter().any(|g| !g.im.is_zero())
                || num_coeffs.iter().any(contains_i)
                || den_coeffs.iter().any(contains_i)
        }
    }
}

/// If `u` equals `I * theta` where `theta` contains NO `ConstI`, return `(sign: +1 or -1, positive_theta)`.
fn extract_pure_imag_arg(u: &Expr) -> Option<(i8, Expr)> {
    let (re, im) = split_real_imag(u)?;
    if !re.is_zero() || im.is_zero() {
        return None;
    }
    // Canonicalize sign of `im` so `-2*x` becomes `(-1, 2*x)` and `+2*x` becomes `(+1, 2*x)`!
    let (sign, mag) = canonical_real_sign(&im);
    Some((sign, mag))
}

fn canonical_real_sign(e: &Expr) -> (i8, Expr) {
    match e {
        Expr::Neg(inner) => (-1, (**inner).clone()),
        Expr::Rat(r) if r.is_neg() => (-1, Expr::Rat(-r)),
        Expr::Mul(v) if !v.is_empty() => {
            if let Expr::Rat(r) = &v[0] {
                if r.is_neg() {
                    let mut rest = Expr::Rat(-r);
                    for f in &v[1..] {
                        rest = Expr::mul(rest, f.clone());
                    }
                    return (-1, rest);
                }
            }
            if let Expr::Neg(first) = &v[0] {
                let mut rest = (**first).clone();
                for f in &v[1..] {
                    rest = Expr::mul(rest, f.clone());
                }
                return (-1, rest);
            }
            (1, e.clone())
        }
        _ => (1, e.clone()),
    }
}

/// Decompose `e` into `Some((re, im))` with `e == re + I * im` and `re, im` completely `ConstI`-free!
fn split_real_imag(e: &Expr) -> Option<(Expr, Expr)> {
    if !contains_i(e) {
        return Some((e.clone(), Expr::zero()));
    }
    match e {
        Expr::ConstI => Some((Expr::zero(), Expr::one())),
        Expr::Neg(a) => {
            let (ra, ia) = split_real_imag(a)?;
            Some((Expr::neg(ra), Expr::neg(ia)))
        }
        Expr::Add(v) => {
            let mut re = Expr::zero();
            let mut im = Expr::zero();
            for item in v {
                let (r, i) = split_real_imag(item)?;
                re = Expr::add(re, r);
                im = Expr::add(im, i);
            }
            Some((re, im))
        }
        Expr::Sub(a, b) => {
            let (ra, ia) = split_real_imag(a)?;
            let (rb, ib) = split_real_imag(b)?;
            Some((Expr::sub(ra, rb), Expr::sub(ia, ib)))
        }
        Expr::Mul(v) => {
            let mut re = Expr::one();
            let mut im = Expr::zero();
            for item in v {
                let (r, i) = split_real_imag(item)?;
                // (re + I*im)*(r + I*i) = (re*r - im*i) + I*(re*i + im*r)
                let new_re = Expr::sub(Expr::mul(re.clone(), r.clone()), Expr::mul(im.clone(), i.clone()));
                let new_im = Expr::add(Expr::mul(re, i), Expr::mul(im, r));
                re = new_re;
                im = new_im;
            }
            Some((re, im))
        }
        Expr::Div(a, b) => {
            if !contains_i(b) {
                let (ra, ia) = split_real_imag(a)?;
                return Some((Expr::div(ra, (**b).clone()), Expr::div(ia, (**b).clone())));
            }
            if **b == Expr::ConstI {
                // (ra + I*ia) / I = ia - I*ra
                let (ra, ia) = split_real_imag(a)?;
                return Some((ia, Expr::neg(ra)));
            }
            None
        }
        _ => None,
    }
}

fn replace_imag_exps_with_euler(e: &Expr) -> Expr {
    match e {
        Expr::Exp(u) => {
            let nu = replace_imag_exps_with_euler(u);
            if let Some((sign, theta)) = extract_pure_imag_arg(&nu) {
                let cos_t = Expr::Cos(Box::new(theta.clone()));
                let sin_t = Expr::Sin(Box::new(theta));
                if sign >= 0 {
                    Expr::add(cos_t, Expr::mul(Expr::ConstI, sin_t))
                } else {
                    Expr::sub(cos_t, Expr::mul(Expr::ConstI, sin_t))
                }
            } else {
                Expr::exp(nu)
            }
        }
        Expr::Neg(a) => Expr::neg(replace_imag_exps_with_euler(a)),
        Expr::Add(v) => {
            let mut acc = Expr::zero();
            for t in v {
                acc = Expr::add(acc, replace_imag_exps_with_euler(t));
            }
            acc
        }
        Expr::Sub(a, b) => Expr::sub(
            replace_imag_exps_with_euler(a),
            replace_imag_exps_with_euler(b),
        ),
        Expr::Mul(v) => {
            let mut acc = Expr::one();
            for f in v {
                acc = Expr::mul(acc, replace_imag_exps_with_euler(f));
            }
            acc
        }
        Expr::Div(a, b) => Expr::div(
            replace_imag_exps_with_euler(a),
            replace_imag_exps_with_euler(b),
        ),
        Expr::Ln(a) => Expr::ln(replace_imag_exps_with_euler(a)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(replace_imag_exps_with_euler(a))),
        Expr::Pow(a, b) => {
            // Also expand `(A - B)^2` when `A, B` contain Sin/Cos? Let's handle integer powers `2` of sums containing I!
            let na = replace_imag_exps_with_euler(a);
            let nb = replace_imag_exps_with_euler(b);
            if nb == Expr::int(2) && contains_i(&na) {
                return Expr::mul(na.clone(), na);
            }
            Expr::pow(na, nb)
        }
        other => other.clone(),
    }
}

/// Expand products over sums and collect `GaussRat` coefficients on canonical base monomials so cancelling `I` terms vanish!
fn collect_complex_linear_terms(e: &Expr) -> Expr {
    let terms = expand_to_linear_map(e);
    map_to_expr(terms)
}

fn expand_to_linear_map(e: &Expr) -> BTreeMap<String, (Expr, GaussRat)> {
    match e {
        Expr::Rat(r) => {
            let mut m = BTreeMap::new();
            if !r.is_zero() {
                m.insert("1".into(), (Expr::one(), GaussRat::from_rat(r.clone())));
            }
            m
        }
        Expr::ConstI => {
            let mut m = BTreeMap::new();
            m.insert("1".into(), (Expr::one(), GaussRat::i()));
            m
        }
        Expr::Neg(a) => {
            let mut m = expand_to_linear_map(a);
            for (_, (_, c)) in m.iter_mut() {
                *c = -&*c;
            }
            m
        }
        Expr::Add(v) => {
            let mut acc: BTreeMap<String, (Expr, GaussRat)> = BTreeMap::new();
            for item in v {
                for (k, (atom, c)) in expand_to_linear_map(item) {
                    merge_term(&mut acc, k, atom, c);
                }
            }
            acc
        }
        Expr::Sub(a, b) => {
            let mut acc = expand_to_linear_map(a);
            for (k, (atom, c)) in expand_to_linear_map(b) {
                merge_term(&mut acc, k, atom, -c);
            }
            acc
        }
        Expr::Mul(v) => {
            let mut acc: BTreeMap<String, (Expr, GaussRat)> = BTreeMap::new();
            acc.insert("1".into(), (Expr::one(), GaussRat::one()));
            for factor in v {
                let fmap = expand_to_linear_map(factor);
                let mut next: BTreeMap<String, (Expr, GaussRat)> = BTreeMap::new();
                for (_, (a1, c1)) in &acc {
                    for (_, (a2, c2)) in &fmap {
                        let prod_c = c1 * c2;
                        if prod_c.is_zero() {
                            continue;
                        }
                        let prod_atom = canonical_mul_atoms(a1, a2);
                        let key = prod_atom.to_sympy();
                        merge_term(&mut next, key, prod_atom, prod_c);
                    }
                }
                acc = next;
            }
            acc
        }
        Expr::Div(a, b) => {
            if let Expr::Rat(rb) = &**b {
                let inv = GaussRat::from_rat(rb.inv());
                let mut m = expand_to_linear_map(a);
                for (_, (_, c)) in m.iter_mut() {
                    *c = &*c * &inv;
                }
                return m;
            }
            if **b == Expr::ConstI {
                let neg_i = -GaussRat::i();
                let mut m = expand_to_linear_map(a);
                for (_, (_, c)) in m.iter_mut() {
                    *c = &*c * &neg_i;
                }
                return m;
            }
            let na = collect_complex_linear_terms(a);
            let nb = collect_complex_linear_terms(b);
            let atom = Expr::div(na, nb);
            let mut m = BTreeMap::new();
            m.insert(atom.to_sympy(), (atom, GaussRat::one()));
            m
        }
        other => {
            let clean = match other {
                Expr::Ln(a) => Expr::ln(collect_complex_linear_terms(a)),
                Expr::Exp(a) => Expr::exp(collect_complex_linear_terms(a)),
                Expr::Sin(a) => Expr::Sin(Box::new(collect_complex_linear_terms(a))),
                Expr::Cos(a) => Expr::Cos(Box::new(collect_complex_linear_terms(a))),
                Expr::Sqrt(a) => simplify_sqrt(collect_complex_linear_terms(a)),
                _ => other.clone(),
            };
            let mut m = BTreeMap::new();
            m.insert(clean.to_sympy(), (clean, GaussRat::one()));
            m
        }
    }
}

fn canonical_mul_atoms(a: &Expr, b: &Expr) -> Expr {
    if a.is_one() {
        return b.clone();
    }
    if b.is_one() {
        return a.clone();
    }
    let mut list = Vec::new();
    match a {
        Expr::Mul(v) => list.extend(v.iter().cloned()),
        other => list.push(other.clone()),
    }
    match b {
        Expr::Mul(v) => list.extend(v.iter().cloned()),
        other => list.push(other.clone()),
    }
    list.sort_by_key(|x| x.to_sympy());
    let mut acc = Expr::one();
    for item in list {
        acc = Expr::mul(acc, item);
    }
    acc
}

fn merge_term(
    map: &mut BTreeMap<String, (Expr, GaussRat)>,
    key: String,
    atom: Expr,
    c: GaussRat,
) {
    if c.is_zero() {
        return;
    }
    if let Some((_, existing_c)) = map.get_mut(&key) {
        let sum = &*existing_c + &c;
        if sum.is_zero() {
            map.remove(&key);
        } else {
            *existing_c = sum;
        }
    } else {
        map.insert(key, (atom, c));
    }
}

fn map_to_expr(map: BTreeMap<String, (Expr, GaussRat)>) -> Expr {
    let mut acc = Expr::zero();
    for (_, (atom, c)) in map {
        if c.is_zero() {
            continue;
        }
        let c_expr = if c.im.is_zero() {
            Expr::Rat(c.re)
        } else if c.re.is_zero() {
            if c.im.is_one() {
                Expr::ConstI
            } else if c.im.is_neg_one() {
                Expr::neg(Expr::ConstI)
            } else {
                Expr::mul(Expr::Rat(c.im), Expr::ConstI)
            }
        } else {
            Expr::add(Expr::Rat(c.re), Expr::mul(Expr::Rat(c.im), Expr::ConstI))
        };
        let term = if atom.is_one() {
            c_expr
        } else {
            Expr::mul(c_expr, atom)
        };
        acc = Expr::add(acc, term);
    }
    acc
}

/// Step 4 (Antiderivatives): Lazard-Rioboo Real Conversion of Complex Conjugate Logarithms!
/// Converts `(alpha + I*beta)*ln(A + I*B) + (alpha - I*beta)*ln(A - I*B)`
/// into `alpha * ln(A^2 + B^2) + 2 * beta * atan(A / B)`!
fn reconstruct_rioboo_conjugate_logs(e: &Expr) -> Expr {
    let summands: Vec<Expr> = match e {
        Expr::Add(v) => v.clone(),
        other => vec![other.clone()],
    };
    if summands.len() < 2 {
        return e.clone();
    }

    struct LogEntry {
        idx: usize,
        alpha: Expr,
        beta: Expr,
        a_re: Expr,
        b_im: Expr,
    }

    let mut logs: Vec<LogEntry> = Vec::new();
    for (idx, term) in summands.iter().enumerate() {
        if let Some((coeff, arg)) = extract_coeff_and_ln(term) {
            if let (Some((alpha, beta)), Some((a_re, b_im))) =
                (split_real_imag(&coeff), split_real_imag(&arg))
            {
                if !b_im.is_zero() {
                    logs.push(LogEntry {
                        idx,
                        alpha,
                        beta,
                        a_re,
                        b_im,
                    });
                }
            }
        }
    }

    let mut used = vec![false; summands.len()];
    let mut out = Expr::zero();

    for i in 0..logs.len() {
        if used[logs[i].idx] {
            continue;
        }
        for j in (i + 1)..logs.len() {
            if used[logs[j].idx] {
                continue;
            }
            // Check if logs[i] and logs[j] are complex conjugates:
            // alpha_i == alpha_j, beta_i == -beta_j, a_re_i == a_re_j, b_im_i == -b_im_j
            let cond = same_value_numerically(&logs[i].alpha, &logs[j].alpha)
                && same_value_numerically(&logs[i].beta, &Expr::neg(logs[j].beta.clone()))
                && same_value_numerically(&logs[i].a_re, &logs[j].a_re)
                && same_value_numerically(&logs[i].b_im, &Expr::neg(logs[j].b_im.clone()));
            if cond {
                used[logs[i].idx] = true;
                used[logs[j].idx] = true;

                // Pick the representative whose `b_im` is positive at x = 1.37 so `atan(A / B)` has clean positive denominator
                let b_val = logs[i]
                    .b_im
                    .eval_complex(Complex64::new(1.37, 0.0))
                    .map(|z| z.re)
                    .unwrap_or(1.0);
                let chosen = if b_val >= 0.0 { &logs[i] } else { &logs[j] };

                if !chosen.alpha.is_zero() {
                    let norm_sq = Expr::add(
                        Expr::pow(chosen.a_re.clone(), Expr::int(2)),
                        Expr::pow(chosen.b_im.clone(), Expr::int(2)),
                    );
                    out = Expr::add(out, Expr::mul(chosen.alpha.clone(), Expr::ln(norm_sq)));
                }
                if !chosen.beta.is_zero() {
                    let two_beta = collect_complex_linear_terms(&Expr::mul(Expr::int(2), chosen.beta.clone()));
                    let ratio = polish_ratio(&chosen.a_re, &chosen.b_im);
                    out = Expr::add(out, Expr::mul(two_beta, Expr::Atan(Box::new(ratio))));
                }
                break;
            }
        }
    }

    for (idx, term) in summands.into_iter().enumerate() {
        if !used[idx] {
            out = Expr::add(out, term);
        }
    }
    out
}

fn polish_ratio(num: &Expr, den: &Expr) -> Expr {
    if den.is_one() {
        return num.clone();
    }
    // Simplify `(x + 1/2) / (sqrt(3)/2)` -> `(2*x + 1) / sqrt(3)` when `1/2` appears in `den`
    if let Expr::Mul(v) = den {
        if v.len() == 2 {
            if let Expr::Rat(r) = &v[0] {
                if r.num().is_one() && !r.den().is_one() {
                    let scale = Expr::Rat(BigRat::new(r.den().clone(), BigInt::one()));
                    let scaled_num = collect_complex_linear_terms(&Expr::mul(scale, num.clone()));
                    return Expr::div(scaled_num, v[1].clone());
                }
            }
        }
    }
    Expr::div(num.clone(), den.clone())
}

fn extract_coeff_and_ln(term: &Expr) -> Option<(Expr, Expr)> {
    match term {
        Expr::Ln(arg) => Some((Expr::one(), (**arg).clone())),
        Expr::Neg(inner) => {
            let (c, arg) = extract_coeff_and_ln(inner)?;
            Some((Expr::neg(c), arg))
        }
        Expr::Mul(factors) => {
            let mut ln_pos = None;
            for (i, f) in factors.iter().enumerate() {
                if matches!(f, Expr::Ln(_)) {
                    if ln_pos.is_some() {
                        return None;
                    }
                    ln_pos = Some(i);
                }
            }
            let pos = ln_pos?;
            let Expr::Ln(arg) = &factors[pos] else { unreachable!() };
            let mut coeff = Expr::one();
            for (i, f) in factors.iter().enumerate() {
                if i != pos {
                    coeff = Expr::mul(coeff, f.clone());
                }
            }
            Some((coeff, (**arg).clone()))
        }
        _ => None,
    }
}

fn polish_elementary(e: &Expr) -> Expr {
    collect_complex_linear_terms(e)
}

fn same_value_numerically(a: &Expr, b: &Expr) -> bool {
    let pts = [
        Complex64::new(0.41, 0.0),
        Complex64::new(0.73, 0.19),
        Complex64::new(1.37, -0.11),
    ];
    let mut ok_count = 0usize;
    for z in pts {
        let (Some(va), Some(vb)) = (a.eval_complex(z), b.eval_complex(z)) else { continue };
        if !va.is_finite() || !vb.is_finite() {
            continue;
        }
        let scale = 1.0 + va.norm() + vb.norm();
        if va.sub(vb).norm() > 1e-8 * scale {
            return false;
        }
        ok_count += 1;
    }
    ok_count > 0
}

fn same_derivative_numerically(a: &Expr, b: &Expr) -> bool {
    let pts = [
        Complex64::new(0.41, 0.05),
        Complex64::new(0.73, -0.08),
        Complex64::new(1.37, 0.11),
    ];
    let h = 1e-7;
    let mut ok_count = 0usize;
    for z in pts {
        let zp = Complex64::new(z.re + h, z.im);
        let zm = Complex64::new(z.re - h, z.im);
        let (Some(ap), Some(am), Some(bp), Some(bm)) = (
            a.eval_complex(zp),
            a.eval_complex(zm),
            b.eval_complex(zp),
            b.eval_complex(zm),
        ) else {
            continue;
        };
        if !ap.is_finite() || !am.is_finite() || !bp.is_finite() || !bm.is_finite() {
            continue;
        }
        let da = Complex64::new((ap.re - am.re) / (2.0 * h), (ap.im - am.im) / (2.0 * h));
        let db = Complex64::new((bp.re - bm.re) / (2.0 * h), (bp.im - bm.im) / (2.0 * h));
        let scale = 1.0 + da.norm() + db.norm();
        if da.sub(db).norm() > 1e-4 * scale {
            return false;
        }
        ok_count += 1;
    }
    ok_count > 0
}
