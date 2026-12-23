use std::collections::HashSet;
use crate::ast::Expr;
use crate::eml::{EmlDag, NodeId};
use crate::num::{BigRat, Complex64};
use crate::simplify::{simplify_eml_dag, Simp, SimplifyError};

/// Result of translating an arbitrary input expression to EML and simplifying its EML tree.
#[derive(Clone, Debug)]
pub struct EmlTreePrepared {
    pub dag: EmlDag,
    pub root: NodeId,
    pub raw_eml_gates: usize,
    pub raw_eml_depth: usize,
    pub simp: Simp,
    /// Pure `{exp, ln}` (+ recovered rational powers `u^(p/q)`) canonical expression.
    pub explog_expr: Expr,
    /// Rewritten explicit EML tree after direct EML structural identities.
    pub rewritten_eml_tree: Expr,
}

/// Direct structural EML-tree rewrite pass (`E1`–`E7`) on explicit `Expr::Eml(L, R)` trees:
/// - `eml(0, 1) -> 1`
/// - `eml(1, 1) -> E`
/// - `eml(A, 1) -> exp(A)` (when converted to `{exp, ln}`)
/// - `eml(A, eml(eml(A, B), 1)) -> ln(B)` (Universal Log Cancellation)
/// - `eml(eml(1, eml(eml(1, U), 1)), 1) -> U` (`exp(ln(U)) -> U`)
/// - `eml(A, eml(eml(A, 1), 1)) -> 0` (`exp(A) - exp(A) -> 0`)
pub fn rewrite_eml_tree_rules(expr: &Expr) -> Expr {
    match expr {
        Expr::Eml(l, r) => {
            let rl = rewrite_eml_tree_rules(l);
            let rr = rewrite_eml_tree_rules(r);

            // Universal Log Cancellation: eml(A, eml(eml(A, B), 1)) == ln(B) = eml(1, eml(eml(1, B), 1))
            if let Expr::Eml(inner_l, inner_r) = &rr {
                if inner_r.is_one() {
                    if let Expr::Eml(a2, b) = &**inner_l {
                        if **a2 == rl {
                            if b.is_one() {
                                // ln(1) = 0 = eml(1, eml(eml(1, 1), 1))
                                return Expr::zero();
                            }
                            if !rl.is_one() {
                                let o = Expr::one();
                                return Expr::Eml(
                                    Box::new(o.clone()),
                                    Box::new(Expr::Eml(
                                        Box::new(Expr::Eml(Box::new(o.clone()), b.clone())),
                                        Box::new(o),
                                    )),
                                );
                            }
                        }
                    }
                }
            }

            // Inverse Exp-Log: eml(ln(U), 1) -> U where ln(U) = eml(1, eml(eml(1, U), 1))
            if rr.is_one() {
                if rl.is_zero() {
                    return Expr::one();
                }
                if let Expr::Eml(l1, r1) = &rl {
                    if l1.is_one() {
                        if let Expr::Eml(l2, r2) = &**r1 {
                            if r2.is_one() {
                                if let Expr::Eml(l3, u) = &**l2 {
                                    if l3.is_one() {
                                        return (**u).clone();
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Self-subtraction: eml(A, eml(eml(A, 1), 1)) == exp(A) - exp(A) = 0
            if let Expr::Eml(inner_l, inner_r) = &rr {
                if inner_r.is_one() {
                    if let Expr::Eml(a2, one2) = &**inner_l {
                        if one2.is_one() && **a2 == rl {
                            return Expr::zero();
                        }
                    }
                }
            }

            Expr::Eml(Box::new(rl), Box::new(rr))
        }
        Expr::Neg(a) => Expr::neg(rewrite_eml_tree_rules(a)),
        Expr::Add(v) => v
            .iter()
            .fold(Expr::zero(), |acc, t| Expr::add(acc, rewrite_eml_tree_rules(t))),
        Expr::Sub(a, b) => Expr::sub(rewrite_eml_tree_rules(a), rewrite_eml_tree_rules(b)),
        Expr::Mul(v) => v
            .iter()
            .fold(Expr::one(), |acc, f| Expr::mul(acc, rewrite_eml_tree_rules(f))),
        Expr::Div(a, b) => Expr::div(rewrite_eml_tree_rules(a), rewrite_eml_tree_rules(b)),
        Expr::Pow(a, b) => Expr::pow(rewrite_eml_tree_rules(a), rewrite_eml_tree_rules(b)),
        Expr::Exp(a) => Expr::exp(rewrite_eml_tree_rules(a)),
        Expr::Ln(a) => Expr::ln(rewrite_eml_tree_rules(a)),
        other => other.clone(),
    }
}

/// Translate any expression to an EML DAG, apply direct EML tree reductions + 7-rule bottom-up
/// EML dissolution, and recover explicit fractional-power radicals `exp((p/q)*ln(u)) -> u^(p/q)`.
pub fn prepare_eml_tree(expr: &Expr) -> Result<EmlTreePrepared, SimplifyError> {
    let pre_rewritten = rewrite_eml_tree_rules(expr);
    let mut dag = EmlDag::new();
    let root = dag.compile_expr(&pre_rewritten);
    let raw_eml_gates = dag.dag_gate_count(root);
    let raw_eml_depth = dag.depth(root);
    let simp = simplify_eml_dag(&dag, root)?;
    let explog_raw = simp.to_expr();
    let explog_expr = recover_radicals_from_explog(&explog_raw);
    let rewritten_eml_tree = if raw_eml_gates <= 48 {
        rewrite_eml_tree_rules(&dag.to_expr(root))
    } else {
        pre_rewritten
    };
    Ok(EmlTreePrepared {
        dag,
        root,
        raw_eml_gates,
        raw_eml_depth,
        simp,
        explog_expr,
        rewritten_eml_tree,
    })
}

/// Inspect a `{exp, ln}` expression and peel rational multiples of `ln(u)` out of `exp(...)`:
/// `exp(r + (p/q) * ln(u)) -> exp(r) * u^(p/q)` (turning `u^(1/2)` into `Pow(u, 1/2)`).
pub fn recover_radicals_from_explog(expr: &Expr) -> Expr {
    match expr {
        Expr::Exp(arg) => {
            let clean_arg = recover_radicals_from_explog(arg);
            let mut terms = Vec::new();
            flatten_signed_sum(&clean_arg, true, &mut terms);
            let mut rem_sum = Expr::zero();
            let mut mult_prod = Expr::one();
            for (pos, t) in terms {
                if let Some((rat, ln_inner)) = extract_rational_times_ln(&t) {
                    let signed_rat = if pos { rat } else { -rat };
                    let factor = Expr::pow(ln_inner, Expr::Rat(signed_rat));
                    mult_prod = Expr::mul(mult_prod, factor);
                } else if pos {
                    rem_sum = Expr::add(rem_sum, t);
                } else {
                    rem_sum = Expr::sub(rem_sum, t);
                }
            }
            let rem_factor = if rem_sum.is_zero() {
                Expr::one()
            } else {
                Expr::exp(rem_sum)
            };
            Expr::mul(rem_factor, mult_prod)
        }
        Expr::Ln(a) => Expr::ln(recover_radicals_from_explog(a)),
        Expr::Eml(l, r) => {
            let el = recover_radicals_from_explog(&Expr::exp((**l).clone()));
            let lr = recover_radicals_from_explog(&Expr::ln((**r).clone()));
            Expr::sub(el, lr)
        }
        Expr::Neg(a) => Expr::neg(recover_radicals_from_explog(a)),
        Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, t| {
            Expr::add(acc, recover_radicals_from_explog(t))
        }),
        Expr::Sub(a, b) => Expr::sub(
            recover_radicals_from_explog(a),
            recover_radicals_from_explog(b),
        ),
        Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, f| {
            Expr::mul(acc, recover_radicals_from_explog(f))
        }),
        Expr::Div(a, b) => Expr::div(
            recover_radicals_from_explog(a),
            recover_radicals_from_explog(b),
        ),
        Expr::Pow(a, b) => Expr::pow(
            recover_radicals_from_explog(a),
            recover_radicals_from_explog(b),
        ),
        Expr::Sqrt(a) => Expr::Pow(
            Box::new(recover_radicals_from_explog(a)),
            Box::new(Expr::rat(1, 2)),
        ),
        other => other.clone(),
    }
}

fn flatten_signed_sum(e: &Expr, positive: bool, out: &mut Vec<(bool, Expr)>) {
    match e {
        Expr::Add(v) => {
            for item in v {
                flatten_signed_sum(item, positive, out);
            }
        }
        Expr::Sub(a, b) => {
            flatten_signed_sum(a, positive, out);
            flatten_signed_sum(b, !positive, out);
        }
        Expr::Neg(a) => flatten_signed_sum(a, !positive, out),
        other => out.push((positive, other.clone())),
    }
}

fn extract_rational_times_ln(e: &Expr) -> Option<(BigRat, Expr)> {
    match e {
        Expr::Ln(u) => Some((BigRat::one(), (**u).clone())),
        Expr::Neg(inner) => {
            let (q, u) = extract_rational_times_ln(inner)?;
            Some((-q, u))
        }
        Expr::Div(num, den) => {
            if let Expr::Rat(d) = &**den {
                if !d.is_zero() {
                    let (q, u) = extract_rational_times_ln(num)?;
                    return Some((&q / d, u));
                }
            }
            None
        }
        Expr::Mul(factors) => {
            let mut coeff = BigRat::one();
            let mut ln_arg: Option<Expr> = None;
            for f in factors {
                match f {
                    Expr::Rat(r) => coeff = &coeff * r,
                    Expr::Ln(u) if ln_arg.is_none() => ln_arg = Some((**u).clone()),
                    _ => return None,
                }
            }
            ln_arg.map(|u| (coeff, u))
        }
        _ => None,
    }
}

/// Tree-level integral pre-simplification on `{exp, ln}` / EML expressions BEFORE building a full Risch tower!
/// Implements:
/// 1. Direct derivative-divides / Chez-chain-rule substitution `int g(u(x)) * u'(x) dx -> G(u(x))`
///    over `{exp, ln, eml}` subtrees (`Exp(a)`, `Ln(a)`, `a`, `Eml(l, r)`).
/// 2. Exact logarithmic derivative recognition `c * u'(x) / u(x) -> c * ln(u(x))`.
pub fn try_eml_tree_derivative_divides<F>(expr: &Expr, integrate_rec: &F, depth: usize) -> Option<Expr>
where
    F: Fn(&Expr, usize) -> Option<Expr>,
{
    if depth > 3 || !expr_has_x(expr) {
        return None;
    }

    // Collect candidate non-trivial subtrees `u(x)` from the `{exp, ln}` tree
    let mut candidates = Vec::new();
    let mut seen = HashSet::new();
    collect_explog_candidates(expr, &mut candidates, &mut seen);

    // Sort candidates from larger to smaller subtrees (but strictly smaller than `expr` unless inside `Exp`/`Ln`)
    candidates.sort_by_key(|c| std::cmp::Reverse(ast_nodes(c)));

    for u in candidates {
        if u == *expr || u == Expr::Var || !expr_has_x(&u) {
            continue;
        }
        let du = u.diff();
        if du.is_zero() {
            continue;
        }

        // Fast exact check 1: `f(x)` is a constant multiple of `u'(x) / u(x)` -> `c * ln(u(x))`
        let log_deriv = Expr::div(du.clone(), u.clone());
        if let Some(c) = numerical_const_ratio(expr, &log_deriv) {
            let anti = Expr::mul(c, Expr::ln(u.clone()));
            if verify_antideriv_complex(expr, &anti) {
                return Some(anti);
            }
        }

        // Fast exact check 2: `f(x)` is a constant multiple of `u'(x)` -> `c * u(x)`
        if let Some(c) = numerical_const_ratio(expr, &du) {
            let anti = Expr::mul(c, u.clone());
            if verify_antideriv_complex(expr, &anti) {
                return Some(anti);
            }
        }

        // General EML/exp-log Derivative-Divides Substitution:
        // Replace `u(x)` syntactically by a placeholder variable, divide by `u'(x)` if `u'(x)` cancels
        // (e.g. `u = ln(x), du = 1/x => f(x) / (1/x) = x * f(x)`, or `u = exp(x), du = exp(x) => f / t`,
        // or general factor cancellation in `Mul`/`Div`).
        if let Some(g_of_t) = isolate_function_of_u(expr, &u, &du) {
            if let Some(big_g) = integrate_rec(&g_of_t, depth + 1) {
                let candidate_anti = subst_var(&big_g, &u);
                if verify_antideriv_complex(expr, &candidate_anti) {
                    return Some(candidate_anti);
                }
            }
        }
    }
    None
}

fn collect_explog_candidates(e: &Expr, out: &mut Vec<Expr>, seen: &mut HashSet<Expr>) {
    let mut push = |cand: &Expr| {
        if expr_has_x(cand) && *cand != Expr::Var && seen.insert(cand.clone()) {
            out.push(cand.clone());
        }
    };
    match e {
        Expr::Exp(a) => {
            push(e);
            push(a);
            collect_explog_candidates(a, out, seen);
        }
        Expr::Ln(a) => {
            push(e);
            push(a);
            collect_explog_candidates(a, out, seen);
        }
        Expr::Eml(l, r) => {
            push(e);
            push(l);
            push(r);
            collect_explog_candidates(l, out, seen);
            collect_explog_candidates(r, out, seen);
        }
        Expr::Pow(a, b) => {
            push(a);
            collect_explog_candidates(a, out, seen);
            collect_explog_candidates(b, out, seen);
        }
        Expr::Sqrt(a) => {
            push(e);
            push(a);
            collect_explog_candidates(a, out, seen);
        }
        Expr::Neg(a)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sinh(a)
        | Expr::Cosh(a)
        | Expr::Tanh(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => {
            push(e);
            push(a);
            collect_explog_candidates(a, out, seen);
        }
        Expr::Add(v) | Expr::Mul(v) => {
            for item in v {
                collect_explog_candidates(item, out, seen);
            }
        }
        Expr::Sub(a, b) | Expr::Div(a, b) => {
            collect_explog_candidates(a, out, seen);
            collect_explog_candidates(b, out, seen);
        }
        _ => {}
    }
}

/// Given `f(x)`, `u(x)`, and `du(x) = u'(x)`, attempt to rewrite `f(x) / u'(x)` as `g(t)` (with `t` stored in `Expr::Var`)
/// with zero remaining dependence on `x`!
fn isolate_function_of_u(f: &Expr, u: &Expr, du: &Expr) -> Option<Expr> {
    // Special clean cases for `u = ln(x)` (`du = 1/x`) and `u = exp(x)` (`du = u`):
    // Use `sentinel` expression `ConstPi`? No — expression might contain `ConstPi`!
    // Instead we traverse `f` directly: replace exact matches of `u` by `TargetVar`, and verify all original `Expr::Var` vanish!
    #[derive(Clone, PartialEq, Eq)]
    enum Staged {
        TargetT,
        OrigX,
        Rat(BigRat),
        ConstE,
        ConstPi,
        ConstI,
        Neg(Box<Staged>),
        Add(Vec<Staged>),
        Sub(Box<Staged>, Box<Staged>),
        Mul(Vec<Staged>),
        Div(Box<Staged>, Box<Staged>),
        Pow(Box<Staged>, Box<Staged>),
        Exp(Box<Staged>),
        Ln(Box<Staged>),
    }

    fn stage_expr(e: &Expr, u: &Expr) -> Option<Staged> {
        if e == u {
            return Some(Staged::TargetT);
        }
        // Notice: `exp(k * u)` when `u = ln(...)` or `exp(a + b)` when `u = exp(a)`:
        if let (Expr::Exp(arg), Expr::Exp(u_arg)) = (e, u) {
            if arg == u_arg {
                return Some(Staged::TargetT);
            }
            // `exp(u_arg + rest)` -> `t * exp(rest)`!
            if let Expr::Add(terms) = &**arg {
                if let Some(pos) = terms.iter().position(|x| x == &**u_arg) {
                    let mut rem = Vec::new();
                    for (i, item) in terms.iter().enumerate() {
                        if i != pos {
                            rem.push(stage_expr(item, u)?);
                        }
                    }
                    let rem_staged = if rem.len() == 1 {
                        rem.pop().unwrap()
                    } else {
                        Staged::Add(rem)
                    };
                    return Some(Staged::Mul(vec![
                        Staged::TargetT,
                        Staged::Exp(Box::new(rem_staged)),
                    ]));
                }
            }
        }
        match e {
            Expr::Var => Some(Staged::OrigX),
            Expr::Rat(r) => Some(Staged::Rat(r.clone())),
            Expr::ConstE => Some(Staged::ConstE),
            Expr::ConstPi => Some(Staged::ConstPi),
            Expr::ConstI => Some(Staged::ConstI),
            Expr::Neg(a) => Some(Staged::Neg(Box::new(stage_expr(a, u)?))),
            Expr::Add(v) => {
                let mut out = Vec::with_capacity(v.len());
                for x in v {
                    out.push(stage_expr(x, u)?);
                }
                Some(Staged::Add(out))
            }
            Expr::Sub(a, b) => Some(Staged::Sub(
                Box::new(stage_expr(a, u)?),
                Box::new(stage_expr(b, u)?),
            )),
            Expr::Mul(v) => {
                let mut out = Vec::with_capacity(v.len());
                for x in v {
                    out.push(stage_expr(x, u)?);
                }
                Some(Staged::Mul(out))
            }
            Expr::Div(a, b) => Some(Staged::Div(
                Box::new(stage_expr(a, u)?),
                Box::new(stage_expr(b, u)?),
            )),
            Expr::Pow(a, b) => Some(Staged::Pow(
                Box::new(stage_expr(a, u)?),
                Box::new(stage_expr(b, u)?),
            )),
            Expr::Exp(a) => Some(Staged::Exp(Box::new(stage_expr(a, u)?))),
            Expr::Ln(a) => Some(Staged::Ln(Box::new(stage_expr(a, u)?))),
            Expr::Eml(l, r) => {
                let sl = stage_expr(l, u)?;
                let sr = stage_expr(r, u)?;
                Some(Staged::Sub(
                    Box::new(Staged::Exp(Box::new(sl))),
                    Box::new(Staged::Ln(Box::new(sr))),
                ))
            }
            _ => None,
        }
    }

    fn has_orig_x(s: &Staged) -> bool {
        match s {
            Staged::OrigX => true,
            Staged::TargetT | Staged::Rat(_) | Staged::ConstE | Staged::ConstPi | Staged::ConstI => false,
            Staged::Neg(a) | Staged::Exp(a) | Staged::Ln(a) => has_orig_x(a),
            Staged::Add(v) | Staged::Mul(v) => v.iter().any(has_orig_x),
            Staged::Sub(a, b) | Staged::Div(a, b) | Staged::Pow(a, b) => {
                has_orig_x(a) || has_orig_x(b)
            }
        }
    }

    fn unstage(s: &Staged) -> Expr {
        match s {
            Staged::TargetT | Staged::OrigX => Expr::Var,
            Staged::Rat(r) => Expr::Rat(r.clone()),
            Staged::ConstE => Expr::ConstE,
            Staged::ConstPi => Expr::ConstPi,
            Staged::ConstI => Expr::ConstI,
            Staged::Neg(a) => Expr::neg(unstage(a)),
            Staged::Add(v) => v.iter().fold(Expr::zero(), |acc, x| Expr::add(acc, unstage(x))),
            Staged::Sub(a, b) => Expr::sub(unstage(a), unstage(b)),
            Staged::Mul(v) => v.iter().fold(Expr::one(), |acc, x| Expr::mul(acc, unstage(x))),
            Staged::Div(a, b) => Expr::div(unstage(a), unstage(b)),
            Staged::Pow(a, b) => Expr::pow(unstage(a), unstage(b)),
            Staged::Exp(a) => Expr::exp(unstage(a)),
            Staged::Ln(a) => Expr::ln(unstage(a)),
        }
    }

    fn collect_num_den(s: &Staged, num: &mut Vec<Staged>, den: &mut Vec<Staged>) {
        match s {
            Staged::Mul(v) => {
                for item in v {
                    collect_num_den(item, num, den);
                }
            }
            Staged::Div(a, b) => {
                collect_num_den(a, num, den);
                collect_num_den(b, den, num);
            }
            other => num.push(other.clone()),
        }
    }

    let sf = stage_expr(&f.lower_to_explog(), u)?;
    let sdu = stage_expr(&du.lower_to_explog(), u)?;

    // Build multiplicative factor lists of `sf / sdu` and cancel identical factors!
    let mut num = Vec::new();
    let mut den = Vec::new();
    collect_num_den(&sf, &mut num, &mut den);
    collect_num_den(&sdu, &mut den, &mut num);

    // Cancel matching factors between `num` and `den`
    let mut i = 0;
    while i < num.len() {
        if let Some(j) = den.iter().position(|d| d == &num[i]) {
            num.remove(i);
            den.remove(j);
        } else {
            i += 1;
        }
    }

    // If `OrigX` still remains only because `OrigX = exp(TargetT)` when `u = ln(x)`, rewrite `OrigX -> Exp(TargetT)`!
    let replace_x_if_ln = |s: &Staged| -> Staged {
        fn rec(s: &Staged) -> Staged {
            match s {
                Staged::OrigX => Staged::Exp(Box::new(Staged::TargetT)),
                Staged::Neg(a) => Staged::Neg(Box::new(rec(a))),
                Staged::Exp(a) => Staged::Exp(Box::new(rec(a))),
                Staged::Ln(a) => Staged::Ln(Box::new(rec(a))),
                Staged::Add(v) => Staged::Add(v.iter().map(rec).collect()),
                Staged::Mul(v) => Staged::Mul(v.iter().map(rec).collect()),
                Staged::Sub(a, b) => Staged::Sub(Box::new(rec(a)), Box::new(rec(b))),
                Staged::Div(a, b) => Staged::Div(Box::new(rec(a)), Box::new(rec(b))),
                Staged::Pow(a, b) => Staged::Pow(Box::new(rec(a)), Box::new(rec(b))),
                other => other.clone(),
            }
        }
        rec(s)
    };

    if (num.iter().any(has_orig_x) || den.iter().any(has_orig_x)) && *u == Expr::ln(Expr::Var) {
        num = num.iter().map(replace_x_if_ln).collect();
        den = den.iter().map(replace_x_if_ln).collect();
    }

    if num.iter().any(has_orig_x) || den.iter().any(has_orig_x) {
        return None;
    }

    let num_expr = num.iter().fold(Expr::one(), |acc, s| Expr::mul(acc, unstage(s)));
    let den_expr = den.iter().fold(Expr::one(), |acc, s| Expr::mul(acc, unstage(s)));
    let g_t = Expr::div(num_expr, den_expr);

    // Double-check numerically that `g_t(u(x)) * u'(x) == f(x)`!
    let check_lhs = Expr::mul(subst_var(&g_t, u), du.clone());
    if same_value_complex(f, &check_lhs) {
        Some(g_t)
    } else {
        None
    }
}

fn subst_var(e: &Expr, target: &Expr) -> Expr {
    match e {
        Expr::Var => target.clone(),
        Expr::Neg(a) => Expr::neg(subst_var(a, target)),
        Expr::Add(v) => v.iter().fold(Expr::zero(), |acc, t| Expr::add(acc, subst_var(t, target))),
        Expr::Sub(a, b) => Expr::sub(subst_var(a, target), subst_var(b, target)),
        Expr::Mul(v) => v.iter().fold(Expr::one(), |acc, f| Expr::mul(acc, subst_var(f, target))),
        Expr::Div(a, b) => Expr::div(subst_var(a, target), subst_var(b, target)),
        Expr::Pow(a, b) => Expr::pow(subst_var(a, target), subst_var(b, target)),
        Expr::Exp(a) => Expr::exp(subst_var(a, target)),
        Expr::Ln(a) => Expr::ln(subst_var(a, target)),
        Expr::Sqrt(a) => Expr::Sqrt(Box::new(subst_var(a, target))),
        Expr::Sin(a) => Expr::Sin(Box::new(subst_var(a, target))),
        Expr::Cos(a) => Expr::Cos(Box::new(subst_var(a, target))),
        Expr::Tan(a) => Expr::Tan(Box::new(subst_var(a, target))),
        Expr::Sinh(a) => Expr::Sinh(Box::new(subst_var(a, target))),
        Expr::Cosh(a) => Expr::Cosh(Box::new(subst_var(a, target))),
        Expr::Tanh(a) => Expr::Tanh(Box::new(subst_var(a, target))),
        Expr::Asin(a) => Expr::Asin(Box::new(subst_var(a, target))),
        Expr::Acos(a) => Expr::Acos(Box::new(subst_var(a, target))),
        Expr::Atan(a) => Expr::Atan(Box::new(subst_var(a, target))),
        Expr::Eml(l, r) => Expr::Eml(Box::new(subst_var(l, target)), Box::new(subst_var(r, target))),
        Expr::RootSumLog { poly, mult, log_coeffs } => Expr::RootSumLog {
            poly: poly.clone(),
            mult: *mult,
            log_coeffs: log_coeffs.iter().map(|c| subst_var(c, target)).collect(),
        },
        Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => Expr::RootSumRat {
            poly: poly.clone(),
            mult: *mult,
            num_coeffs: num_coeffs.iter().map(|c| subst_var(c, target)).collect(),
            den_coeffs: den_coeffs.iter().map(|c| subst_var(c, target)).collect(),
        },
        other => other.clone(),
    }
}

fn numerical_const_ratio(a: &Expr, b: &Expr) -> Option<Expr> {
    let pts = [
        Complex64::new(0.41, 0.13),
        Complex64::new(0.73, -0.19),
        Complex64::new(1.27, 0.11),
    ];
    let mut ratios = Vec::new();
    for z in pts {
        let va = a.eval_complex(z)?;
        let vb = b.eval_complex(z)?;
        if !va.is_finite() || !vb.is_finite() || vb.norm() < 1e-10 {
            continue;
        }
        let q = va.div(vb)?;
        if q.is_finite() {
            ratios.push(q);
        }
    }
    if ratios.len() < 2 {
        return None;
    }
    let r0 = ratios[0];
    for r in &ratios[1..] {
        if r.sub(r0).norm() > 1e-9 * (1.0 + r0.norm()) {
            return None;
        }
    }
    // Snap small rational real/imag parts `p/q` (`|q| <= 24`)
    let snap_rat = |v: f64| -> Option<BigRat> {
        for q in 1..=24_i64 {
            let p = (v * (q as f64)).round() as i64;
            if ((p as f64) / (q as f64) - v).abs() < 1e-10 {
                return Some(BigRat::new_i64(p, q));
            }
        }
        None
    };
    let re = snap_rat(r0.re)?;
    let im = snap_rat(r0.im)?;
    let c_expr = if im.is_zero() {
        Expr::Rat(re)
    } else if re.is_zero() {
        Expr::mul(Expr::Rat(im), Expr::ConstI)
    } else {
        Expr::add(Expr::Rat(re), Expr::mul(Expr::Rat(im), Expr::ConstI))
    };
    if same_value_complex(a, &Expr::mul(c_expr.clone(), b.clone())) {
        Some(c_expr)
    } else {
        None
    }
}

fn same_value_complex(a: &Expr, b: &Expr) -> bool {
    let pts = [
        Complex64::new(0.37, 0.11),
        Complex64::new(0.83, -0.17),
        Complex64::new(1.31, 0.09),
    ];
    let mut checked = 0;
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
        checked += 1;
    }
    checked >= 2
}

pub fn verify_antideriv_complex(f: &Expr, anti: &Expr) -> bool {
    let df = anti.diff();
    if same_value_complex(f, &df) {
        return true;
    }
    crate::algebraic::verify_on_real_domain(f, anti)
}

fn expr_has_x(e: &Expr) -> bool {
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
        | Expr::Atan(a) => expr_has_x(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(expr_has_x),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            expr_has_x(a) || expr_has_x(b)
        }
        Expr::RootSumLog { log_coeffs, .. } => log_coeffs.iter().any(expr_has_x),
        Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
            num_coeffs.iter().any(expr_has_x) || den_coeffs.iter().any(expr_has_x)
        }
    }
}

fn ast_nodes(e: &Expr) -> usize {
    match e {
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI | Expr::Var => 1,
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
        | Expr::Atan(a) => 1 + ast_nodes(a),
        Expr::Add(v) | Expr::Mul(v) => 1 + v.iter().map(ast_nodes).sum::<usize>(),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            1 + ast_nodes(a) + ast_nodes(b)
        }
        Expr::RootSumLog { log_coeffs, .. } => 2 + log_coeffs.iter().map(ast_nodes).sum::<usize>(),
        Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
            2 + num_coeffs.iter().map(ast_nodes).sum::<usize>()
                + den_coeffs.iter().map(ast_nodes).sum::<usize>()
        }
    }
}
