use std::collections::{HashMap, HashSet};
use crate::ast::Expr;
use crate::num::{BigInt, BigRat, Complex64, ComplexBall};

pub type NodeId = usize;

/// Uniform EML binary operator node: `One` (1), `Var` (x), or `Eml(left, right)` = exp(left) - ln(right).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EmlNode {
    One,
    Var,
    Eml(NodeId, NodeId),
}

/// Hash-consed arena DAG of EML expressions (`T ::= 1 | x | eml(T, T)`).
#[derive(Clone, Debug)]
pub struct EmlDag {
    nodes: Vec<EmlNode>,
    intern: HashMap<EmlNode, NodeId>,
    int_cache: HashMap<BigInt, NodeId>,
    wide_complex_strip: bool,
}

impl Default for EmlDag {
    fn default() -> Self {
        Self::new()
    }
}

impl EmlDag {
    pub fn new() -> Self {
        let mut dag = Self {
            nodes: Vec::new(),
            intern: HashMap::new(),
            int_cache: HashMap::new(),
            wide_complex_strip: false,
        };
        dag.alloc(EmlNode::One); // NodeId 0 = 1
        dag.alloc(EmlNode::Var); // NodeId 1 = x
        dag
    }

    fn alloc(&mut self, node: EmlNode) -> NodeId {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node);
        self.intern.insert(node, id);
        id
    }

    pub fn one(&self) -> NodeId {
        0
    }

    pub fn var(&self) -> NodeId {
        1
    }

    pub fn node(&self, id: NodeId) -> EmlNode {
        self.nodes[id]
    }

    pub fn eml(&mut self, left: NodeId, right: NodeId) -> NodeId {
        self.alloc(EmlNode::Eml(left, right))
    }

    /// e = eml(1, 1) (depth 1, 1 gate)
    pub fn const_e(&mut self) -> NodeId {
        let o = self.one();
        self.eml(o, o)
    }

    /// 0 = eml(1, eml(eml(1, 1), 1)) (depth 3, 3 gates)
    pub fn zero(&mut self) -> NodeId {
        let o = self.one();
        let e = self.const_e();
        let ee = self.eml(e, o);
        self.eml(o, ee)
    }

    /// exp(u) = eml(u, 1)
    pub fn exp(&mut self, u: NodeId) -> NodeId {
        if u == self.zero() {
            return self.one();
        }
        let o = self.one();
        self.eml(u, o)
    }

    /// ln(u) = eml(1, eml(eml(1, u), 1)) (with ln(1) -> 0)
    pub fn ln(&mut self, u: NodeId) -> NodeId {
        if u == self.one() {
            return self.zero();
        }
        if u == self.const_e() {
            return self.one();
        }
        // Check immediate cancellation ln(eml(a, 1)) -> a
        if let EmlNode::Eml(a, r) = self.node(u) {
            if r == self.one() {
                return a;
            }
        }
        let o = self.one();
        let s1 = self.eml(o, u);
        let s2 = self.eml(s1, o);
        self.eml(o, s2)
    }

    /// 1 - v = eml(0, eml(v, 1)) — completely singularity-free for ALL v in C!
    pub fn one_minus(&mut self, v: NodeId) -> NodeId {
        let z = self.zero();
        if v == z {
            return self.one();
        }
        if v == self.one() {
            return z;
        }
        let ev = self.exp(v);
        self.eml(z, ev)
    }

    /// -1 = (e - 1) - e, completely free of ln(0) since e - 1 != 0.
    pub fn neg_one(&mut self) -> NodeId {
        let o = self.one();
        let e = self.const_e();
        let em1 = self.eml(o, e); // e - 1
        let ln_em1 = self.ln(em1);
        let exp_e = self.exp(e);
        self.eml(ln_em1, exp_e)
    }

    /// 2 = 1 - (-1)
    pub fn const_two(&mut self) -> NodeId {
        let m1 = self.neg_one();
        self.one_minus(m1)
    }

    /// Singularity-free negation -v:
    /// - v == 0 -> 0
    /// - v == 1 -> -1 = (e - 1) - e
    /// - v == -1 -> 1
    /// - otherwise -> (1 - v) - 1 = eml(ln(1 - v), e)
    pub fn neg(&mut self, v: NodeId) -> NodeId {
        let z = self.zero();
        if v == z {
            return z;
        }
        if v == self.one() {
            return self.neg_one();
        }
        if v == self.neg_one() {
            return self.one();
        }
        let omv = self.one_minus(v);
        let ln_omv = self.ln(omv);
        let e = self.const_e(); // exp(1) = e
        self.eml(ln_omv, e)
    }

    /// Scale `u / e^2` in 4 EML gates without `ln(ln(u))` (safe at `u = 1` and free of `2*pi*i` wrap for all `u` off `(-inf, 0]`).
    pub fn scale_down_e2(&mut self, u: NodeId) -> NodeId {
        let z = self.zero();
        if u == z {
            return z;
        }
        let three = self.const_bigint(&BigInt::from_i64(3));
        let ln3 = self.ln(three);
        let t1 = self.eml(ln3, u); // 3 - ln(u)
        let et1 = self.exp(t1);
        let t2 = self.eml(z, et1); // 1 - (3 - ln(u)) = ln(u) - 2
        self.exp(t2)
    }

    /// Scale `e^2 * w` in 4 EML gates without `ln(ln(w))`.
    pub fn scale_up_e2(&mut self, w: NodeId) -> NodeId {
        let z = self.zero();
        if w == z {
            return z;
        }
        let three = self.const_bigint(&BigInt::from_i64(3));
        let ln3 = self.ln(three);
        let s1 = self.eml(z, w); // 1 - ln(w)
        let es1 = self.exp(s1);
        let s2 = self.eml(ln3, es1); // 3 - (1 - ln(w)) = ln(w) + 2
        self.exp(s2)
    }

    /// Strip-safe complex subtraction `u - v = e^2 * (u/e^2 - v/e^2)` expanding the principal-branch strip
    /// from `|Im(v)| < pi` to `|Im(v)| < e^2 * pi (~23.2)` so complex values like `-4 - 4*I` never wrap modulo `2*pi*i`.
    pub fn sub_complex_safe(&mut self, u: NodeId, v: NodeId) -> NodeId {
        let z = self.zero();
        if v == z {
            return u;
        }
        if u == v {
            return z;
        }
        let u_s = self.scale_down_e2(u);
        let v_s = self.scale_down_e2(v);
        let diff_s = self.sub(u_s, v_s);
        self.scale_up_e2(diff_s)
    }

    pub fn add_complex_safe(&mut self, u: NodeId, v: NodeId) -> NodeId {
        let z = self.zero();
        if v == z {
            return u;
        }
        if u == z {
            return v;
        }
        let v_s = self.scale_down_e2(v);
        let nv_s = self.neg(v_s);
        let u_s = self.scale_down_e2(u);
        let sum_s = self.sub(u_s, nv_s);
        self.scale_up_e2(sum_s)
    }

    /// Singularity-free subtraction u - v:
    /// - v == 0 -> u
    /// - u == 0 -> -v
    /// - u == v -> 0
    /// - u == 1 -> 1 - v
    /// - otherwise -> eml(ln(u), exp(v))
    pub fn sub(&mut self, u: NodeId, v: NodeId) -> NodeId {
        let z = self.zero();
        if v == z {
            return u;
        }
        if u == z {
            return self.neg(v);
        }
        if u == v {
            return z;
        }
        if u == self.one() {
            return self.one_minus(v);
        }
        let lu = self.ln(u);
        let ev = self.exp(v);
        self.eml(lu, ev)
    }

    /// Singularity-free addition u + v = u - (-v).
    pub fn add(&mut self, u: NodeId, v: NodeId) -> NodeId {
        let z = self.zero();
        if v == z {
            return u;
        }
        if u == z {
            return v;
        }
        let nv = self.neg(v);
        self.sub(u, nv)
    }

    /// Singularity-free multiplication u * v.
    pub fn mul(&mut self, u: NodeId, v: NodeId) -> NodeId {
        let z = self.zero();
        if u == z || v == z {
            return z;
        }
        let o = self.one();
        if u == o {
            return v;
        }
        if v == o {
            return u;
        }
        let m1 = self.neg_one();
        if u == m1 {
            return self.neg(v);
        }
        if v == m1 {
            return self.neg(u);
        }
        let lu = self.ln(u);
        let lv = self.ln(v);
        let s = self.add(lu, lv);
        self.exp(s)
    }

    /// Singularity-free division u / v (assumes v != 0).
    pub fn div(&mut self, u: NodeId, v: NodeId) -> NodeId {
        let z = self.zero();
        if u == z {
            return z;
        }
        if v == self.one() {
            return u;
        }
        if u == v {
            return self.one();
        }
        let lu = self.ln(u);
        let lv = self.ln(v);
        let diff = self.sub(lu, lv);
        self.exp(diff)
    }

    /// Compile an arbitrary BigInt into a pure {1, eml} constant DAG without ln(0).
    pub fn const_bigint(&mut self, n: &BigInt) -> NodeId {
        if n.is_zero() {
            return self.zero();
        }
        if n.is_neg() {
            let pos = self.const_bigint(&n.abs());
            return self.neg(pos);
        }
        if n.is_one() {
            return self.one();
        }
        if let Some(&cached) = self.int_cache.get(n) {
            return cached;
        }
        let two_bi = BigInt::from_i64(2);
        let res = if n == &two_bi {
            self.const_two()
        } else {
            let (q, r) = n.div_rem(&two_bi);
            let half = self.const_bigint(&q);
            let two = self.const_two();
            let doubled = self.mul(two, half);
            if r.is_zero() {
                doubled
            } else {
                let o = self.one();
                self.add(doubled, o)
            }
        };
        self.int_cache.insert(n.clone(), res);
        res
    }

    pub fn const_rat(&mut self, r: &BigRat) -> NodeId {
        let num = self.const_bigint(r.num());
        if r.den().is_one() {
            num
        } else {
            let den = self.const_bigint(r.den());
            self.div(num, den)
        }
    }

    /// i * pi = ln(-1) (principal branch Log(-1) = i*pi)
    pub fn const_i_pi(&mut self) -> NodeId {
        let m1 = self.neg_one();
        self.ln(m1)
    }

    /// Imaginary unit i = exp((1/2) * ln(-1)) = exp(i*pi/2)
    pub fn const_i(&mut self) -> NodeId {
        let ipi = self.const_i_pi();
        let two = self.const_two();
        let half_ipi = self.div(ipi, two);
        self.exp(half_ipi)
    }

    /// pi = (i * pi) / i = exp(ln(i*pi) - ln(i))
    pub fn const_pi(&mut self) -> NodeId {
        let ipi = self.const_i_pi();
        let i = self.const_i();
        self.div(ipi, i)
    }

    /// Compile any `Expr` into a hash-consed EML DAG using strip-expanded complex addition/subtraction
    /// (`|Im(v)| < e^2 * pi ~ 23.2`) whenever `ConstI` is present, avoiding `2*pi*i` wrapping on large complex terms.
    pub fn compile_expr_strip_safe(&mut self, expr: &Expr) -> NodeId {
        let prev = self.wide_complex_strip;
        self.wide_complex_strip = true;
        let out = self.compile_expr(expr);
        self.wide_complex_strip = prev;
        out
    }

    /// Compile any `Expr` (from Mathematica, SymPy, or EML) into a singularity-free hash-consed EML DAG.
    pub fn compile_expr(&mut self, expr: &Expr) -> NodeId {
        // Fold x-free non-EML constant expressions that evaluate cleanly to `0`, `1`, or `-1`
        // so unsimplified algebraic constants (e.g. `2*(Sqrt[2]/2)^2 - 1 = 0` or `Sqrt[1] = 1`) never hit `ln(0)` in `sub` or `neg`.
        if !matches!(expr, Expr::Eml(_, _) | Expr::Rat(_) | Expr::Var) && !Self::expr_contains_var(expr) {
            if let Some(c) = expr.eval_complex(Complex64::new(0.0, 0.0)) {
                if c.norm() < 1e-13 {
                    return self.zero();
                }
                if (c.re - 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                    return self.one();
                }
                if (c.re + 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                    return self.neg_one();
                }
            }
        }
        match expr {
            Expr::Rat(r) => self.const_rat(r),
            Expr::ConstE => self.const_e(),
            Expr::ConstPi => self.const_pi(),
            Expr::ConstI => self.const_i(),
            Expr::Var => self.var(),
            Expr::Eml(l, r) => {
                let lid = self.compile_expr(l);
                let rid = self.compile_expr(r);
                self.eml(lid, rid)
            }
            Expr::Exp(a) => {
                let aid = self.compile_expr(a);
                self.exp(aid)
            }
            Expr::Ln(a) => {
                let aid = self.compile_expr(a);
                self.ln(aid)
            }
            Expr::Neg(a) => {
                let aid = self.compile_expr(a);
                self.neg(aid)
            }
            Expr::Sub(a, b) => {
                let aid = self.compile_expr(a);
                let bid = self.compile_expr(b);
                if (self.wide_complex_strip || !Self::expr_contains_var(expr))
                    && Self::expr_contains_i(expr)
                {
                    self.sub_complex_safe(aid, bid)
                } else {
                    self.sub(aid, bid)
                }
            }
            Expr::Add(v) => {
                let use_complex_safe = (self.wide_complex_strip || !Self::expr_contains_var(expr))
                    && Self::expr_contains_i(expr);
                let add_fn = |dag: &mut Self, x: NodeId, y: NodeId| {
                    if use_complex_safe {
                        dag.add_complex_safe(x, y)
                    } else {
                        dag.add(x, y)
                    }
                };
                // Partition constant terms first so cancelling constants like `-2*(Sqrt[2]/2)^2 + 1` fold to `0`!
                let mut const_terms = Vec::new();
                let mut var_terms = Vec::new();
                for item in v {
                    if !matches!(item, Expr::Eml(_, _)) && !Self::expr_contains_var(item) {
                        const_terms.push(item);
                    } else {
                        var_terms.push(item);
                    }
                }
                let mut acc = self.zero();
                if const_terms.len() >= 2 {
                    let const_sum = const_terms
                        .iter()
                        .fold(Expr::zero(), |s, x| Expr::add(s, (*x).clone()));
                    if let Some(c) = const_sum.eval_complex(Complex64::new(0.0, 0.0)) {
                        if c.norm() < 1e-13 {
                            acc = self.zero();
                        } else if (c.re - 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                            acc = self.one();
                        } else if (c.re + 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                            acc = self.neg_one();
                        } else {
                            for ct in const_terms {
                                let tid = self.compile_expr(ct);
                                acc = add_fn(self, acc, tid);
                            }
                        }
                    } else {
                        for ct in const_terms {
                            let tid = self.compile_expr(ct);
                            acc = add_fn(self, acc, tid);
                        }
                    }
                } else {
                    for ct in const_terms {
                        let tid = self.compile_expr(ct);
                        acc = add_fn(self, acc, tid);
                    }
                }
                for item in var_terms {
                    let tid = self.compile_expr(item);
                    acc = add_fn(self, acc, tid);
                }
                acc
            }
            Expr::Mul(v) => {
                let mut acc = self.one();
                for item in v {
                    let fid = self.compile_expr(item);
                    acc = self.mul(acc, fid);
                }
                acc
            }
            Expr::Div(a, b) => {
                let aid = self.compile_expr(a);
                let bid = self.compile_expr(b);
                self.div(aid, bid)
            }
            Expr::Pow(a, b) => {
                if let Expr::Rat(r) = &**b {
                    if r.is_zero() {
                        return self.one();
                    }
                    if r.is_one() {
                        return self.compile_expr(a);
                    }
                    if let Some(ei) = r.to_i64() {
                        if (-8..=8).contains(&ei) {
                            let base = self.compile_expr(a);
                            let mut acc = self.one();
                            for _ in 0..ei.unsigned_abs() {
                                acc = self.mul(acc, base);
                            }
                            return if ei >= 0 {
                                acc
                            } else {
                                let o = self.one();
                                self.div(o, acc)
                            };
                        }
                    }
                }
                let aid = self.compile_expr(a);
                let bid = self.compile_expr(b);
                let la = self.ln(aid);
                let prod = self.mul(bid, la);
                self.exp(prod)
            }
            Expr::Sqrt(a) => {
                let aid = self.compile_expr(a);
                let half = self.const_rat(&BigRat::new_i64(1, 2));
                let la = self.ln(aid);
                let prod = self.mul(half, la);
                self.exp(prod)
            }
            Expr::Atan(a) => {
                // Strip-safe global EML compilation of `atan(w)` on all of R:
                // Using `h = w / (1 + sqrt(1 + w^2))` ensures `|h| < 1 < pi` for ALL real `w in (-inf, inf)`,
                // so `|Im(i * h)| < 1 < pi` never wraps modulo `2*pi*i` inside `1 - i*h = eml(0, exp(i*h))`!
                let w = self.compile_expr(a);
                let o = self.one();
                let w2 = self.mul(w, w);
                let one_p_w2 = self.add(o, w2);
                let half = self.const_rat(&BigRat::new_i64(1, 2));
                let ln_1pw2 = self.ln(one_p_w2);
                let half_ln = self.mul(half, ln_1pw2);
                let sq = self.exp(half_ln);
                let den_h = self.add(o, sq);
                let h = self.div(w, den_h);
                let ci = self.const_i();
                let ih = self.mul(ci, h);
                let num = self.add(o, ih);
                let den = self.one_minus(ih);
                let quot = self.div(num, den);
                let lq = self.ln(quot);
                self.div(lq, ci)
            }
            Expr::Sin(a) => {
                // Use `e_neg = 1 / exp(i*u)` so `|Im(e_neg)| <= 1 < pi` for ALL real `u` (no `2*pi` wrap for `|u| > pi`)!
                let u = self.compile_expr(a);
                let ci = self.const_i();
                let iu = self.mul(ci, u);
                let e_pos = self.exp(iu);
                let o = self.one();
                let e_neg = self.div(o, e_pos);
                let diff = self.sub(e_pos, e_neg);
                let two = self.const_two();
                let two_i = self.mul(two, ci);
                self.div(diff, two_i)
            }
            Expr::Cos(a) => {
                let u = self.compile_expr(a);
                let ci = self.const_i();
                let iu = self.mul(ci, u);
                let e_pos = self.exp(iu);
                let o = self.one();
                let e_neg = self.div(o, e_pos);
                let sum = self.add(e_pos, e_neg);
                let two = self.const_two();
                self.div(sum, two)
            }
            Expr::RootSumLog { .. } | Expr::RootSumRat { .. } => {
                let expanded = expr.expand_rootsum_dyadic();
                self.compile_expr(&expanded)
            }
            other => {
                let lowered = other.lower_to_explog();
                self.compile_expr(&lowered)
            }
        }
    }

    fn expr_contains_i(e: &Expr) -> bool {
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
            | Expr::Atan(a) => Self::expr_contains_i(a),
            Expr::Add(v) | Expr::Mul(v) => v.iter().any(Self::expr_contains_i),
            Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
                Self::expr_contains_i(a) || Self::expr_contains_i(b)
            }
            Expr::RootSumLog { poly, log_coeffs, .. } => {
                poly.iter().any(|g| !g.im.is_zero()) || log_coeffs.iter().any(Self::expr_contains_i)
            }
            Expr::RootSumRat { poly, num_coeffs, den_coeffs, .. } => {
                poly.iter().any(|g| !g.im.is_zero())
                    || num_coeffs.iter().any(Self::expr_contains_i)
                    || den_coeffs.iter().any(Self::expr_contains_i)
            }
        }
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
            | Expr::Atan(a) => Self::expr_contains_var(a),
            Expr::Add(v) | Expr::Mul(v) => v.iter().any(Self::expr_contains_var),
            Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
                Self::expr_contains_var(a) || Self::expr_contains_var(b)
            }
            Expr::RootSumLog { log_coeffs, .. } => log_coeffs.iter().any(Self::expr_contains_var),
            Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
                num_coeffs.iter().any(Self::expr_contains_var)
                    || den_coeffs.iter().any(Self::expr_contains_var)
            }
        }
    }

    /// Tree height d (0 for leaves `1` and `x`).
    pub fn depth(&self, root: NodeId) -> usize {
        let mut memo = HashMap::new();
        self.depth_rec(root, &mut memo)
    }

    fn depth_rec(&self, id: NodeId, memo: &mut HashMap<NodeId, usize>) -> usize {
        if let Some(&d) = memo.get(&id) {
            return d;
        }
        let d = match self.node(id) {
            EmlNode::One | EmlNode::Var => 0,
            EmlNode::Eml(l, r) => 1 + self.depth_rec(l, memo).max(self.depth_rec(r, memo)),
        };
        memo.insert(id, d);
        d
    }

    /// Number of unique `eml` gates reachable from `root` in the deduplicated DAG.
    pub fn dag_gate_count(&self, root: NodeId) -> usize {
        let mut visited = HashSet::new();
        self.count_dag_rec(root, &mut visited)
    }

    fn count_dag_rec(&self, id: NodeId, visited: &mut HashSet<NodeId>) -> usize {
        if !visited.insert(id) {
            return 0;
        }
        match self.node(id) {
            EmlNode::One | EmlNode::Var => 0,
            EmlNode::Eml(l, r) => 1 + self.count_dag_rec(l, visited) + self.count_dag_rec(r, visited),
        }
    }

    /// Number of `eml` gates if unfolded into an explicit tree (can be large when DAG nodes are shared).
    pub fn tree_gate_count(&self, root: NodeId) -> BigInt {
        let mut memo = HashMap::new();
        self.count_tree_rec(root, &mut memo)
    }

    fn count_tree_rec(&self, id: NodeId, memo: &mut HashMap<NodeId, BigInt>) -> BigInt {
        if let Some(c) = memo.get(&id) {
            return c.clone();
        }
        let c = match self.node(id) {
            EmlNode::One | EmlNode::Var => BigInt::zero(),
            EmlNode::Eml(l, r) => {
                BigInt::one() + self.count_tree_rec(l, memo) + self.count_tree_rec(r, memo)
            }
        };
        memo.insert(id, c.clone());
        c
    }

    /// Evaluate the EML DAG at a complex point `z` with memoization across shared DAG nodes.
    pub fn eval_complex(&self, root: NodeId, z: Complex64) -> Option<Complex64> {
        let mut memo = HashMap::new();
        self.eval_rec(root, z, &mut memo)
    }

    fn eval_rec(
        &self,
        id: NodeId,
        z: Complex64,
        memo: &mut HashMap<NodeId, Option<Complex64>>,
    ) -> Option<Complex64> {
        if let Some(&res) = memo.get(&id) {
            return res;
        }
        let res = match self.node(id) {
            EmlNode::One => Some(Complex64::new(1.0, 0.0)),
            EmlNode::Var => Some(z),
            EmlNode::Eml(l, r) => {
                let lv = self.eval_rec(l, z, memo)?;
                let rv = self.eval_rec(r, z, memo)?;
                lv.eml(rv)
            }
        };
        memo.insert(id, res);
        res
    }

    /// Evaluate a constant (x-independent) EML subtree using conservative complex ball arithmetic.
    pub fn eval_constant_ball(&self, root: NodeId) -> Option<ComplexBall> {
        let mut memo = HashMap::new();
        self.eval_ball_rec(root, &mut memo)
    }

    fn eval_ball_rec(
        &self,
        id: NodeId,
        memo: &mut HashMap<NodeId, Option<ComplexBall>>,
    ) -> Option<ComplexBall> {
        if let Some(&res) = memo.get(&id) {
            return res;
        }
        let res = match self.node(id) {
            EmlNode::One => Some(ComplexBall::exact(1.0, 0.0)),
            EmlNode::Var => None,
            EmlNode::Eml(l, r) => {
                let lb = self.eval_ball_rec(l, memo)?;
                let rb = self.eval_ball_rec(r, memo)?;
                lb.eml(rb)
            }
        };
        memo.insert(id, res);
        res
    }

    /// Convert an EML subtree back to an explicit `Expr::Eml` tree (for trees up to moderate size).
    pub fn to_expr(&self, id: NodeId) -> Expr {
        match self.node(id) {
            EmlNode::One => Expr::one(),
            EmlNode::Var => Expr::Var,
            EmlNode::Eml(l, r) => Expr::Eml(Box::new(self.to_expr(l)), Box::new(self.to_expr(r))),
        }
    }

    /// Format an EML node either as an unfolded `eml(...)` string (when tree gates <= `max_inline_gates`)
    /// or as a compact SSA / let-bound EML DAG program.
    pub fn format_eml(&self, root: NodeId, max_inline_gates: u64) -> String {
        let tree_gates = self.tree_gate_count(root);
        if tree_gates.to_i64().map(|g| g <= max_inline_gates as i64).unwrap_or(false) {
            return self.format_tree_rec(root);
        }
        // Let-bound DAG representation so large shared trees stay concise and readable
        let mut order = Vec::new();
        let mut visited = HashSet::new();
        let mut ref_counts = HashMap::new();
        self.topo_collect(root, &mut visited, &mut ref_counts, &mut order);

        let mut names: HashMap<NodeId, String> = HashMap::new();
        let mut defs = Vec::new();
        let mut temp_idx = 1usize;
        for id in order {
            match self.node(id) {
                EmlNode::One => {
                    names.insert(id, "1".into());
                }
                EmlNode::Var => {
                    names.insert(id, "x".into());
                }
                EmlNode::Eml(l, r) => {
                    let ls = names[&l].clone();
                    let rs = names[&r].clone();
                    let expr_s = format!("eml({}, {})", ls, rs);
                    if id != root && (*ref_counts.get(&id).unwrap_or(&0) > 1 || expr_s.len() > 36) {
                        let var = format!("t{}", temp_idx);
                        temp_idx += 1;
                        defs.push(format!("{} = {}", var, expr_s));
                        names.insert(id, var);
                    } else {
                        names.insert(id, expr_s);
                    }
                }
            }
        }
        if defs.is_empty() {
            names.remove(&root).unwrap()
        } else {
            format!("let {} in {}", defs.join("; "), names[&root])
        }
    }

    fn format_tree_rec(&self, id: NodeId) -> String {
        match self.node(id) {
            EmlNode::One => "1".into(),
            EmlNode::Var => "x".into(),
            EmlNode::Eml(l, r) => format!("eml({}, {})", self.format_tree_rec(l), self.format_tree_rec(r)),
        }
    }

    fn topo_collect(
        &self,
        id: NodeId,
        visited: &mut HashSet<NodeId>,
        ref_counts: &mut HashMap<NodeId, usize>,
        order: &mut Vec<NodeId>,
    ) {
        *ref_counts.entry(id).or_insert(0) += 1;
        if !visited.insert(id) {
            return;
        }
        if let EmlNode::Eml(l, r) = self.node(id) {
            self.topo_collect(l, visited, ref_counts, order);
            self.topo_collect(r, visited, ref_counts, order);
        }
        order.push(id);
    }

    /// Differentiate an EML DAG node directly using the single uniform EML rule:
    /// D(eml(L, R)) = D(L)*eml(L, 1) - D(R)/R.
    pub fn diff_in_dag(&mut self, root: NodeId) -> NodeId {
        let mut memo = HashMap::new();
        self.diff_dag_rec(root, &mut memo)
    }

    fn diff_dag_rec(&mut self, id: NodeId, memo: &mut HashMap<NodeId, NodeId>) -> NodeId {
        if let Some(&d) = memo.get(&id) {
            return d;
        }
        let d = match self.node(id) {
            EmlNode::One => self.zero(),
            EmlNode::Var => self.one(),
            EmlNode::Eml(l, r) => {
                let dl = self.diff_dag_rec(l, memo);
                let dr = self.diff_dag_rec(r, memo);
                let exp_l = self.exp(l);
                let left_term = self.mul(dl, exp_l);
                let right_term = self.div(dr, r);
                self.sub(left_term, right_term)
            }
        };
        memo.insert(id, d);
        d
    }
}
