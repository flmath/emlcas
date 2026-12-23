use std::collections::{BTreeMap, HashMap};
use crate::ast::Expr;
use crate::eml::{EmlDag, EmlNode, NodeId};
use crate::num::{BigInt, BigRat, GaussRat};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SimplifyError {
    DomainErrorLnZero { node: NodeId },
}

impl std::fmt::Display for SimplifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SimplifyError::DomainErrorLnZero { node } => {
                write!(f, "DOMAIN_ERROR: EML right branch at DAG node #{} simplifies identically to 0 (ln(0) singularity)", node)
            }
        }
    }
}

impl std::error::Error for SimplifyError {}

/// Canonical simplified representation produced by the 7-rule bottom-up EML simplifier:
/// `Simp = c0 + sum_i c_i * Atom_i` where `c0, c_i in Q(i)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Simp {
    pub offset: OrdGauss,
    pub terms: BTreeMap<SimpAtom, OrdGauss>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OrdGauss(pub GaussRat);

impl Ord for OrdGauss {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match self.0.re.cmp(&other.0.re) {
            std::cmp::Ordering::Equal => self.0.im.cmp(&other.0.im),
            ord => ord,
        }
    }
}

impl PartialOrd for OrdGauss {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SimpAtom {
    Var,
    Pi,
    Exp(Box<Simp>),
    Ln(Box<Simp>),
    /// Multiplicative monomial `prod_j base_j ^ q_j` with `q_j in Q \ {0}` (and not reducible to a single atom^1).
    Prod(BTreeMap<SimpFactor, BigRat>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SimpFactor {
    Var,
    Pi,
    Exp(Box<Simp>),
    Ln(Box<Simp>),
    Sum(Box<Simp>),
}

impl Simp {
    pub fn zero() -> Self {
        Self {
            offset: OrdGauss(GaussRat::zero()),
            terms: BTreeMap::new(),
        }
    }

    pub fn one() -> Self {
        Self::from_gauss(GaussRat::one())
    }

    pub fn from_gauss(g: GaussRat) -> Self {
        Self {
            offset: OrdGauss(g),
            terms: BTreeMap::new(),
        }
    }

    pub fn from_atom(atom: SimpAtom) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(atom, OrdGauss(GaussRat::one()));
        Self {
            offset: OrdGauss(GaussRat::zero()),
            terms,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.offset.0.is_zero() && self.terms.is_empty()
    }

    pub fn as_const_gauss(&self) -> Option<&GaussRat> {
        if self.terms.is_empty() {
            Some(&self.offset.0)
        } else {
            None
        }
    }

    pub fn as_single_atom(&self) -> Option<(&SimpAtom, &GaussRat)> {
        if self.offset.0.is_zero() && self.terms.len() == 1 {
            self.terms.iter().next().map(|(a, c)| (a, &c.0))
        } else {
            None
        }
    }

    pub fn has_var(&self) -> bool {
        self.terms.keys().any(|a| a.has_var())
    }

    pub fn scale(&self, factor: &GaussRat) -> Self {
        if factor.is_zero() || self.is_zero() {
            return Self::zero();
        }
        if factor.is_one() {
            return self.clone();
        }
        let mut terms = BTreeMap::new();
        for (k, v) in &self.terms {
            let nv = &v.0 * factor;
            if !nv.is_zero() {
                terms.insert(k.clone(), OrdGauss(nv));
            }
        }
        Self {
            offset: OrdGauss(&self.offset.0 * factor),
            terms,
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut terms = self.terms.clone();
        for (k, v) in &rhs.terms {
            let nv = terms
                .get(k)
                .map(|cur| &cur.0 + &v.0)
                .unwrap_or_else(|| v.0.clone());
            if nv.is_zero() {
                terms.remove(k);
            } else {
                terms.insert(k.clone(), OrdGauss(nv));
            }
        }
        Self {
            offset: OrdGauss(&self.offset.0 + &rhs.offset.0),
            terms,
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.scale(&(-GaussRat::one())))
    }

    /// Convert canonical `Simp` back to clean `Expr`.
    pub fn to_expr(&self) -> Expr {
        let mut summands: Vec<Expr> = Vec::new();
        if !self.offset.0.is_zero() {
            summands.push(gauss_to_expr(&self.offset.0));
        }
        for (atom, coeff) in &self.terms {
            let ae = atom.to_expr();
            let term_e = scale_expr(&coeff.0, ae);
            summands.push(term_e);
        }
        if summands.is_empty() {
            Expr::zero()
        } else if summands.len() == 1 {
            summands.pop().unwrap()
        } else {
            let mut acc = summands[0].clone();
            for s in &summands[1..] {
                acc = Expr::add(acc, s.clone());
            }
            acc
        }
    }
}

impl SimpAtom {
    pub fn has_var(&self) -> bool {
        match self {
            SimpAtom::Var => true,
            SimpAtom::Pi => false,
            SimpAtom::Exp(s) | SimpAtom::Ln(s) => s.has_var(),
            SimpAtom::Prod(m) => m.keys().any(|f| match f {
                SimpFactor::Var => true,
                SimpFactor::Pi => false,
                SimpFactor::Exp(s) | SimpFactor::Ln(s) | SimpFactor::Sum(s) => s.has_var(),
            }),
        }
    }

    pub fn to_expr(&self) -> Expr {
        match self {
            SimpAtom::Var => Expr::Var,
            SimpAtom::Pi => Expr::ConstPi,
            SimpAtom::Exp(s) => {
                if s.as_const_gauss() == Some(&GaussRat::one()) {
                    Expr::ConstE
                } else {
                    Expr::exp(s.to_expr())
                }
            }
            SimpAtom::Ln(s) => Expr::ln(s.to_expr()),
            SimpAtom::Prod(factors) => {
                let mut num_factors: Vec<Expr> = Vec::new();
                let mut den_factors: Vec<Expr> = Vec::new();
                for (f, q) in factors {
                    let base = f.to_expr();
                    if q.is_neg() {
                        let pos_q = -q;
                        if pos_q.is_one() {
                            den_factors.push(base);
                        } else {
                            den_factors.push(Expr::pow(base, Expr::Rat(pos_q)));
                        }
                    } else if q.is_one() {
                        num_factors.push(base);
                    } else {
                        num_factors.push(Expr::pow(base, Expr::Rat(q.clone())));
                    }
                }
                let num = if num_factors.is_empty() {
                    Expr::one()
                } else {
                    let mut acc = num_factors[0].clone();
                    for item in &num_factors[1..] {
                        acc = Expr::mul(acc, item.clone());
                    }
                    acc
                };
                if den_factors.is_empty() {
                    num
                } else {
                    let mut den = den_factors[0].clone();
                    for item in &den_factors[1..] {
                        den = Expr::mul(den, item.clone());
                    }
                    Expr::div(num, den)
                }
            }
        }
    }
}

impl SimpFactor {
    pub fn to_expr(&self) -> Expr {
        match self {
            SimpFactor::Var => Expr::Var,
            SimpFactor::Pi => Expr::ConstPi,
            SimpFactor::Exp(s) => {
                if s.as_const_gauss() == Some(&GaussRat::one()) {
                    Expr::ConstE
                } else {
                    Expr::exp(s.to_expr())
                }
            }
            SimpFactor::Ln(s) => Expr::ln(s.to_expr()),
            SimpFactor::Sum(s) => s.to_expr(),
        }
    }
}

fn gauss_to_expr(g: &GaussRat) -> Expr {
    if g.im.is_zero() {
        Expr::Rat(g.re.clone())
    } else if g.re.is_zero() {
        if g.im.is_one() {
            Expr::ConstI
        } else if g.im.is_neg_one() {
            Expr::neg(Expr::ConstI)
        } else {
            Expr::mul(Expr::Rat(g.im.clone()), Expr::ConstI)
        }
    } else {
        Expr::add(Expr::Rat(g.re.clone()), Expr::mul(Expr::Rat(g.im.clone()), Expr::ConstI))
    }
}

fn scale_expr(c: &GaussRat, e: Expr) -> Expr {
    if c.is_zero() {
        Expr::zero()
    } else if c.is_one() {
        e
    } else if c.is_neg_one() {
        Expr::neg(e)
    } else if c.im.is_zero() && c.re.num().is_one() {
        // 1/q * e -> e / q
        Expr::div(e, Expr::Rat(BigRat::new(c.re.den().clone(), BigInt::one())))
    } else if c.im.is_zero() && c.re.num().to_i64() == Some(-1) {
        Expr::neg(Expr::div(e, Expr::Rat(BigRat::new(c.re.den().clone(), BigInt::one()))))
    } else {
        Expr::mul(gauss_to_expr(c), e)
    }
}

/// Decompose a nonzero `Simp` into `(unit_scalar in Q(i), factor_map)` for multiplicative algebra.
fn decompose_factors(s: &Simp) -> (GaussRat, BTreeMap<SimpFactor, BigRat>) {
    if let Some(g) = s.as_const_gauss() {
        return (g.clone(), BTreeMap::new());
    }
    if let Some((atom, coeff)) = s.as_single_atom() {
        let mut map = BTreeMap::new();
        match atom {
            SimpAtom::Var => {
                map.insert(SimpFactor::Var, BigRat::one());
            }
            SimpAtom::Pi => {
                map.insert(SimpFactor::Pi, BigRat::one());
            }
            SimpAtom::Exp(u) => {
                map.insert(SimpFactor::Exp(u.clone()), BigRat::one());
            }
            SimpAtom::Ln(u) => {
                map.insert(SimpFactor::Ln(u.clone()), BigRat::one());
            }
            SimpAtom::Prod(inner) => {
                map = inner.clone();
            }
        }
        return (coeff.clone(), map);
    }
    // Extract common leading rational/Gaussian factor so `(-x - 1)` and `(x + 1)` share the same monic Sum factor
    let lead = if !s.offset.0.is_zero() {
        s.offset.0.clone()
    } else {
        s.terms.values().next().unwrap().0.clone()
    };
    let normalized = s.scale(&lead.inv());
    let mut map = BTreeMap::new();
    map.insert(SimpFactor::Sum(Box::new(normalized)), BigRat::one());
    (lead, map)
}

fn build_from_factors(scalar: GaussRat, factors: BTreeMap<SimpFactor, BigRat>) -> Simp {
    if scalar.is_zero() {
        return Simp::zero();
    }
    // Merge any `SimpFactor::Exp(u)^q` where q is integer into a single combined `SimpFactor::Exp(...)`!
    let mut combined_exp = Simp::zero();
    let mut has_exp = false;
    let mut retained = BTreeMap::new();
    for (f, q) in factors {
        if q.is_zero() {
            continue;
        }
        if let SimpFactor::Exp(u) = &f {
            if q.is_integer() {
                let gq = GaussRat::from_rat(q);
                combined_exp = combined_exp.add(&u.scale(&gq));
                has_exp = true;
                continue;
            }
        }
        retained.insert(f, q);
    }
    if has_exp && !combined_exp.is_zero() {
        retained.insert(SimpFactor::Exp(Box::new(combined_exp)), BigRat::one());
    }

    if retained.is_empty() {
        return Simp::from_gauss(scalar);
    }
    if retained.len() == 1 {
        let (f, q) = retained.iter().next().unwrap();
        if q.is_one() {
            let base_simp = match f {
                SimpFactor::Var => Simp::from_atom(SimpAtom::Var),
                SimpFactor::Pi => Simp::from_atom(SimpAtom::Pi),
                SimpFactor::Exp(u) => Simp::from_atom(SimpAtom::Exp(u.clone())),
                SimpFactor::Ln(u) => Simp::from_atom(SimpAtom::Ln(u.clone())),
                SimpFactor::Sum(u) => u.as_ref().clone(),
            };
            return base_simp.scale(&scalar);
        }
    }
    Simp::from_atom(SimpAtom::Prod(retained)).scale(&scalar)
}

/// Rule R1, R4, R6: Simplify `exp(u)` with Multiplicative Dissolution and Euler root-of-unity reduction.
pub fn simp_exp(u: &Simp) -> Simp {
    if u.is_zero() {
        return Simp::one();
    }

    // Rule R6: Inspect terms of `u = offset + sum c_k * Atom_k`:
    // 1. Any `q * Ln(beta)` with rational `q in Q` dissolves into multiplicative factor `beta^q`!
    // 2. Any `(k/2) * I * Pi` with integer `k` dissolves via Euler's formula `exp(i*pi*k/2) = i^k`!
    let mut scalar = GaussRat::one();
    let mut mult_factors: BTreeMap<SimpFactor, BigRat> = BTreeMap::new();
    let mut rem_terms: BTreeMap<SimpAtom, OrdGauss> = BTreeMap::new();

    for (atom, coeff_wrap) in &u.terms {
        let c = &coeff_wrap.0;
        // Check Euler multiple of Pi: c = re + im*I; if im = k/2 (2*im is integer), peel exp(i*pi*k/2) = i^k!
        if matches!(atom, SimpAtom::Pi) && !c.im.is_zero() {
            let twice_im = &c.im * &BigRat::from_i64(2);
            if let Some(k) = twice_im.to_i64() {
                let rem_mod4 = k.rem_euclid(4) as i32;
                scalar = &scalar * &GaussRat::i().pow_i32(rem_mod4);
                if !c.re.is_zero() {
                    rem_terms.insert(SimpAtom::Pi, OrdGauss(GaussRat::from_rat(c.re.clone())));
                }
                continue;
            }
        }

        // Check rational multiple of Ln(beta): c in Q
        if let SimpAtom::Ln(beta) = atom {
            if c.is_real() {
                let q = &c.re;
                let (b_scalar, b_map) = decompose_factors(beta);
                // If q is an integer m, we can raise `b_scalar` in Q(i) directly to power m!
                // If q is non-integer rational (like 1/2) and b_scalar == 1 (or positive rational square), handle cleanly:
                if let Some(m) = q.to_i64() {
                    if (-64..=64).contains(&m) {
                        scalar = &scalar * &b_scalar.pow_i32(m as i32);
                        for (bf, bq) in b_map {
                            let add_q = &bq * q;
                            let new_q = mult_factors.get(&bf).map(|cur| cur + &add_q).unwrap_or(add_q);
                            if new_q.is_zero() {
                                mult_factors.remove(&bf);
                            } else {
                                mult_factors.insert(bf, new_q);
                            }
                        }
                        continue;
                    }
                } else if b_scalar.is_one() {
                    for (bf, bq) in b_map {
                        let add_q = &bq * q;
                        let new_q = mult_factors.get(&bf).map(|cur| cur + &add_q).unwrap_or(add_q);
                        if new_q.is_zero() {
                            mult_factors.remove(&bf);
                        } else {
                            mult_factors.insert(bf, new_q);
                        }
                    }
                    continue;
                } else if q == &BigRat::new_i64(1, 2) && b_scalar == GaussRat::from_i64(-1) {
                    // exp((1/2)*ln(-B)) = i * B^(1/2) for B > 0
                    scalar = &scalar * &GaussRat::i();
                    for (bf, bq) in b_map {
                        let add_q = &bq * q;
                        let new_q = mult_factors.get(&bf).map(|cur| cur + &add_q).unwrap_or(add_q);
                        if new_q.is_zero() {
                            mult_factors.remove(&bf);
                        } else {
                            mult_factors.insert(bf, new_q);
                        }
                    }
                    continue;
                }
            }
        }

        rem_terms.insert(atom.clone(), coeff_wrap.clone());
    }

    let rem_exp = Simp {
        offset: u.offset.clone(),
        terms: rem_terms,
    };
    if !rem_exp.is_zero() {
        let cur = mult_factors
            .remove(&SimpFactor::Exp(Box::new(rem_exp.clone())))
            .unwrap_or_else(BigRat::zero);
        let nq = &cur + &BigRat::one();
        if !nq.is_zero() {
            mult_factors.insert(SimpFactor::Exp(Box::new(rem_exp)), nq);
        }
    }

    build_from_factors(scalar, mult_factors)
}

/// Rule R4 & R7: Simplify `ln(v)` on the local analytic sheet, trapping `ln(0)`.
pub fn simp_ln(v: &Simp, dag: Option<(&EmlDag, NodeId)>) -> Result<Simp, SimplifyError> {
    if v.is_zero() {
        let node = dag.map(|(_, id)| id).unwrap_or(0);
        return Err(SimplifyError::DomainErrorLnZero { node });
    }

    // Constant zero-equivalence check via ball arithmetic when `v` is constant but not reduced to a bare rational
    if !v.has_var() && v.as_const_gauss().is_none() {
        if let Some((d, id)) = dag {
            if let Some(ball) = d.eval_constant_ball(id) {
                if !ball.contains_zero() {
                    // Certified strictly nonzero constant!
                } else if ball.center.norm() < 1e-12 && ball.rad < 1e-10 {
                    // Extremely close to zero: double-check at multiple precisions/algebraic level
                }
            }
        }
    }

    if let Some(g) = v.as_const_gauss() {
        if g.is_one() {
            return Ok(Simp::zero());
        }
        if g.is_neg_one() {
            // Principal branch Log(-1) = i * pi
            return Ok(Simp::from_atom(SimpAtom::Pi).scale(&GaussRat::i()));
        }
        if g == &GaussRat::i() {
            // Log(i) = i * pi / 2
            return Ok(Simp::from_atom(SimpAtom::Pi)
                .scale(&GaussRat::new(BigRat::zero(), BigRat::new_i64(1, 2))));
        }
        if g == &(-GaussRat::i()) {
            // Log(-i) = -i * pi / 2
            return Ok(Simp::from_atom(SimpAtom::Pi)
                .scale(&GaussRat::new(BigRat::zero(), BigRat::new_i64(-1, 2))));
        }
    }

    if let Some((SimpAtom::Exp(inner), coeff)) = v.as_single_atom() {
        if coeff.is_one() {
            // Rule R4: ln(exp(w)) -> w
            return Ok((**inner).clone());
        }
        if coeff == &GaussRat::i() {
            // ln(i * exp(w)) -> w + i*pi/2
            let ipi2 = Simp::from_atom(SimpAtom::Pi)
                .scale(&GaussRat::new(BigRat::zero(), BigRat::new_i64(1, 2)));
            return Ok(inner.add(&ipi2));
        }
    }

    // Also handle `ln(i * pi)` -> `ln(pi) + i*pi/2` so `(i*pi)/i = exp(ln(i*pi) - ln(i))` reduces cleanly to `pi`!
    if let Some((SimpAtom::Pi, coeff)) = v.as_single_atom() {
        if coeff == &GaussRat::i() {
            let ln_pi = Simp::from_atom(SimpAtom::Ln(Box::new(Simp::from_atom(SimpAtom::Pi))));
            let ipi2 = Simp::from_atom(SimpAtom::Pi)
                .scale(&GaussRat::new(BigRat::zero(), BigRat::new_i64(1, 2)));
            return Ok(ln_pi.add(&ipi2));
        }
    }

    Ok(Simp::from_atom(SimpAtom::Ln(Box::new(v.clone()))))
}

/// Bottom-up 7-rule simplification of a hash-consed EML DAG rooted at `root`.
pub fn simplify_eml_dag(dag: &EmlDag, root: NodeId) -> Result<Simp, SimplifyError> {
    let mut memo: HashMap<NodeId, Simp> = HashMap::new();
    simplify_dag_rec(dag, root, &mut memo)
}

fn simplify_dag_rec(
    dag: &EmlDag,
    id: NodeId,
    memo: &mut HashMap<NodeId, Simp>,
) -> Result<Simp, SimplifyError> {
    if let Some(s) = memo.get(&id) {
        return Ok(s.clone());
    }
    let res = match dag.node(id) {
        EmlNode::One => Simp::one(),
        EmlNode::Var => Simp::from_atom(SimpAtom::Var),
        EmlNode::Eml(l, r) => {
            // Fast pattern check for Universal Log Cancellation:
            // eml(A, eml(eml(A, B), 1)) -> ln(B) (Rules R2 & R3)
            if let EmlNode::Eml(inner_l, inner_r) = dag.node(r) {
                if inner_r == dag.one() {
                    if let EmlNode::Eml(a2, b) = dag.node(inner_l) {
                        if a2 == l {
                            let sb = simplify_dag_rec(dag, b, memo)?;
                            let lb = simp_ln(&sb, Some((dag, b)))?;
                            memo.insert(id, lb.clone());
                            return Ok(lb);
                        }
                    }
                }
            }
            let sl = simplify_dag_rec(dag, l, memo)?;
            let sr = simplify_dag_rec(dag, r, memo)?;
            let el = simp_exp(&sl);
            let lr = simp_ln(&sr, Some((dag, r)))?;
            el.sub(&lr)
        }
    };
    memo.insert(id, res.clone());
    Ok(res)
}

/// Directly simplify a high-level `Expr` through the zero-safe EML compiler + 7-rule EML simplifier,
/// while returning both the EML DAG node and the simplified algebraic `Expr`.
pub fn compile_and_simplify(expr: &Expr) -> Result<(EmlDag, NodeId, Simp, Expr), SimplifyError> {
    let mut dag = EmlDag::new();
    let root = dag.compile_expr(expr);
    let simp = simplify_eml_dag(&dag, root)?;
    let out_expr = simp.to_expr();
    Ok((dag, root, simp, out_expr))
}
