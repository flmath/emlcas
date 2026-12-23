use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};
use crate::ast::Expr;
use crate::num::GaussRat;

/// Identifier of a variable in the recursive polynomial ring `Q(i)[v_0, v_1, ..., v_{m-1}]`.
/// Variables are strictly ordered: constant symbols < main variable `x` < tower extensions `theta_1 < ... < theta_n`.
pub type VarId = usize;

#[derive(Clone, Debug)]
pub enum VarKind {
    /// Algebraically independent constant parameter (D(c) = 0), e.g., `e`, `pi`, `exp(e)`.
    ConstParam { name: String, expr: Expr },
    /// Integration variable `x` (D(x) = 1).
    MainVar,
    /// Logarithmic extension `theta = ln(arg)` with `D(theta) = deriv = D(arg)/arg`.
    Log { arg: RecRat, deriv: RecRat, expr: Expr },
    /// Exponential extension `theta = exp(arg)` with `D(theta) = arg_deriv * theta`.
    Exp { arg: RecRat, arg_deriv: RecRat, expr: Expr },
}

#[derive(Clone, Debug, Default)]
pub struct TowerEnv {
    pub vars: Vec<VarKind>,
}

impl TowerEnv {
    pub fn new() -> Self {
        Self { vars: Vec::new() }
    }

    pub fn add_var(&mut self, kind: VarKind) -> VarId {
        let id = self.vars.len();
        self.vars.push(kind);
        id
    }

    pub fn is_const_var(&self, v: VarId) -> bool {
        matches!(self.vars[v], VarKind::ConstParam { .. })
    }

    pub fn var_expr(&self, v: VarId) -> Expr {
        match &self.vars[v] {
            VarKind::ConstParam { expr, .. } => expr.clone(),
            VarKind::MainVar => Expr::Var,
            VarKind::Log { expr, .. } => expr.clone(),
            VarKind::Exp { expr, .. } => expr.clone(),
        }
    }
}

/// Canonical recursive multivariate polynomial over `Q(i)`.
/// Invariant:
/// - `Const(g)` for degree 0
/// - `Poly { var, coeffs }` has `coeffs.len() >= 2`, `coeffs.last().unwrap() != 0`,
///   and every coefficient in `coeffs` uses only variables `< var`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RecPoly {
    Const(GaussRat),
    Poly { var: VarId, coeffs: Vec<RecPoly> },
}

impl RecPoly {
    pub fn zero() -> Self {
        RecPoly::Const(GaussRat::zero())
    }

    pub fn one() -> Self {
        RecPoly::Const(GaussRat::one())
    }

    pub fn from_gauss(g: GaussRat) -> Self {
        RecPoly::Const(g)
    }

    pub fn from_i64(n: i64) -> Self {
        RecPoly::Const(GaussRat::from_i64(n))
    }

    pub fn var(v: VarId) -> Self {
        RecPoly::Poly {
            var: v,
            coeffs: vec![RecPoly::zero(), RecPoly::one()],
        }
    }

    pub fn from_coeffs(var: VarId, mut coeffs: Vec<RecPoly>) -> Self {
        while coeffs.last().map(|c| c.is_zero()).unwrap_or(false) {
            coeffs.pop();
        }
        if coeffs.is_empty() {
            RecPoly::zero()
        } else if coeffs.len() == 1 {
            coeffs.pop().unwrap()
        } else {
            RecPoly::Poly { var, coeffs }
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, RecPoly::Const(g) if g.is_zero())
    }

    pub fn is_one(&self) -> bool {
        matches!(self, RecPoly::Const(g) if g.is_one())
    }

    pub fn as_const(&self) -> Option<&GaussRat> {
        if let RecPoly::Const(g) = self {
            Some(g)
        } else {
            None
        }
    }

    pub fn top_var(&self) -> Option<VarId> {
        match self {
            RecPoly::Const(_) => None,
            RecPoly::Poly { var, .. } => Some(*var),
        }
    }

    /// True if all variables appearing in `self` are constant parameters (`D(v) = 0`).
    pub fn is_constant_in_env(&self, env: &TowerEnv) -> bool {
        match self {
            RecPoly::Const(_) => true,
            RecPoly::Poly { var, coeffs } => {
                env.is_const_var(*var) && coeffs.iter().all(|c| c.is_constant_in_env(env))
            }
        }
    }

    pub fn deg_in(&self, target: VarId) -> usize {
        match self {
            RecPoly::Const(_) => 0,
            RecPoly::Poly { var, coeffs } => match (*var).cmp(&target) {
                Ordering::Less => 0,
                Ordering::Equal => coeffs.len() - 1,
                Ordering::Greater => coeffs.iter().map(|c| c.deg_in(target)).max().unwrap_or(0),
            },
        }
    }

    /// Return coefficient of `target^k` as a `RecPoly` (works even when `target` is below `top_var`).
    pub fn coeff_in(&self, target: VarId, k: usize) -> RecPoly {
        match self {
            RecPoly::Const(_) => {
                if k == 0 { self.clone() } else { RecPoly::zero() }
            }
            RecPoly::Poly { var, coeffs } => match (*var).cmp(&target) {
                Ordering::Less => {
                    if k == 0 { self.clone() } else { RecPoly::zero() }
                }
                Ordering::Equal => coeffs.get(k).cloned().unwrap_or_else(RecPoly::zero),
                Ordering::Greater => {
                    let mapped: Vec<RecPoly> = coeffs.iter().map(|c| c.coeff_in(target, k)).collect();
                    RecPoly::from_coeffs(*var, mapped)
                }
            },
        }
    }

    /// Leading numeric `GaussRat` scalar (recursively taking leading coefficient down to `Q(i)`).
    pub fn leading_gauss(&self) -> GaussRat {
        match self {
            RecPoly::Const(g) => g.clone(),
            RecPoly::Poly { coeffs, .. } => coeffs.last().unwrap().leading_gauss(),
        }
    }

    pub fn scale_gauss(&self, g: &GaussRat) -> Self {
        if g.is_zero() || self.is_zero() {
            return RecPoly::zero();
        }
        if g.is_one() {
            return self.clone();
        }
        match self {
            RecPoly::Const(c) => RecPoly::Const(c * g),
            RecPoly::Poly { var, coeffs } => RecPoly::from_coeffs(
                *var,
                coeffs.iter().map(|c| c.scale_gauss(g)).collect(),
            ),
        }
    }

    /// Normalize so `leading_gauss() == 1` (if non-zero), returning `(unit, normalized)`.
    pub fn unit_normalize(&self) -> (GaussRat, RecPoly) {
        if self.is_zero() {
            return (GaussRat::one(), RecPoly::zero());
        }
        let lg = self.leading_gauss();
        if lg.is_one() {
            (GaussRat::one(), self.clone())
        } else {
            (lg.clone(), self.scale_gauss(&lg.inv()))
        }
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = RecPoly::one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = &acc * &base;
            }
            exp >>= 1;
            if exp > 0 {
                base = &base * &base;
            }
        }
        acc
    }

    /// Exact polynomial division `self / rhs` in `Q(i)[vars]`, returning `Some(q)` iff `rhs` divides `self` exactly.
    pub fn exact_div(&self, rhs: &Self) -> Option<RecPoly> {
        if rhs.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(RecPoly::zero());
        }
        if let RecPoly::Const(g) = rhs {
            return Some(self.scale_gauss(&g.inv()));
        }
        match (self, rhs) {
            (_, RecPoly::Const(_)) => unreachable!(),
            (RecPoly::Const(_), RecPoly::Poly { .. }) => None,
            (
                RecPoly::Poly { var: va, coeffs: ca },
                RecPoly::Poly { var: vb, coeffs: cb },
            ) => match va.cmp(vb) {
                Ordering::Less => None,
                Ordering::Greater => {
                    let mut q_coeffs = Vec::with_capacity(ca.len());
                    for c in ca {
                        q_coeffs.push(c.exact_div(rhs)?);
                    }
                    Some(RecPoly::from_coeffs(*va, q_coeffs))
                }
                Ordering::Equal => {
                    if ca.len() < cb.len() {
                        return None;
                    }
                    let deg_b = cb.len() - 1;
                    let lb = &cb[deg_b];
                    let mut rem = ca.clone();
                    let q_len = ca.len() - deg_b;
                    let mut q = vec![RecPoly::zero(); q_len];
                    for k in (0..q_len).rev() {
                        let top = &rem[k + deg_b];
                        if top.is_zero() {
                            continue;
                        }
                        let qk = top.exact_div(lb)?;
                        for j in 0..=deg_b {
                            rem[k + j] = &rem[k + j] - &(&qk * &cb[j]);
                        }
                        q[k] = qk;
                    }
                    if rem.iter().all(|r| r.is_zero()) {
                        Some(RecPoly::from_coeffs(*va, q))
                    } else {
                        None
                    }
                }
            },
        }
    }

    /// Pseudo-remainder of `a` divided by `b` in shared top variable `var`:
    /// `lc(b)^delta * a = q * b + r` with `deg_var(r) < deg_var(b)`.
    fn pseudo_rem_same_var(ca: &[RecPoly], cb: &[RecPoly], var: VarId) -> (RecPoly, usize) {
        let deg_a = ca.len() - 1;
        let deg_b = cb.len() - 1;
        assert!(deg_a >= deg_b && deg_b >= 1);
        let lb = &cb[deg_b];
        let mut rem = ca.to_vec();
        let mut steps = 0usize;
        for k in (deg_b..=deg_a).rev() {
            let rk = rem[k].clone();
            if rk.is_zero() {
                continue;
            }
            steps += 1;
            for i in 0..k {
                rem[i] = &rem[i] * lb;
            }
            for j in 0..deg_b {
                let idx = k - deg_b + j;
                rem[idx] = &rem[idx] - &(&rk * &cb[j]);
            }
            rem[k] = RecPoly::zero();
        }
        (RecPoly::from_coeffs(var, rem), steps)
    }

    /// Multivariate polynomial GCD over `Q(i)[vars]` via Collins-Brown Subresultant PRS!
    pub fn gcd(a: &Self, b: &Self) -> RecPoly {
        if a.is_zero() {
            return b.unit_normalize().1;
        }
        if b.is_zero() {
            return a.unit_normalize().1;
        }
        if a.as_const().is_some() || b.as_const().is_some() {
            return RecPoly::one();
        }
        if a == b {
            return a.unit_normalize().1;
        }

        let va = a.top_var().unwrap();
        let vb = b.top_var().unwrap();
        match va.cmp(&vb) {
            Ordering::Greater => {
                let cont_a = a.content_in_top();
                Self::gcd(&cont_a, b)
            }
            Ordering::Less => {
                let cont_b = b.content_in_top();
                Self::gcd(a, &cont_b)
            }
            Ordering::Equal => {
                let var = va;
                let (cont_a, prim_a) = a.content_and_prim_in_top();
                let (cont_b, prim_b) = b.content_and_prim_in_top();
                let cont_g = Self::gcd(&cont_a, &cont_b);

                let (mut f, mut g) = if prim_a.deg_in(var) >= prim_b.deg_in(var) {
                    (prim_a, prim_b)
                } else {
                    (prim_b, prim_a)
                };

                // Subresultant PRS loop
                let mut g_prev = RecPoly::one();
                let mut h_prev = RecPoly::one();

                while !g.is_zero() && g.top_var() == Some(var) {
                    let df = f.deg_in(var);
                    let dg = g.deg_in(var);
                    let delta = df - dg;
                    let cf = match &f {
                        RecPoly::Poly { coeffs, .. } => coeffs,
                        _ => unreachable!(),
                    };
                    let cg = match &g {
                        RecPoly::Poly { coeffs, .. } => coeffs,
                        _ => unreachable!(),
                    };
                    let lg = cg.last().unwrap().clone();
                    let (mut r, steps) = Self::pseudo_rem_same_var(cf, cg, var);
                    if r.is_zero() {
                        let (_, prim_g) = g.content_and_prim_in_top();
                        return (&cont_g * &prim_g).unit_normalize().1;
                    }
                    // If pseudo-division skipped zero terms (`steps < delta + 1`), multiply by `lg^(delta + 1 - steps)`
                    // so exact Collins subresultant divisor `g_prev * h_prev^delta` holds; or simpler and 100% immune
                    // to sparse-step mismatch: if exact_div by `g_prev * h_prev^delta` succeeds after padding, use it,
                    // otherwise take `primitive_part_in_top(r)`! (Note: primitive_part_in_top removes ALL content cleanly!)
                    let expected_steps = delta + 1;
                    if steps == expected_steps {
                        let denom = &g_prev * &h_prev.pow_u32(delta as u32);
                        if let Some(q) = r.exact_div(&denom) {
                            r = q;
                        } else {
                            r = r.content_and_prim_in_top().1;
                        }
                    } else {
                        r = r.content_and_prim_in_top().1;
                    }

                    f = g;
                    g = r;
                    if g.top_var() != Some(var) {
                        // Coprime in `var`!
                        return cont_g.unit_normalize().1;
                    }
                    if delta == 0 {
                        // h stays h_prev
                    } else if delta == 1 {
                        h_prev = lg.clone();
                    } else {
                        let num = lg.pow_u32(delta as u32);
                        let den = h_prev.pow_u32((delta - 1) as u32);
                        h_prev = num.exact_div(&den).unwrap_or_else(|| lg.clone());
                    }
                    g_prev = lg;
                }

                let (_, prim_f) = f.content_and_prim_in_top();
                (&cont_g * &prim_f).unit_normalize().1
            }
        }
    }

    fn content_in_top(&self) -> RecPoly {
        match self {
            RecPoly::Const(_) => RecPoly::one(),
            RecPoly::Poly { coeffs, .. } => {
                let mut g = RecPoly::zero();
                for c in coeffs {
                    if !c.is_zero() {
                        g = Self::gcd(&g, c);
                        if g.as_const().is_some() {
                            return RecPoly::one();
                        }
                    }
                }
                g
            }
        }
    }

    pub fn content_and_prim_in_top(&self) -> (RecPoly, RecPoly) {
        if self.as_const().is_some() {
            return (self.clone(), RecPoly::one());
        }
        let cont = self.content_in_top();
        let prim = if cont.is_one() {
            self.unit_normalize().1
        } else {
            self.exact_div(&cont).unwrap().unit_normalize().1
        };
        (cont, prim)
    }

    /// Exact total differential `D(self)` in the differential field `K_n`.
    pub fn deriv(&self, env: &TowerEnv) -> RecRat {
        match self {
            RecPoly::Const(_) => RecRat::zero(),
            RecPoly::Poly { var, coeffs } => {
                let v = *var;
                let dv: RecRat = match &env.vars[v] {
                    VarKind::ConstParam { .. } => RecRat::zero(),
                    VarKind::MainVar => RecRat::one(),
                    VarKind::Log { deriv, .. } => deriv.clone(),
                    VarKind::Exp { arg_deriv, .. } => {
                        arg_deriv * &RecRat::from_poly(RecPoly::var(v))
                    }
                };
                let x_poly = RecRat::from_poly(RecPoly::var(v));
                let mut acc = RecRat::zero();
                let mut x_pow = RecRat::one();
                for (i, c) in coeffs.iter().enumerate() {
                    let dc = c.deriv(env);
                    if !dc.is_zero() {
                        acc = &acc + &(&dc * &x_pow);
                    }
                    if i >= 1 && !dv.is_zero() && !c.is_zero() {
                        let ic = RecRat::from_poly(c.scale_gauss(&GaussRat::from_i64(i as i64)));
                        let x_prev = if i == 1 {
                            RecRat::one()
                        } else {
                            RecRat::from_poly(RecPoly::var(v).pow_u32((i - 1) as u32))
                        };
                        acc = &acc + &(&(&ic * &x_prev) * &dv);
                    }
                    if i + 1 < coeffs.len() {
                        x_pow = &x_pow * &x_poly;
                    }
                }
                acc
            }
        }
    }

    pub fn to_expr(&self, env: &TowerEnv) -> Expr {
        match self {
            RecPoly::Const(g) => {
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
            RecPoly::Poly { var, coeffs } => {
                let ve = env.var_expr(*var);
                let mut sum = Expr::zero();
                for (deg, c) in coeffs.iter().enumerate().rev() {
                    if c.is_zero() {
                        continue;
                    }
                    let ce = c.to_expr(env);
                    let mon = if deg == 0 {
                        ce
                    } else if deg == 1 {
                        Expr::mul(ce, ve.clone())
                    } else {
                        Expr::mul(ce, Expr::pow(ve.clone(), Expr::int(deg as i64)))
                    };
                    sum = Expr::add(sum, mon);
                }
                sum
            }
        }
    }
}

impl Neg for &RecPoly {
    type Output = RecPoly;
    fn neg(self) -> RecPoly {
        self.scale_gauss(&(-GaussRat::one()))
    }
}

impl Neg for RecPoly {
    type Output = RecPoly;
    fn neg(self) -> RecPoly {
        -&self
    }
}

impl Add for &RecPoly {
    type Output = RecPoly;
    fn add(self, rhs: &RecPoly) -> RecPoly {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        match (self, rhs) {
            (RecPoly::Const(a), RecPoly::Const(b)) => RecPoly::Const(a + b),
            (RecPoly::Const(_), RecPoly::Poly { var, coeffs }) => {
                let mut out = coeffs.clone();
                out[0] = &out[0] + self;
                RecPoly::from_coeffs(*var, out)
            }
            (RecPoly::Poly { var, coeffs }, RecPoly::Const(_)) => {
                let mut out = coeffs.clone();
                out[0] = &out[0] + rhs;
                RecPoly::from_coeffs(*var, out)
            }
            (
                RecPoly::Poly { var: va, coeffs: ca },
                RecPoly::Poly { var: vb, coeffs: cb },
            ) => match va.cmp(vb) {
                Ordering::Greater => {
                    let mut out = ca.clone();
                    out[0] = &out[0] + rhs;
                    RecPoly::from_coeffs(*va, out)
                }
                Ordering::Less => {
                    let mut out = cb.clone();
                    out[0] = self + &out[0];
                    RecPoly::from_coeffs(*vb, out)
                }
                Ordering::Equal => {
                    let n = ca.len().max(cb.len());
                    let mut out = Vec::with_capacity(n);
                    for i in 0..n {
                        let a = ca.get(i).cloned().unwrap_or_else(RecPoly::zero);
                        let b = cb.get(i).cloned().unwrap_or_else(RecPoly::zero);
                        out.push(&a + &b);
                    }
                    RecPoly::from_coeffs(*va, out)
                }
            },
        }
    }
}

impl Add for RecPoly {
    type Output = RecPoly;
    fn add(self, rhs: RecPoly) -> RecPoly {
        &self + &rhs
    }
}

impl Sub for &RecPoly {
    type Output = RecPoly;
    fn sub(self, rhs: &RecPoly) -> RecPoly {
        self + &(-rhs)
    }
}

impl Sub for RecPoly {
    type Output = RecPoly;
    fn sub(self, rhs: RecPoly) -> RecPoly {
        &self - &rhs
    }
}

impl Mul for &RecPoly {
    type Output = RecPoly;
    fn mul(self, rhs: &RecPoly) -> RecPoly {
        if self.is_zero() || rhs.is_zero() {
            return RecPoly::zero();
        }
        match (self, rhs) {
            (RecPoly::Const(a), _) => rhs.scale_gauss(a),
            (_, RecPoly::Const(b)) => self.scale_gauss(b),
            (
                RecPoly::Poly { var: va, coeffs: ca },
                RecPoly::Poly { var: vb, coeffs: cb },
            ) => match va.cmp(vb) {
                Ordering::Greater => RecPoly::from_coeffs(
                    *va,
                    ca.iter().map(|c| c * rhs).collect(),
                ),
                Ordering::Less => RecPoly::from_coeffs(
                    *vb,
                    cb.iter().map(|c| self * c).collect(),
                ),
                Ordering::Equal => {
                    let mut out = vec![RecPoly::zero(); ca.len() + cb.len() - 1];
                    for (i, a) in ca.iter().enumerate() {
                        if a.is_zero() {
                            continue;
                        }
                        for (j, b) in cb.iter().enumerate() {
                            if !b.is_zero() {
                                out[i + j] = &out[i + j] + &(a * b);
                            }
                        }
                    }
                    RecPoly::from_coeffs(*va, out)
                }
            },
        }
    }
}

impl Mul for RecPoly {
    type Output = RecPoly;
    fn mul(self, rhs: RecPoly) -> RecPoly {
        &self * &rhs
    }
}

/// Canonical rational function `num / den` in `K_n = Q(i)(vars)`, always GCD-reduced with `den.leading_gauss() == 1`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RecRat {
    pub num: RecPoly,
    pub den: RecPoly,
}

impl RecRat {
    pub fn zero() -> Self {
        Self { num: RecPoly::zero(), den: RecPoly::one() }
    }

    pub fn one() -> Self {
        Self { num: RecPoly::one(), den: RecPoly::one() }
    }

    pub fn from_gauss(g: GaussRat) -> Self {
        Self { num: RecPoly::from_gauss(g), den: RecPoly::one() }
    }

    pub fn from_i64(n: i64) -> Self {
        Self::from_gauss(GaussRat::from_i64(n))
    }

    pub fn from_poly(p: RecPoly) -> Self {
        Self { num: p, den: RecPoly::one() }
    }

    pub fn var(v: VarId) -> Self {
        Self::from_poly(RecPoly::var(v))
    }

    pub fn new(num: RecPoly, den: RecPoly) -> Self {
        assert!(!den.is_zero(), "RecRat division by zero");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_one() {
            return Self { num, den };
        }
        let g = RecPoly::gcd(&num, &den);
        let (n1, d1) = if g.is_one() {
            (num, den)
        } else {
            (num.exact_div(&g).unwrap(), den.exact_div(&g).unwrap())
        };
        let (u, d_norm) = d1.unit_normalize();
        let n_norm = n1.scale_gauss(&u.inv());
        Self { num: n_norm, den: d_norm }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }

    pub fn as_const_gauss(&self) -> Option<&GaussRat> {
        if self.den.is_one() {
            self.num.as_const()
        } else {
            None
        }
    }

    pub fn is_constant_in_env(&self, env: &TowerEnv) -> bool {
        self.num.is_constant_in_env(env) && self.den.is_constant_in_env(env)
    }

    pub fn top_var(&self) -> Option<VarId> {
        match (self.num.top_var(), self.den.top_var()) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }
    }

    pub fn inv(&self) -> Self {
        assert!(!self.is_zero(), "RecRat::inv on zero");
        Self::new(self.den.clone(), self.num.clone())
    }

    pub fn pow_i32(&self, exp: i32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        if exp > 0 {
            let e = exp as u32;
            Self::new(self.num.pow_u32(e), self.den.pow_u32(e))
        } else {
            let inv = self.inv();
            let e = exp.unsigned_abs();
            Self::new(inv.num.pow_u32(e), inv.den.pow_u32(e))
        }
    }

    pub fn deriv(&self, env: &TowerEnv) -> RecRat {
        if self.is_zero() {
            return Self::zero();
        }
        if self.den.is_one() {
            return self.num.deriv(env);
        }
        let dn = self.num.deriv(env);
        let dd = self.den.deriv(env);
        let d_rat = RecRat::from_poly(self.den.clone());
        let n_rat = RecRat::from_poly(self.num.clone());
        let num_part = &(&dn * &d_rat) - &(&n_rat * &dd);
        let den_sq = RecRat::from_poly(&self.den * &self.den);
        &num_part / &den_sq
    }

    pub fn to_expr(&self, env: &TowerEnv) -> Expr {
        let ne = self.num.to_expr(env);
        if self.den.is_one() {
            ne
        } else {
            Expr::div(ne, self.den.to_expr(env))
        }
    }
}

impl Neg for &RecRat {
    type Output = RecRat;
    fn neg(self) -> RecRat {
        RecRat { num: -&self.num, den: self.den.clone() }
    }
}

impl Neg for RecRat {
    type Output = RecRat;
    fn neg(self) -> RecRat {
        RecRat { num: -self.num, den: self.den }
    }
}

impl Add for &RecRat {
    type Output = RecRat;
    fn add(self, rhs: &RecRat) -> RecRat {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if self.den == rhs.den {
            return RecRat::new(&self.num + &rhs.num, self.den.clone());
        }
        let g = RecPoly::gcd(&self.den, &rhs.den);
        if g.is_one() {
            RecRat::new(&(&self.num * &rhs.den) + &(&rhs.num * &self.den), &self.den * &rhs.den)
        } else {
            let da = self.den.exact_div(&g).unwrap();
            let db = rhs.den.exact_div(&g).unwrap();
            RecRat::new(&(&self.num * &db) + &(&rhs.num * &da), &self.den * &db)
        }
    }
}

impl Add for RecRat {
    type Output = RecRat;
    fn add(self, rhs: RecRat) -> RecRat {
        &self + &rhs
    }
}

impl Sub for &RecRat {
    type Output = RecRat;
    fn sub(self, rhs: &RecRat) -> RecRat {
        self + &(-rhs)
    }
}

impl Sub for RecRat {
    type Output = RecRat;
    fn sub(self, rhs: RecRat) -> RecRat {
        &self - &rhs
    }
}

impl Mul for &RecRat {
    type Output = RecRat;
    fn mul(self, rhs: &RecRat) -> RecRat {
        if self.is_zero() || rhs.is_zero() {
            return RecRat::zero();
        }
        RecRat::new(&self.num * &rhs.num, &self.den * &rhs.den)
    }
}

impl Mul for RecRat {
    type Output = RecRat;
    fn mul(self, rhs: RecRat) -> RecRat {
        &self * &rhs
    }
}

impl Div for &RecRat {
    type Output = RecRat;
    fn div(self, rhs: &RecRat) -> RecRat {
        assert!(!rhs.is_zero(), "RecRat division by zero");
        RecRat::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }
}

impl Div for RecRat {
    type Output = RecRat;
    fn div(self, rhs: RecRat) -> RecRat {
        &self / &rhs
    }
}

/// Univariate polynomial `F[t]` over the exact subfield `F = RecRat` (with variables `< t`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniPoly {
    pub coeffs: Vec<RecRat>, // little-endian: coeffs[k] * t^k, trailing zeros trimmed
}

impl UniPoly {
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { coeffs: vec![RecRat::one()] }
    }

    pub fn from_const(c: RecRat) -> Self {
        if c.is_zero() { Self::zero() } else { Self { coeffs: vec![c] } }
    }

    pub fn from_coeffs(mut coeffs: Vec<RecRat>) -> Self {
        while coeffs.last().map(|c| c.is_zero()).unwrap_or(false) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub fn t() -> Self {
        Self { coeffs: vec![RecRat::zero(), RecRat::one()] }
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub fn deg(&self) -> Option<usize> {
        if self.coeffs.is_empty() { None } else { Some(self.coeffs.len() - 1) }
    }

    pub fn lead(&self) -> RecRat {
        self.coeffs.last().cloned().unwrap_or_else(RecRat::zero)
    }

    pub fn coeff(&self, k: usize) -> RecRat {
        self.coeffs.get(k).cloned().unwrap_or_else(RecRat::zero)
    }

    pub fn make_monic(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let inv = self.lead().inv();
        self.scale(&inv)
    }

    pub fn scale(&self, c: &RecRat) -> Self {
        if c.is_zero() || self.is_zero() {
            return Self::zero();
        }
        Self::from_coeffs(self.coeffs.iter().map(|x| x * c).collect())
    }

    /// Lift a `RecPoly` whose variables are `<= var` into `F[var]` where `F = K_{< var}`.
    pub fn from_rec_poly(p: &RecPoly, var: VarId) -> Self {
        match p {
            RecPoly::Const(_) => Self::from_const(RecRat::from_poly(p.clone())),
            RecPoly::Poly { var: vp, coeffs } => match (*vp).cmp(&var) {
                Ordering::Less => Self::from_const(RecRat::from_poly(p.clone())),
                Ordering::Equal => Self::from_coeffs(
                    coeffs.iter().map(|c| RecRat::from_poly(c.clone())).collect(),
                ),
                Ordering::Greater => panic!("from_rec_poly called with var below p.top_var()"),
            },
        }
    }

    /// View any `r in K_k = F(var)` as `(num_in_F[var], monic_den_in_F[var])`.
    pub fn split_rat(r: &RecRat, var: VarId) -> (UniPoly, UniPoly) {
        let num_u = Self::from_rec_poly(&r.num, var);
        let den_u = Self::from_rec_poly(&r.den, var);
        let lc_inv = den_u.lead().inv();
        (num_u.scale(&lc_inv), den_u.scale(&lc_inv))
    }

    /// Convert `UniPoly` in `var` back into a `RecRat` in `K_k`.
    pub fn to_rec_rat(&self, var: VarId) -> RecRat {
        let t = RecRat::var(var);
        let mut acc = RecRat::zero();
        for c in self.coeffs.iter().rev() {
            acc = &(&acc * &t) + c;
        }
        acc
    }

    pub fn eval_at(&self, val: &RecRat) -> RecRat {
        let mut acc = RecRat::zero();
        for c in self.coeffs.iter().rev() {
            acc = &(&acc * val) + c;
        }
        acc
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(&self.coeff(i) + &rhs.coeff(i));
        }
        Self::from_coeffs(out)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(&self.coeff(i) - &rhs.coeff(i));
        }
        Self::from_coeffs(out)
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![RecRat::zero(); self.coeffs.len() + rhs.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, b) in rhs.coeffs.iter().enumerate() {
                if !b.is_zero() {
                    out[i + j] = &out[i + j] + &(a * b);
                }
            }
        }
        Self::from_coeffs(out)
    }

    pub fn div_rem(&self, rhs: &Self) -> (UniPoly, UniPoly) {
        assert!(!rhs.is_zero(), "UniPoly division by zero");
        let Some(db) = rhs.deg() else { unreachable!() };
        let Some(da) = self.deg() else {
            return (Self::zero(), Self::zero());
        };
        if da < db {
            return (Self::zero(), self.clone());
        }
        let inv_lb = rhs.lead().inv();
        let mut rem = self.coeffs.clone();
        let mut q = vec![RecRat::zero(); da - db + 1];
        for k in (0..=(da - db)).rev() {
            let top = rem[k + db].clone();
            if top.is_zero() {
                continue;
            }
            let qk = &top * &inv_lb;
            for j in 0..=db {
                rem[k + j] = &rem[k + j] - &(&qk * &rhs.coeffs[j]);
            }
            q[k] = qk;
        }
        (Self::from_coeffs(q), Self::from_coeffs(rem))
    }

    pub fn gcd(&self, rhs: &Self) -> UniPoly {
        let mut a = self.clone();
        let mut b = rhs.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b);
            a = b;
            b = r;
        }
        a.make_monic()
    }

    /// Extended Euclidean Algorithm: returns `(g, s, t)` with `g` monic and `s*self + t*rhs = g`.
    pub fn ext_gcd(&self, rhs: &Self) -> (UniPoly, UniPoly, UniPoly) {
        let mut r0 = self.clone();
        let mut r1 = rhs.clone();
        let mut s0 = Self::one();
        let mut s1 = Self::zero();
        let mut t0 = Self::zero();
        let mut t1 = Self::one();
        while !r1.is_zero() {
            let (q, r) = r0.div_rem(&r1);
            r0 = r1;
            r1 = r;
            let s_next = s0.sub(&q.mul(&s1));
            s0 = s1;
            s1 = s_next;
            let t_next = t0.sub(&q.mul(&t1));
            t0 = t1;
            t1 = t_next;
        }
        if r0.is_zero() {
            (r0, s0, t0)
        } else {
            let inv = r0.lead().inv();
            (r0.scale(&inv), s0.scale(&inv), t0.scale(&inv))
        }
    }

    /// Partial derivative dP/dt with respect to `t` alone (treating F coefficients as constants).
    pub fn partial_deriv(&self) -> UniPoly {
        if self.coeffs.len() <= 1 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (i, c) in self.coeffs.iter().enumerate().skip(1) {
            out.push(c * &RecRat::from_i64(i as i64));
        }
        Self::from_coeffs(out)
    }

    /// Total differential `D(P(var))` as a `UniPoly` in `var` (exact whenever `D(var)` is a polynomial in `var`,
    /// which holds for ALL base, logarithmic, and exponential extensions!).
    pub fn total_deriv(&self, env: &TowerEnv, var: VarId) -> UniPoly {
        let d_var_poly = match &env.vars[var] {
            VarKind::ConstParam { .. } => UniPoly::zero(),
            VarKind::MainVar => UniPoly::one(),
            VarKind::Log { deriv, .. } => UniPoly::from_const(deriv.clone()),
            VarKind::Exp { arg_deriv, .. } => {
                UniPoly::from_coeffs(vec![RecRat::zero(), arg_deriv.clone()])
            }
        };
        let mut coeff_derivs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeff_derivs.push(c.deriv(env));
        }
        let part1 = Self::from_coeffs(coeff_derivs);
        let part2 = self.partial_deriv().mul(&d_var_poly);
        part1.add(&part2)
    }

    /// Yun's Squarefree Factorization in characteristic 0:
    /// For monic `self`, returns `[(B_1, 1), (B_2, 2), ..., (B_m, m)]` with `self = prod_k B_k^k`.
    pub fn squarefree_yun(&self) -> Vec<(UniPoly, usize)> {
        let f = self.make_monic();
        if f.deg().unwrap_or(0) == 0 {
            return Vec::new();
        }
        let fp = f.partial_deriv();
        let u = f.gcd(&fp);
        if u.deg().unwrap_or(0) == 0 {
            return vec![(f, 1)];
        }
        let mut v = f.div_rem(&u).0;
        let mut w = fp.div_rem(&u).0;
        let mut out = Vec::new();
        let mut i = 1usize;
        while v.deg().unwrap_or(0) > 0 {
            let h = w.sub(&v.partial_deriv());
            let g = v.gcd(&h);
            if g.deg().unwrap_or(0) > 0 {
                out.push((g.clone(), i));
            }
            v = v.div_rem(&g).0;
            w = h.div_rem(&g).0;
            i += 1;
        }
        out
    }

    /// Compute the univariate resultant `Res_t(P(t), Q(t)) in F` via Euclidean resultant formula.
    pub fn resultant(p: &UniPoly, q: &UniPoly) -> RecRat {
        if p.is_zero() || q.is_zero() {
            return RecRat::zero();
        }
        let dp = p.deg().unwrap();
        let dq = q.deg().unwrap();
        if dp == 0 && dq == 0 {
            return RecRat::one();
        }
        if dp == 0 {
            return p.lead().pow_i32(dq as i32);
        }
        if dq == 0 {
            return q.lead().pow_i32(dp as i32);
        }
        let mut a = p.clone();
        let mut b = q.clone();
        let mut res = RecRat::one();
        while let Some(db) = b.deg() {
            let da = a.deg().unwrap();
            if db == 0 {
                res = &res * &b.lead().pow_i32(da as i32);
                return res;
            }
            let (_, r) = a.div_rem(&b);
            if (da & 1 == 1) && (db & 1 == 1) {
                res = -&res;
            }
            if r.is_zero() {
                return RecRat::zero();
            }
            let dr = r.deg().unwrap();
            let lb = b.lead();
            res = &res * &lb.pow_i32((da - dr) as i32);
            a = b;
            b = r;
        }
        RecRat::zero()
    }
}
