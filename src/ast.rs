use std::fmt;
use crate::num::{BigInt, BigRat, Complex64, GaussRat};

/// Deterministic wrapper around `GaussRat` for AST hashing and equality.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AstGauss {
    pub re: BigRat,
    pub im: BigRat,
}

impl AstGauss {
    pub fn from_gauss(g: &GaussRat) -> Self {
        Self {
            re: g.re.clone(),
            im: g.im.clone(),
        }
    }

    pub fn to_gauss(&self) -> GaussRat {
        GaussRat::new(self.re.clone(), self.im.clone())
    }

    pub fn to_complex64(&self) -> Complex64 {
        Complex64::new(self.re.to_f64(), self.im.to_f64())
    }
}

/// High-level symbolic AST supporting Mathematica, SymPy, FriCAS, and raw EML expressions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Rat(BigRat),
    ConstE,
    ConstPi,
    ConstI,
    Var, // default integration variable x
    Neg(Box<Expr>),
    Add(Vec<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Vec<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Pow(Box<Expr>, Box<Expr>),
    Exp(Box<Expr>),
    Ln(Box<Expr>),
    Sin(Box<Expr>),
    Cos(Box<Expr>),
    Tan(Box<Expr>),
    Sinh(Box<Expr>),
    Cosh(Box<Expr>),
    Tanh(Box<Expr>),
    Asin(Box<Expr>),
    Acos(Box<Expr>),
    Atan(Box<Expr>),
    Sqrt(Box<Expr>),
    Eml(Box<Expr>, Box<Expr>),
    /// FriCAS Lazard-Rioboo-Trager formal logarithmic sum over roots of `poly(t) = 0`:
    /// `sum_{t : poly(t) = 0} mult * t * ln(sum_{j} log_coeffs[j] * t^j)`.
    RootSumLog {
        poly: Vec<AstGauss>,
        mult: i64,
        log_coeffs: Vec<Expr>,
    },
    /// Formal rational derivative of `RootSumLog`:
    /// `sum_{t : poly(t) = 0} mult * t * (sum_j num_coeffs[j] * t^j) / (sum_j den_coeffs[j] * t^j)`.
    RootSumRat {
        poly: Vec<AstGauss>,
        mult: i64,
        num_coeffs: Vec<Expr>,
        den_coeffs: Vec<Expr>,
    },
}

/// Simultaneous Aberth-Ehrlich complex polynomial root finder for monic/non-monic `poly[0] + poly[1]*t + ... + poly[d]*t^d`.
pub fn find_poly_roots_complex(poly: &[AstGauss]) -> Option<Vec<Complex64>> {
    if poly.len() < 2 {
        return Some(Vec::new());
    }
    let d = poly.len() - 1;
    let lead = poly[d].to_complex64();
    if lead.norm() < 1e-15 {
        return None;
    }
    let mut c = Vec::with_capacity(d + 1);
    for coeff in poly {
        c.push(coeff.to_complex64().div(lead)?);
    }
    if d == 1 {
        return Some(vec![Complex64::new(-c[0].re, -c[0].im)]);
    }

    // Cauchy upper bound for initial asymmetric circle radii
    let mut max_c = 0.0_f64;
    for item in c.iter().take(d) {
        max_c = max_c.max(item.norm());
    }
    let radius = 1.0 + max_c.powf(1.0 / (d as f64));
    let mut roots = Vec::with_capacity(d);
    for k in 0..d {
        let angle = 2.0 * std::f64::consts::PI * (k as f64) / (d as f64) + 0.314159265;
        let r = radius * (0.85 + 0.3 * ((k as f64) / (d as f64)));
        roots.push(Complex64::new(r * angle.cos(), r * angle.sin()));
    }

    // Aberth-Ehrlich iterations (cubic convergence)
    for _iter in 0..64 {
        let mut max_step = 0.0_f64;
        let prev = roots.clone();
        for i in 0..d {
            let z = prev[i];
            // Horner evaluation of P(z) and P'(z)
            let mut pz = Complex64::new(1.0, 0.0);
            let mut dpz = Complex64::new(0.0, 0.0);
            for k in (0..d).rev() {
                dpz = dpz.mul(z).add(pz);
                pz = pz.mul(z).add(c[k]);
            }
            if pz.norm() < 1e-15 {
                continue;
            }
            let Some(newton) = pz.div(dpz) else {
                continue;
            };
            let mut sum_inv = Complex64::new(0.0, 0.0);
            for (j, other) in prev.iter().enumerate() {
                if i != j {
                    if let Some(inv_diff) = Complex64::new(1.0, 0.0).div(z.sub(*other)) {
                        sum_inv = sum_inv.add(inv_diff);
                    }
                }
            }
            let denom = Complex64::new(1.0, 0.0).sub(newton.mul(sum_inv));
            let delta = newton.div(denom).unwrap_or(newton);
            roots[i] = z.sub(delta);
            max_step = max_step.max(delta.norm());
        }
        if max_step < 1e-14 {
            break;
        }
    }
    Some(roots)
}

impl Expr {
    pub fn zero() -> Self {
        Self::Rat(BigRat::zero())
    }

    pub fn one() -> Self {
        Self::Rat(BigRat::one())
    }

    pub fn int(n: i64) -> Self {
        Self::Rat(BigRat::from_i64(n))
    }

    pub fn rat(p: i64, q: i64) -> Self {
        Self::Rat(BigRat::new_i64(p, q))
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Expr::Rat(r) if r.is_zero())
    }

    pub fn is_one(&self) -> bool {
        matches!(self, Expr::Rat(r) if r.is_one())
    }

    pub fn neg(a: Expr) -> Self {
        match a {
            Expr::Rat(r) => Expr::Rat(-r),
            Expr::Neg(inner) => *inner,
            other => Expr::Neg(Box::new(other)),
        }
    }

    pub fn add(a: Expr, b: Expr) -> Self {
        if a.is_zero() {
            return b;
        }
        if b.is_zero() {
            return a;
        }
        if let (Expr::Rat(ra), Expr::Rat(rb)) = (&a, &b) {
            return Expr::Rat(ra + rb);
        }
        let mut terms = Vec::new();
        match a {
            Expr::Add(v) => terms.extend(v),
            other => terms.push(other),
        }
        match b {
            Expr::Add(v) => terms.extend(v),
            other => terms.push(other),
        }
        Expr::Add(terms)
    }

    pub fn sub(a: Expr, b: Expr) -> Self {
        if b.is_zero() {
            return a;
        }
        if a.is_zero() {
            return Self::neg(b);
        }
        if a == b {
            return Self::zero();
        }
        if let (Expr::Rat(ra), Expr::Rat(rb)) = (&a, &b) {
            return Expr::Rat(ra - rb);
        }
        Expr::Sub(Box::new(a), Box::new(b))
    }

    pub fn mul(a: Expr, b: Expr) -> Self {
        if a.is_zero() || b.is_zero() {
            return Self::zero();
        }
        if a.is_one() {
            return b;
        }
        if b.is_one() {
            return a;
        }
        if let Expr::Rat(r) = &a {
            if r.is_neg_one() {
                return Self::neg(b);
            }
        }
        if let Expr::Rat(r) = &b {
            if r.is_neg_one() {
                return Self::neg(a);
            }
        }
        if let (Expr::Rat(ra), Expr::Rat(rb)) = (&a, &b) {
            return Expr::Rat(ra * rb);
        }
        let mut factors = Vec::new();
        match a {
            Expr::Mul(v) => factors.extend(v),
            other => factors.push(other),
        }
        match b {
            Expr::Mul(v) => factors.extend(v),
            other => factors.push(other),
        }
        Expr::Mul(factors)
    }

    pub fn div(a: Expr, b: Expr) -> Self {
        if a.is_zero() {
            return Self::zero();
        }
        if b.is_one() {
            return a;
        }
        if a == b {
            return Self::one();
        }
        if let (Expr::Rat(ra), Expr::Rat(rb)) = (&a, &b) {
            if !rb.is_zero() {
                return Expr::Rat(ra / rb);
            }
        }
        Expr::Div(Box::new(a), Box::new(b))
    }

    pub fn pow(a: Expr, b: Expr) -> Self {
        if b.is_zero() {
            return Self::one();
        }
        if b.is_one() {
            return a;
        }
        if a.is_one() {
            return Self::one();
        }
        if a == Expr::ConstE {
            return Self::exp(b);
        }
        if let (Expr::Rat(ra), Expr::Rat(rb)) = (&a, &b) {
            if let Some(exp_i) = rb.to_i64() {
                if (-64..=64).contains(&exp_i) && (!ra.is_zero() || exp_i > 0) {
                    return Expr::Rat(ra.pow_i32(exp_i as i32));
                }
            }
        }
        Expr::Pow(Box::new(a), Box::new(b))
    }

    pub fn exp(a: Expr) -> Self {
        if a.is_zero() {
            return Self::one();
        }
        if a.is_one() {
            return Expr::ConstE;
        }
        if let Expr::Ln(inner) = a {
            return *inner;
        }
        Expr::Exp(Box::new(a))
    }

    pub fn ln(a: Expr) -> Self {
        if a.is_one() {
            return Self::zero();
        }
        if a == Expr::ConstE {
            return Self::one();
        }
        Expr::Ln(Box::new(a))
    }

    /// Lower trigonometric, hyperbolic, inverse-trig, sqrt, and general powers into pure exp-log + rational arithmetic.
    pub fn lower_to_explog(&self) -> Expr {
        match self {
            Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI | Expr::Var => self.clone(),
            Expr::Neg(a) => Expr::neg(a.lower_to_explog()),
            Expr::Add(v) => {
                let mut acc = Expr::zero();
                for t in v {
                    acc = Expr::add(acc, t.lower_to_explog());
                }
                acc
            }
            Expr::Sub(a, b) => Expr::sub(a.lower_to_explog(), b.lower_to_explog()),
            Expr::Mul(v) => {
                let mut acc = Expr::one();
                for f in v {
                    acc = Expr::mul(acc, f.lower_to_explog());
                }
                acc
            }
            Expr::Div(a, b) => Expr::div(a.lower_to_explog(), b.lower_to_explog()),
            Expr::Exp(a) => Expr::exp(a.lower_to_explog()),
            Expr::Ln(a) => Expr::ln(a.lower_to_explog()),
            Expr::Eml(a, b) => Expr::sub(Expr::exp(a.lower_to_explog()), Expr::ln(b.lower_to_explog())),
            Expr::Sqrt(a) => {
                let u = a.lower_to_explog();
                Expr::Pow(Box::new(u), Box::new(Expr::rat(1, 2)))
            }
            Expr::Pow(a, b) => {
                let la = a.lower_to_explog();
                let lb = b.lower_to_explog();
                if la == Expr::ConstE {
                    return Expr::exp(lb);
                }
                if let Expr::Rat(r) = &lb {
                    if r.is_integer() {
                        return Expr::pow(la, lb);
                    }
                    // Keep rational exponent Pow(u, p/q) explicit for Risch radical check
                    return Expr::Pow(Box::new(la), Box::new(lb));
                }
                Expr::exp(Expr::mul(lb, Expr::ln(la)))
            }
            Expr::Sin(a) => {
                let u = a.lower_to_explog();
                let iu = Expr::mul(Expr::ConstI, u);
                let e_pos = Expr::exp(iu.clone());
                let e_neg = Expr::exp(Expr::neg(iu));
                Expr::div(Expr::sub(e_pos, e_neg), Expr::mul(Expr::int(2), Expr::ConstI))
            }
            Expr::Cos(a) => {
                let u = a.lower_to_explog();
                let iu = Expr::mul(Expr::ConstI, u);
                let e_pos = Expr::exp(iu.clone());
                let e_neg = Expr::exp(Expr::neg(iu));
                Expr::div(Expr::add(e_pos, e_neg), Expr::int(2))
            }
            Expr::Tan(a) => {
                Expr::div(Expr::Sin(a.clone()).lower_to_explog(), Expr::Cos(a.clone()).lower_to_explog())
            }
            Expr::Sinh(a) => {
                let u = a.lower_to_explog();
                Expr::div(Expr::sub(Expr::exp(u.clone()), Expr::exp(Expr::neg(u))), Expr::int(2))
            }
            Expr::Cosh(a) => {
                let u = a.lower_to_explog();
                Expr::div(Expr::add(Expr::exp(u.clone()), Expr::exp(Expr::neg(u))), Expr::int(2))
            }
            Expr::Tanh(a) => {
                Expr::div(Expr::Sinh(a.clone()).lower_to_explog(), Expr::Cosh(a.clone()).lower_to_explog())
            }
            Expr::Atan(a) => {
                let u = a.lower_to_explog();
                let iu = Expr::mul(Expr::ConstI, u);
                let num = Expr::add(Expr::one(), iu.clone());
                let den = Expr::sub(Expr::one(), iu);
                Expr::div(Expr::ln(Expr::div(num, den)), Expr::mul(Expr::int(2), Expr::ConstI))
            }
            Expr::Asin(a) => {
                let u = a.lower_to_explog();
                let iu = Expr::mul(Expr::ConstI, u.clone());
                let rad = Expr::Pow(
                    Box::new(Expr::sub(Expr::one(), Expr::pow(u, Expr::int(2)))),
                    Box::new(Expr::rat(1, 2)),
                );
                Expr::mul(Expr::neg(Expr::ConstI), Expr::ln(Expr::add(iu, rad)))
            }
            Expr::Acos(a) => {
                Expr::sub(Expr::div(Expr::ConstPi, Expr::int(2)), Expr::Asin(a.clone()).lower_to_explog())
            }
            Expr::RootSumLog { poly, mult, log_coeffs } => Expr::RootSumLog {
                poly: poly.clone(),
                mult: *mult,
                log_coeffs: log_coeffs.iter().map(|c| c.lower_to_explog()).collect(),
            },
            Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => Expr::RootSumRat {
                poly: poly.clone(),
                mult: *mult,
                num_coeffs: num_coeffs.iter().map(|c| c.lower_to_explog()).collect(),
                den_coeffs: den_coeffs.iter().map(|c| c.lower_to_explog()).collect(),
            },
        }
    }

    /// Lower strictly to pure `{exp, ln}` arithmetic (including fractional powers `u^(p/q) -> exp((p/q)*ln(u))`),
    /// matching Odrzywolek's two-operator representation prior to `rischNormalize`.
    pub fn lower_to_strict_explog(&self) -> Expr {
        let base = self.lower_to_explog();
        Self::elim_fractional_pow(&base)
    }

    fn elim_fractional_pow(e: &Expr) -> Expr {
        match e {
            Expr::Pow(a, b) => {
                let la = Self::elim_fractional_pow(a);
                let lb = Self::elim_fractional_pow(b);
                if let Expr::Rat(r) = &lb {
                    if r.is_integer() {
                        return Expr::pow(la, lb);
                    }
                }
                Expr::exp(Expr::mul(lb, Expr::ln(la)))
            }
            Expr::Neg(a) => Expr::neg(Self::elim_fractional_pow(a)),
            Expr::Add(v) => v
                .iter()
                .fold(Expr::zero(), |acc, t| Expr::add(acc, Self::elim_fractional_pow(t))),
            Expr::Sub(a, b) => Expr::sub(Self::elim_fractional_pow(a), Self::elim_fractional_pow(b)),
            Expr::Mul(v) => v
                .iter()
                .fold(Expr::one(), |acc, f| Expr::mul(acc, Self::elim_fractional_pow(f))),
            Expr::Div(a, b) => Expr::div(Self::elim_fractional_pow(a), Self::elim_fractional_pow(b)),
            Expr::Exp(a) => Expr::exp(Self::elim_fractional_pow(a)),
            Expr::Ln(a) => Expr::ln(Self::elim_fractional_pow(a)),
            other => other.clone(),
        }
    }

    /// Exact symbolic differentiation with respect to x.
    pub fn diff(&self) -> Expr {
        match self {
            Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => Expr::zero(),
            Expr::Var => Expr::one(),
            Expr::Neg(a) => Expr::neg(a.diff()),
            Expr::Add(v) => {
                let mut acc = Expr::zero();
                for t in v {
                    acc = Expr::add(acc, t.diff());
                }
                acc
            }
            Expr::Sub(a, b) => Expr::sub(a.diff(), b.diff()),
            Expr::Mul(v) => {
                let mut sum = Expr::zero();
                for i in 0..v.len() {
                    let di = v[i].diff();
                    if di.is_zero() {
                        continue;
                    }
                    let mut prod = di;
                    for (j, factor) in v.iter().enumerate() {
                        if i != j {
                            prod = Expr::mul(prod, factor.clone());
                        }
                    }
                    sum = Expr::add(sum, prod);
                }
                sum
            }
            Expr::Div(a, b) => {
                let num = Expr::sub(Expr::mul(a.diff(), (**b).clone()), Expr::mul((**a).clone(), b.diff()));
                let den = Expr::pow((**b).clone(), Expr::int(2));
                Expr::div(num, den)
            }
            Expr::Pow(a, b) => {
                if let Expr::Rat(r) = &**b {
                    let coeff = Expr::Rat(r.clone());
                    let exp_m1 = Expr::Rat(r - &BigRat::one());
                    return Expr::mul(Expr::mul(coeff, Expr::pow((**a).clone(), exp_m1)), a.diff());
                }
                let term1 = Expr::mul(b.diff(), Expr::ln((**a).clone()));
                let term2 = Expr::div(Expr::mul((**b).clone(), a.diff()), (**a).clone());
                Expr::mul(self.clone(), Expr::add(term1, term2))
            }
            Expr::Exp(a) => Expr::mul(a.diff(), self.clone()),
            Expr::Ln(a) => Expr::div(a.diff(), (**a).clone()),
            Expr::Sin(a) => Expr::mul(a.diff(), Expr::Cos(a.clone())),
            Expr::Cos(a) => Expr::neg(Expr::mul(a.diff(), Expr::Sin(a.clone()))),
            Expr::Tan(a) => Expr::div(a.diff(), Expr::pow(Expr::Cos(a.clone()), Expr::int(2))),
            Expr::Sinh(a) => Expr::mul(a.diff(), Expr::Cosh(a.clone())),
            Expr::Cosh(a) => Expr::mul(a.diff(), Expr::Sinh(a.clone())),
            Expr::Tanh(a) => Expr::div(a.diff(), Expr::pow(Expr::Cosh(a.clone()), Expr::int(2))),
            Expr::Sqrt(a) => Expr::div(a.diff(), Expr::mul(Expr::int(2), self.clone())),
            Expr::Atan(a) => Expr::div(a.diff(), Expr::add(Expr::one(), Expr::pow((**a).clone(), Expr::int(2)))),
            Expr::Asin(a) => Expr::div(a.diff(), Expr::Sqrt(Box::new(Expr::sub(Expr::one(), Expr::pow((**a).clone(), Expr::int(2)))))),
            Expr::Acos(a) => Expr::neg(Expr::div(a.diff(), Expr::Sqrt(Box::new(Expr::sub(Expr::one(), Expr::pow((**a).clone(), Expr::int(2))))))),
            Expr::Eml(l, r) => Expr::sub(Expr::mul(l.diff(), Expr::exp((**l).clone())), Expr::div(r.diff(), (**r).clone())),
            Expr::RootSumLog { poly, mult, log_coeffs } => Expr::RootSumRat {
                poly: poly.clone(),
                mult: *mult,
                num_coeffs: log_coeffs.iter().map(|c| c.diff()).collect(),
                den_coeffs: log_coeffs.clone(),
            },
            Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => {
                // Quotient rule on N(t, x) / D(t, x): (N_x * D - N * D_x) / D^2
                let d_num: Vec<Expr> = num_coeffs.iter().map(|c| c.diff()).collect();
                let d_den: Vec<Expr> = den_coeffs.iter().map(|c| c.diff()).collect();
                let top1 = poly_expr_mul(&d_num, den_coeffs);
                let top2 = poly_expr_mul(num_coeffs, &d_den);
                let n_len = top1.len().max(top2.len());
                let mut new_num = Vec::with_capacity(n_len);
                for k in 0..n_len {
                    let a = top1.get(k).cloned().unwrap_or_else(Expr::zero);
                    let b = top2.get(k).cloned().unwrap_or_else(Expr::zero);
                    new_num.push(Expr::sub(a, b));
                }
                let new_den = poly_expr_mul(den_coeffs, den_coeffs);
                Expr::RootSumRat {
                    poly: poly.clone(),
                    mult: *mult,
                    num_coeffs: new_num,
                    den_coeffs: new_den,
                }
            }
        }
    }

    pub fn eval_complex(&self, z: Complex64) -> Option<Complex64> {
        match self {
            Expr::Rat(r) => Some(Complex64::new(r.to_f64(), 0.0)),
            Expr::ConstE => Some(Complex64::new(std::f64::consts::E, 0.0)),
            Expr::ConstPi => Some(Complex64::new(std::f64::consts::PI, 0.0)),
            Expr::ConstI => Some(Complex64::new(0.0, 1.0)),
            Expr::Var => Some(z),
            Expr::Neg(a) => {
                let v = a.eval_complex(z)?;
                Some(Complex64::new(-v.re, -v.im))
            }
            Expr::Add(v) => {
                let mut acc = Complex64::new(0.0, 0.0);
                for t in v {
                    acc = acc.add(t.eval_complex(z)?);
                }
                Some(acc)
            }
            Expr::Sub(a, b) => Some(a.eval_complex(z)?.sub(b.eval_complex(z)?)),
            Expr::Mul(v) => {
                let mut acc = Complex64::new(1.0, 0.0);
                for f in v {
                    acc = acc.mul(f.eval_complex(z)?);
                }
                Some(acc)
            }
            Expr::Div(a, b) => a.eval_complex(z)?.div(b.eval_complex(z)?),
            Expr::Pow(a, b) => {
                let base = a.eval_complex(z)?;
                if let Expr::Rat(r) = &**b {
                    if let Some(ei) = r.to_i64() {
                        if (-32..=32).contains(&ei) {
                            let mut acc = Complex64::new(1.0, 0.0);
                            let mut bcur = if ei >= 0 { base } else { Complex64::new(1.0, 0.0).div(base)? };
                            let mut e = ei.unsigned_abs();
                            while e > 0 {
                                if e & 1 == 1 {
                                    acc = acc.mul(bcur);
                                }
                                e >>= 1;
                                if e > 0 {
                                    bcur = bcur.mul(bcur);
                                }
                            }
                            return acc.is_finite().then_some(acc);
                        }
                    }
                }
                base.pow(b.eval_complex(z)?)
            }
            Expr::Exp(a) => a.eval_complex(z)?.exp(),
            Expr::Ln(a) => a.eval_complex(z)?.ln(),
            Expr::Sqrt(a) => a.eval_complex(z)?.pow(Complex64::new(0.5, 0.0)),
            Expr::Eml(l, r) => l.eval_complex(z)?.eml(r.eval_complex(z)?),
            Expr::RootSumLog { poly, mult, log_coeffs } => {
                let roots = find_poly_roots_complex(poly)?;
                let mut gx = Vec::with_capacity(log_coeffs.len());
                for c in log_coeffs {
                    gx.push(c.eval_complex(z)?);
                }
                let mf = Complex64::new(*mult as f64, 0.0);
                let mut sum = Complex64::new(0.0, 0.0);
                for alpha in roots {
                    let mut s_val = Complex64::new(0.0, 0.0);
                    for g in gx.iter().rev() {
                        s_val = s_val.mul(alpha).add(*g);
                    }
                    let ln_s = s_val.ln()?;
                    sum = sum.add(mf.mul(alpha).mul(ln_s));
                }
                sum.is_finite().then_some(sum)
            }
            Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => {
                let roots = find_poly_roots_complex(poly)?;
                let mut nx = Vec::with_capacity(num_coeffs.len());
                for c in num_coeffs {
                    nx.push(c.eval_complex(z)?);
                }
                let mut dx = Vec::with_capacity(den_coeffs.len());
                for c in den_coeffs {
                    dx.push(c.eval_complex(z)?);
                }
                let mf = Complex64::new(*mult as f64, 0.0);
                let mut sum = Complex64::new(0.0, 0.0);
                for alpha in roots {
                    let mut n_val = Complex64::new(0.0, 0.0);
                    for g in nx.iter().rev() {
                        n_val = n_val.mul(alpha).add(*g);
                    }
                    let mut d_val = Complex64::new(0.0, 0.0);
                    for g in dx.iter().rev() {
                        d_val = d_val.mul(alpha).add(*g);
                    }
                    let q = n_val.div(d_val)?;
                    sum = sum.add(mf.mul(alpha).mul(q));
                }
                sum.is_finite().then_some(sum)
            }
            other => other.lower_to_explog().eval_complex(z),
        }
    }

    fn prec(&self) -> u8 {
        match self {
            Expr::Add(_) | Expr::Sub(_, _) => 1,
            Expr::Rat(r) if !r.is_integer() => 2,
            Expr::Mul(_) | Expr::Div(_, _) => 2,
            Expr::Rat(r) if r.is_neg() => 3,
            Expr::Neg(_) => 3,
            Expr::Pow(_, _) => 4,
            _ => 5,
        }
    }

    /// Render expression in valid SymPy syntax.
    pub fn to_sympy(&self) -> String {
        self.fmt_sympy(0)
    }

    fn fmt_sympy(&self, parent_prec: u8) -> String {
        let p = self.prec();
        let s = match self {
            Expr::Rat(r) => {
                if r.den().is_one() {
                    r.num().to_string()
                } else {
                    format!("{}/{}", r.num(), r.den())
                }
            }
            Expr::ConstE => "E".to_string(),
            Expr::ConstPi => "pi".to_string(),
            Expr::ConstI => "I".to_string(),
            Expr::Var => "x".to_string(),
            Expr::Neg(a) => format!("-{}", a.fmt_sympy(3)),
            Expr::Add(v) => {
                if v.is_empty() {
                    "0".to_string()
                } else {
                    let mut out = v[0].fmt_sympy(1);
                    for term in &v[1..] {
                        if let Expr::Neg(inner) = term {
                            out.push_str(&format!(" - {}", inner.fmt_sympy(2)));
                        } else if let Expr::Rat(r) = term {
                            if r.is_neg() {
                                out.push_str(&format!(" - {}", (-r).to_string()));
                                continue;
                            }
                            out.push_str(&format!(" + {}", term.fmt_sympy(1)));
                        } else {
                            out.push_str(&format!(" + {}", term.fmt_sympy(1)));
                        }
                    }
                    out
                }
            }
            Expr::Sub(a, b) => format!("{} - {}", a.fmt_sympy(1), b.fmt_sympy(2)),
            Expr::Mul(v) => {
                if v.is_empty() {
                    "1".to_string()
                } else {
                    v.iter().map(|f| f.fmt_sympy(2)).collect::<Vec<_>>().join("*")
                }
            }
            Expr::Div(a, b) => format!("{}/{}", a.fmt_sympy(2), b.fmt_sympy(3)),
            Expr::Pow(a, b) => format!("{}**{}", a.fmt_sympy(5), b.fmt_sympy(4)),
            Expr::Exp(a) => format!("exp({})", a.fmt_sympy(0)),
            Expr::Ln(a) => format!("log({})", a.fmt_sympy(0)),
            Expr::Sin(a) => format!("sin({})", a.fmt_sympy(0)),
            Expr::Cos(a) => format!("cos({})", a.fmt_sympy(0)),
            Expr::Tan(a) => format!("tan({})", a.fmt_sympy(0)),
            Expr::Sinh(a) => format!("sinh({})", a.fmt_sympy(0)),
            Expr::Cosh(a) => format!("cosh({})", a.fmt_sympy(0)),
            Expr::Tanh(a) => format!("tanh({})", a.fmt_sympy(0)),
            Expr::Asin(a) => format!("asin({})", a.fmt_sympy(0)),
            Expr::Acos(a) => format!("acos({})", a.fmt_sympy(0)),
            Expr::Atan(a) => format!("atan({})", a.fmt_sympy(0)),
            Expr::Sqrt(a) => format!("sqrt({})", a.fmt_sympy(0)),
            Expr::Eml(l, r) => format!("eml({}, {})", l.fmt_sympy(0), r.fmt_sympy(0)),
            Expr::RootSumLog { poly, mult, log_coeffs } => {
                let p_str = fmt_poly_in_param(poly, "_a", "**", "I");
                let arg_str = fmt_expr_poly_in_param(log_coeffs, "_a", "**", |e| e.to_sympy());
                let m_prefix = if *mult == 1 { String::new() } else { format!("{}*", mult) };
                format!("RootSum({}, Lambda(_a, {}_a*log({})))", p_str, m_prefix, arg_str)
            }
            Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => {
                let p_str = fmt_poly_in_param(poly, "_a", "**", "I");
                let n_str = fmt_expr_poly_in_param(num_coeffs, "_a", "**", |e| e.to_sympy());
                let d_str = fmt_expr_poly_in_param(den_coeffs, "_a", "**", |e| e.to_sympy());
                let m_prefix = if *mult == 1 { String::new() } else { format!("{}*", mult) };
                format!("RootSum({}, Lambda(_a, {}_a*({})/({})))", p_str, m_prefix, n_str, d_str)
            }
        };
        if p < parent_prec {
            format!("({})", s)
        } else {
            s
        }
    }

    /// Render expression in valid Mathematica InputForm.
    pub fn to_mathematica(&self) -> String {
        self.fmt_mma(0)
    }

    fn fmt_mma(&self, parent_prec: u8) -> String {
        let p = self.prec();
        let s = match self {
            Expr::Rat(r) => {
                if r.den().is_one() {
                    r.num().to_string()
                } else {
                    format!("{}/{}", r.num(), r.den())
                }
            }
            Expr::ConstE => "E".to_string(),
            Expr::ConstPi => "Pi".to_string(),
            Expr::ConstI => "I".to_string(),
            Expr::Var => "x".to_string(),
            Expr::Neg(a) => format!("-{}", a.fmt_mma(3)),
            Expr::Add(v) => {
                if v.is_empty() {
                    "0".to_string()
                } else {
                    let mut out = v[0].fmt_mma(1);
                    for term in &v[1..] {
                        if let Expr::Neg(inner) = term {
                            out.push_str(&format!(" - {}", inner.fmt_mma(2)));
                        } else if let Expr::Rat(r) = term {
                            if r.is_neg() {
                                out.push_str(&format!(" - {}", (-r).to_string()));
                                continue;
                            }
                            out.push_str(&format!(" + {}", term.fmt_mma(1)));
                        } else {
                            out.push_str(&format!(" + {}", term.fmt_mma(1)));
                        }
                    }
                    out
                }
            }
            Expr::Sub(a, b) => format!("{} - {}", a.fmt_mma(1), b.fmt_mma(2)),
            Expr::Mul(v) => {
                if v.is_empty() {
                    "1".to_string()
                } else {
                    v.iter().map(|f| f.fmt_mma(2)).collect::<Vec<_>>().join("*")
                }
            }
            Expr::Div(a, b) => format!("{}/{}", a.fmt_mma(2), b.fmt_mma(3)),
            Expr::Pow(a, b) => format!("{}^{}", a.fmt_mma(5), b.fmt_mma(4)),
            Expr::Exp(a) => format!("Exp[{}]", a.fmt_mma(0)),
            Expr::Ln(a) => format!("Log[{}]", a.fmt_mma(0)),
            Expr::Sin(a) => format!("Sin[{}]", a.fmt_mma(0)),
            Expr::Cos(a) => format!("Cos[{}]", a.fmt_mma(0)),
            Expr::Tan(a) => format!("Tan[{}]", a.fmt_mma(0)),
            Expr::Sinh(a) => format!("Sinh[{}]", a.fmt_mma(0)),
            Expr::Cosh(a) => format!("Cosh[{}]", a.fmt_mma(0)),
            Expr::Tanh(a) => format!("Tanh[{}]", a.fmt_mma(0)),
            Expr::Asin(a) => format!("ArcSin[{}]", a.fmt_mma(0)),
            Expr::Acos(a) => format!("ArcCos[{}]", a.fmt_mma(0)),
            Expr::Atan(a) => format!("ArcTan[{}]", a.fmt_mma(0)),
            Expr::Sqrt(a) => format!("Sqrt[{}]", a.fmt_mma(0)),
            Expr::Eml(l, r) => format!("EML[{}, {}]", l.fmt_mma(0), r.fmt_mma(0)),
            Expr::RootSumLog { poly, mult, log_coeffs } => {
                let p_str = fmt_poly_in_param(poly, "#1", "^", "I");
                let arg_str = fmt_expr_poly_in_param(log_coeffs, "#1", "^", |e| e.to_mathematica());
                let m_prefix = if *mult == 1 { String::new() } else { format!("{}*", mult) };
                format!("RootSum[{} &, {}#1*Log[{}] &]", p_str, m_prefix, arg_str)
            }
            Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => {
                let p_str = fmt_poly_in_param(poly, "#1", "^", "I");
                let n_str = fmt_expr_poly_in_param(num_coeffs, "#1", "^", |e| e.to_mathematica());
                let d_str = fmt_expr_poly_in_param(den_coeffs, "#1", "^", |e| e.to_mathematica());
                let m_prefix = if *mult == 1 { String::new() } else { format!("{}*", mult) };
                format!("RootSum[{} &, {}#1*({})/({}) &]", p_str, m_prefix, n_str, d_str)
            }
        };
        if p < parent_prec {
            format!("({})", s)
        } else {
            s
        }
    }

    /// Render expression in FriCAS input syntax (using `rootOf(...)` for `RootSumLog`).
    pub fn to_fricas(&self) -> String {
        let s = self.to_sympy();
        if matches!(self, Expr::RootSumLog { .. } | Expr::RootSumRat { .. }) {
            match self {
                Expr::RootSumLog { poly, mult, log_coeffs } => {
                    let p_str = fmt_poly_in_param(poly, "%a", "^", "%i");
                    let arg_str = fmt_expr_poly_in_param(log_coeffs, "%a", "^", |e| e.to_fricas());
                    let m_prefix = if *mult == 1 { String::new() } else { format!("{}*", mult) };
                    return format!("sum({}%a*log({}), %a = rootOf({}))", m_prefix, arg_str, p_str);
                }
                Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => {
                    let p_str = fmt_poly_in_param(poly, "%a", "^", "%i");
                    let n_str = fmt_expr_poly_in_param(num_coeffs, "%a", "^", |e| e.to_fricas());
                    let d_str = fmt_expr_poly_in_param(den_coeffs, "%a", "^", |e| e.to_fricas());
                    let m_prefix = if *mult == 1 { String::new() } else { format!("{}*", mult) };
                    return format!("sum({}%a*({})/({}), %a = rootOf({}))", m_prefix, n_str, d_str, p_str);
                }
                _ => unreachable!(),
            }
        }
        s.replace("**", "^").replace("I", "%i").replace("pi", "%pi").replace("E", "%e")
    }

    /// Expand `RootSumLog` / `RootSumRat` into an explicit sum over dyadic Gaussian-rational roots
    /// (used only when compiling degree >= 5 unsolvable algebraic constants into a finite `{1, x, eml}` circuit).
    pub fn expand_rootsum_dyadic(&self) -> Expr {
        let approx_c = |c: Complex64| -> Expr {
            let scale = (1_i64 << 36) as f64;
            let to_rat = |v: f64| -> BigRat {
                if v.abs() < 1e-13 {
                    BigRat::zero()
                } else {
                    let num = BigInt::from_i64((v * scale).round() as i64);
                    let den = BigInt::from_i64(1_i64 << 36);
                    BigRat::new(num, den)
                }
            };
            let re = to_rat(c.re);
            let im = to_rat(c.im);
            if im.is_zero() {
                Expr::Rat(re)
            } else if re.is_zero() {
                Expr::mul(Expr::Rat(im), Expr::ConstI)
            } else {
                Expr::add(Expr::Rat(re), Expr::mul(Expr::Rat(im), Expr::ConstI))
            }
        };

        match self {
            Expr::RootSumLog { poly, mult, log_coeffs } => {
                let Some(roots) = find_poly_roots_complex(poly) else {
                    return Expr::zero();
                };
                let mut total = Expr::zero();
                for alpha in roots {
                    let mut arg = Expr::zero();
                    let mut p_alpha = Complex64::new(1.0, 0.0);
                    for g in log_coeffs {
                        if !g.is_zero() {
                            arg = Expr::add(arg, Expr::mul(approx_c(p_alpha), g.clone()));
                        }
                        p_alpha = p_alpha.mul(alpha);
                    }
                    let coeff = approx_c(Complex64::new(*mult as f64, 0.0).mul(alpha));
                    total = Expr::add(total, Expr::mul(coeff, Expr::ln(arg)));
                }
                total
            }
            Expr::RootSumRat { poly, mult, num_coeffs, den_coeffs } => {
                let Some(roots) = find_poly_roots_complex(poly) else {
                    return Expr::zero();
                };
                let mut total = Expr::zero();
                for alpha in roots {
                    let mut num = Expr::zero();
                    let mut p_alpha = Complex64::new(1.0, 0.0);
                    for g in num_coeffs {
                        if !g.is_zero() {
                            num = Expr::add(num, Expr::mul(approx_c(p_alpha), g.clone()));
                        }
                        p_alpha = p_alpha.mul(alpha);
                    }
                    let mut den = Expr::zero();
                    let mut q_alpha = Complex64::new(1.0, 0.0);
                    for g in den_coeffs {
                        if !g.is_zero() {
                            den = Expr::add(den, Expr::mul(approx_c(q_alpha), g.clone()));
                        }
                        q_alpha = q_alpha.mul(alpha);
                    }
                    let coeff = approx_c(Complex64::new(*mult as f64, 0.0).mul(alpha));
                    total = Expr::add(total, Expr::mul(coeff, Expr::div(num, den)));
                }
                total
            }
            other => other.clone(),
        }
    }
}

fn poly_expr_mul(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Expr::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if !bj.is_zero() {
                out[i + j] = Expr::add(out[i + j].clone(), Expr::mul(ai.clone(), bj.clone()));
            }
        }
    }
    out
}

fn fmt_poly_in_param(poly: &[AstGauss], param: &str, pow_op: &str, imag_sym: &str) -> String {
    let mut terms = Vec::new();
    for (k, g) in poly.iter().enumerate() {
        if g.re.is_zero() && g.im.is_zero() {
            continue;
        }
        let c_str = if g.im.is_zero() {
            if g.re.den().is_one() {
                g.re.num().to_string()
            } else {
                format!("({}/{})", g.re.num(), g.re.den())
            }
        } else if g.re.is_zero() {
            format!("({})*{}", g.im, imag_sym)
        } else {
            format!("({} + ({})*{})", g.re, g.im, imag_sym)
        };
        let mon = if k == 0 {
            c_str
        } else if k == 1 {
            if c_str == "1" {
                param.to_string()
            } else {
                format!("{}*{}", c_str, param)
            }
        } else if c_str == "1" {
            format!("{}{}{}", param, pow_op, k)
        } else {
            format!("{}*{}{}{}", c_str, param, pow_op, k)
        };
        terms.push(mon);
    }
    if terms.is_empty() {
        "0".to_string()
    } else {
        terms.join(" + ")
    }
}

fn fmt_expr_poly_in_param<F: Fn(&Expr) -> String>(
    coeffs: &[Expr],
    param: &str,
    pow_op: &str,
    fmt_fn: F,
) -> String {
    let mut terms = Vec::new();
    for (k, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let cs = fmt_fn(c);
        let wrapped = if matches!(c, Expr::Add(_) | Expr::Sub(_, _) | Expr::Neg(_)) {
            format!("({})", cs)
        } else {
            cs
        };
        let mon = if k == 0 {
            wrapped
        } else if k == 1 {
            if c.is_one() {
                param.to_string()
            } else {
                format!("{}*{}", wrapped, param)
            }
        } else if c.is_one() {
            format!("{}{}{}", param, pow_op, k)
        } else {
            format!("{}*{}{}{}", wrapped, param, pow_op, k)
        };
        terms.push(mon);
    }
    if terms.is_empty() {
        "0".to_string()
    } else {
        terms.join(" + ")
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_sympy())
    }
}

#[allow(dead_code)]
pub fn parse_decimal_to_rat(int_part: &str, frac_part: &str, exp10: i32) -> Option<BigRat> {
    let combined = format!("{}{}", int_part, frac_part);
    let num = BigInt::parse_dec(&combined)?;
    let net_exp = exp10 - (frac_part.len() as i32);
    let ten = BigInt::from_i64(10);
    if net_exp >= 0 {
        Some(BigRat::new(&num * &ten.pow_u32(net_exp as u32), BigInt::one()))
    } else {
        Some(BigRat::new(num, ten.pow_u32((-net_exp) as u32)))
    }
}
