use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

const BASE: u64 = 1_000_000_000;

/// Arbitrary-precision signed integer in base 10^9 (little-endian limbs).
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct BigInt {
    sign: i8, // -1, 0, or 1
    limbs: Vec<u32>,
}

impl BigInt {
    pub fn zero() -> Self {
        Self { sign: 0, limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { sign: 1, limbs: vec![1] }
    }

    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let sign = if v < 0 { -1 } else { 1 };
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % BASE) as u32);
            mag /= BASE;
        }
        Self { sign, limbs }
    }

    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let sign = if v < 0 { -1 } else { 1 };
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % (BASE as u128)) as u32);
            mag /= BASE as u128;
        }
        Self { sign, limbs }
    }

    pub fn parse_dec(s: &str) -> Option<Self> {
        let s = s.trim();
        if s.is_empty() {
            return None;
        }
        let (sign, digits) = if let Some(rest) = s.strip_prefix('-') {
            (-1i8, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (1i8, rest)
        } else {
            (1i8, s)
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let digits = digits.trim_start_matches('0');
        if digits.is_empty() {
            return Some(Self::zero());
        }
        let mut limbs = Vec::new();
        let mut end = digits.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let chunk: u32 = digits[start..end].parse().ok()?;
            limbs.push(chunk);
            end = start;
        }
        let mut res = Self { sign, limbs };
        res.normalize();
        Some(res)
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.sign = 0;
        }
    }

    pub fn is_zero(&self) -> bool {
        self.sign == 0
    }

    pub fn is_one(&self) -> bool {
        self.sign == 1 && self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn is_neg(&self) -> bool {
        self.sign < 0
    }

    pub fn signum(&self) -> i8 {
        self.sign
    }

    pub fn abs(&self) -> Self {
        if self.sign == 0 {
            Self::zero()
        } else {
            Self { sign: 1, limbs: self.limbs.clone() }
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        let v = self.to_i128()?;
        i64::try_from(v).ok()
    }

    pub fn to_i128(&self) -> Option<i128> {
        if self.sign == 0 {
            return Some(0);
        }
        if self.limbs.len() > 4 {
            return None;
        }
        let mut acc: u128 = 0;
        for &limb in self.limbs.iter().rev() {
            acc = acc.checked_mul(BASE as u128)?.checked_add(limb as u128)?;
        }
        if self.sign > 0 {
            i128::try_from(acc).ok()
        } else if acc == (i128::MIN.unsigned_abs()) {
            Some(i128::MIN)
        } else {
            i128::try_from(acc).ok().map(|x| -x)
        }
    }

    pub fn to_f64(&self) -> f64 {
        if self.sign == 0 {
            return 0.0;
        }
        let mut acc = 0.0f64;
        for &limb in self.limbs.iter().rev() {
            acc = acc * (BASE as f64) + (limb as f64);
        }
        if self.sign < 0 { -acc } else { acc }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let sum = av + bv + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Assumes a >= b
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &bv) in b.iter().enumerate() {
                let cur = out[i + j] as u64 + (av as u64) * (bv as u64) + carry;
                out[i + j] = (cur % BASE) as u32;
                carry = cur / BASE;
            }
            let mut idx = i + b.len();
            while carry > 0 {
                let cur = out[idx] as u64 + carry;
                out[idx] = (cur % BASE) as u32;
                carry = cur / BASE;
                idx += 1;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_scalar_mag(a: &[u32], m: u32) -> Vec<u32> {
        if a.is_empty() || m == 0 {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry = 0u64;
        for &av in a {
            let cur = (av as u64) * (m as u64) + carry;
            out.push((cur % BASE) as u32);
            carry = cur / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    fn div_rem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "division by zero in BigInt");
        match Self::cmp_mag(a, b) {
            Ordering::Less => return (Vec::new(), a.to_vec()),
            Ordering::Equal => return (vec![1], Vec::new()),
            Ordering::Greater => {}
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem = 0u64;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
            return (q, r);
        }
        // Long division in base 10^9 using binary search per quotient limb
        let mut rem: Vec<u32> = Vec::new();
        let mut q_rev: Vec<u32> = Vec::with_capacity(a.len());
        for &limb in a.iter().rev() {
            if !(rem.is_empty() && limb == 0) {
                rem.insert(0, limb);
            }
            if Self::cmp_mag(&rem, b) == Ordering::Less {
                q_rev.push(0);
                continue;
            }
            let mut lo = 1u32;
            let mut hi = (BASE as u32) - 1;
            let mut best = 1u32;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = Self::mul_scalar_mag(b, mid);
                match Self::cmp_mag(&prod, &rem) {
                    Ordering::Less => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Equal => {
                        best = mid;
                        break;
                    }
                    Ordering::Greater => {
                        hi = mid - 1;
                    }
                }
            }
            let prod = Self::mul_scalar_mag(b, best);
            rem = Self::sub_mag(&rem, &prod);
            q_rev.push(best);
        }
        q_rev.reverse();
        while q_rev.last() == Some(&0) {
            q_rev.pop();
        }
        (q_rev, rem)
    }

    pub fn div_rem(&self, other: &Self) -> (Self, Self) {
        assert!(!other.is_zero(), "BigInt division by zero");
        if self.is_zero() {
            return (Self::zero(), Self::zero());
        }
        // Fast path for <= 36 digits
        if let (Some(a), Some(b)) = (self.to_i128(), other.to_i128()) {
            if a != i128::MIN || b != -1 {
                return (Self::from_i128(a / b), Self::from_i128(a % b));
            }
        }
        let (qm, rm) = Self::div_rem_mag(&self.limbs, &other.limbs);
        let mut q = Self { sign: self.sign * other.sign, limbs: qm };
        let mut r = Self { sign: self.sign, limbs: rm };
        q.normalize();
        r.normalize();
        (q, r)
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.abs();
        let mut y = b.abs();
        if let (Some( mut u), Some(mut v)) = (x.to_i128(), y.to_i128()) {
            while v != 0 {
                let r = u % v;
                u = v;
                v = r;
            }
            return Self::from_i128(u);
        }
        while !y.is_zero() {
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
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
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.sign == 0 {
            return write!(f, "0");
        }
        if self.sign < 0 {
            write!(f, "-")?;
        }
        let last = self.limbs.len() - 1;
        write!(f, "{}", self.limbs[last])?;
        for i in (0..last).rev() {
            write!(f, "{:09}", self.limbs[i])?;
        }
        Ok(())
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.sign != other.sign {
            return self.sign.cmp(&other.sign);
        }
        if self.sign == 0 {
            return Ordering::Equal;
        }
        let m = Self::cmp_mag(&self.limbs, &other.limbs);
        if self.sign > 0 { m } else { m.reverse() }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        BigInt { sign: -self.sign, limbs: self.limbs.clone() }
    }
}

impl Neg for BigInt {
    type Output = BigInt;
    fn neg(mut self) -> BigInt {
        self.sign = -self.sign;
        self
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.sign == 0 {
            return rhs.clone();
        }
        if rhs.sign == 0 {
            return self.clone();
        }
        if self.sign == rhs.sign {
            BigInt { sign: self.sign, limbs: BigInt::add_mag(&self.limbs, &rhs.limbs) }
        } else {
            match BigInt::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut r = BigInt { sign: self.sign, limbs: BigInt::sub_mag(&self.limbs, &rhs.limbs) };
                    r.normalize();
                    r
                }
                Ordering::Less => {
                    let mut r = BigInt { sign: rhs.sign, limbs: BigInt::sub_mag(&rhs.limbs, &self.limbs) };
                    r.normalize();
                    r
                }
            }
        }
    }
}

impl Add for BigInt {
    type Output = BigInt;
    fn add(self, rhs: BigInt) -> BigInt {
        &self + &rhs
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        self + &(-rhs)
    }
}

impl Sub for BigInt {
    type Output = BigInt;
    fn sub(self, rhs: BigInt) -> BigInt {
        &self - &rhs
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        if self.sign == 0 || rhs.sign == 0 {
            return BigInt::zero();
        }
        let mut r = BigInt {
            sign: self.sign * rhs.sign,
            limbs: BigInt::mul_mag(&self.limbs, &rhs.limbs),
        };
        r.normalize();
        r
    }
}

impl Mul for BigInt {
    type Output = BigInt;
    fn mul(self, rhs: BigInt) -> BigInt {
        &self * &rhs
    }
}

/// Exact arbitrary-precision rational number p / q in Q.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct BigRat {
    num: BigInt,
    den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigInt::one() }
    }

    pub fn one() -> Self {
        Self { num: BigInt::one(), den: BigInt::one() }
    }

    pub fn from_i64(n: i64) -> Self {
        Self { num: BigInt::from_i64(n), den: BigInt::one() }
    }

    pub fn new_i64(num: i64, den: i64) -> Self {
        Self::new(BigInt::from_i64(num), BigInt::from_i64(den))
    }

    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "BigRat denominator cannot be zero");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_neg() {
            num = -num;
            den = -den;
        }
        let g = BigInt::gcd(&num, &den);
        if !g.is_one() {
            num = num.div_rem(&g).0;
            den = den.div_rem(&g).0;
        }
        Self { num, den }
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }

    pub fn is_neg_one(&self) -> bool {
        self.den.is_one() && self.num.to_i64() == Some(-1)
    }

    pub fn is_neg(&self) -> bool {
        self.num.is_neg()
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn to_i64(&self) -> Option<i64> {
        if self.den.is_one() { self.num.to_i64() } else { None }
    }

    pub fn abs(&self) -> Self {
        Self { num: self.num.abs(), den: self.den.clone() }
    }

    pub fn inv(&self) -> Self {
        assert!(!self.is_zero(), "BigRat::inv on zero");
        Self::new(self.den.clone(), self.num.clone())
    }

    pub fn pow_i32(&self, exp: i32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        if exp > 0 {
            let e = exp as u32;
            Self { num: self.num.pow_u32(e), den: self.den.pow_u32(e) }
        } else {
            let inv = self.inv();
            let e = exp.unsigned_abs();
            Self { num: inv.num.pow_u32(e), den: inv.den.pow_u32(e) }
        }
    }

    pub fn to_f64(&self) -> f64 {
        self.num.to_f64() / self.den.to_f64()
    }
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigRat {
    type Output = BigRat;
    fn neg(self) -> BigRat {
        BigRat { num: -&self.num, den: self.den.clone() }
    }
}

impl Neg for BigRat {
    type Output = BigRat;
    fn neg(self) -> BigRat {
        BigRat { num: -self.num, den: self.den }
    }
}

impl Add for &BigRat {
    type Output = BigRat;
    fn add(self, rhs: &BigRat) -> BigRat {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        BigRat::new(&(&self.num * &rhs.den) + &(&rhs.num * &self.den), &self.den * &rhs.den)
    }
}

impl Add for BigRat {
    type Output = BigRat;
    fn add(self, rhs: BigRat) -> BigRat {
        &self + &rhs
    }
}

impl Sub for &BigRat {
    type Output = BigRat;
    fn sub(self, rhs: &BigRat) -> BigRat {
        self + &(-rhs)
    }
}

impl Sub for BigRat {
    type Output = BigRat;
    fn sub(self, rhs: BigRat) -> BigRat {
        &self - &rhs
    }
}

impl Mul for &BigRat {
    type Output = BigRat;
    fn mul(self, rhs: &BigRat) -> BigRat {
        if self.is_zero() || rhs.is_zero() {
            return BigRat::zero();
        }
        BigRat::new(&self.num * &rhs.num, &self.den * &rhs.den)
    }
}

impl Mul for BigRat {
    type Output = BigRat;
    fn mul(self, rhs: BigRat) -> BigRat {
        &self * &rhs
    }
}

impl Div for &BigRat {
    type Output = BigRat;
    fn div(self, rhs: &BigRat) -> BigRat {
        assert!(!rhs.is_zero(), "BigRat division by zero");
        BigRat::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }
}

impl Div for BigRat {
    type Output = BigRat;
    fn div(self, rhs: BigRat) -> BigRat {
        &self / &rhs
    }
}

/// Exact Gaussian rational a + b*i in Q(i).
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct GaussRat {
    pub re: BigRat,
    pub im: BigRat,
}

impl GaussRat {
    pub fn zero() -> Self {
        Self { re: BigRat::zero(), im: BigRat::zero() }
    }

    pub fn one() -> Self {
        Self { re: BigRat::one(), im: BigRat::zero() }
    }

    pub fn i() -> Self {
        Self { re: BigRat::zero(), im: BigRat::one() }
    }

    pub fn from_rat(r: BigRat) -> Self {
        Self { re: r, im: BigRat::zero() }
    }

    pub fn from_i64(n: i64) -> Self {
        Self::from_rat(BigRat::from_i64(n))
    }

    pub fn new(re: BigRat, im: BigRat) -> Self {
        Self { re, im }
    }

    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.re.is_one() && self.im.is_zero()
    }

    pub fn is_neg_one(&self) -> bool {
        self.re.is_neg_one() && self.im.is_zero()
    }

    pub fn is_real(&self) -> bool {
        self.im.is_zero()
    }

    pub fn inv(&self) -> Self {
        assert!(!self.is_zero(), "GaussRat::inv on zero");
        let norm = &(&self.re * &self.re) + &(&self.im * &self.im);
        Self {
            re: &self.re / &norm,
            im: &(-&self.im) / &norm,
        }
    }

    pub fn pow_i32(&self, exp: i32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        let mut base = if exp > 0 { self.clone() } else { self.inv() };
        let mut e = exp.unsigned_abs();
        let mut acc = Self::one();
        while e > 0 {
            if e & 1 == 1 {
                acc = &acc * &base;
            }
            e >>= 1;
            if e > 0 {
                base = &base * &base;
            }
        }
        acc
    }

    pub fn to_complex64(&self) -> Complex64 {
        Complex64::new(self.re.to_f64(), self.im.to_f64())
    }
}

impl fmt::Debug for GaussRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for GaussRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.im.is_zero() {
            write!(f, "{}", self.re)
        } else if self.re.is_zero() {
            if self.im.is_one() {
                write!(f, "I")
            } else if self.im.is_neg_one() {
                write!(f, "-I")
            } else {
                write!(f, "{}*I", self.im)
            }
        } else if self.im.is_neg() {
            let pos_im = -&self.im;
            if pos_im.is_one() {
                write!(f, "({} - I)", self.re)
            } else {
                write!(f, "({} - {}*I)", self.re, pos_im)
            }
        } else if self.im.is_one() {
            write!(f, "({} + I)", self.re)
        } else {
            write!(f, "({} + {}*I)", self.re, self.im)
        }
    }
}

impl Neg for &GaussRat {
    type Output = GaussRat;
    fn neg(self) -> GaussRat {
        GaussRat { re: -&self.re, im: -&self.im }
    }
}

impl Neg for GaussRat {
    type Output = GaussRat;
    fn neg(self) -> GaussRat {
        GaussRat { re: -self.re, im: -self.im }
    }
}

impl Add for &GaussRat {
    type Output = GaussRat;
    fn add(self, rhs: &GaussRat) -> GaussRat {
        GaussRat { re: &self.re + &rhs.re, im: &self.im + &rhs.im }
    }
}

impl Add for GaussRat {
    type Output = GaussRat;
    fn add(self, rhs: GaussRat) -> GaussRat {
        &self + &rhs
    }
}

impl Sub for &GaussRat {
    type Output = GaussRat;
    fn sub(self, rhs: &GaussRat) -> GaussRat {
        GaussRat { re: &self.re - &rhs.re, im: &self.im - &rhs.im }
    }
}

impl Sub for GaussRat {
    type Output = GaussRat;
    fn sub(self, rhs: GaussRat) -> GaussRat {
        &self - &rhs
    }
}

impl Mul for &GaussRat {
    type Output = GaussRat;
    fn mul(self, rhs: &GaussRat) -> GaussRat {
        GaussRat {
            re: &(&self.re * &rhs.re) - &(&self.im * &rhs.im),
            im: &(&self.re * &rhs.im) + &(&self.im * &rhs.re),
        }
    }
}

impl Mul for GaussRat {
    type Output = GaussRat;
    fn mul(self, rhs: GaussRat) -> GaussRat {
        &self * &rhs
    }
}

impl Div for &GaussRat {
    type Output = GaussRat;
    fn div(self, rhs: &GaussRat) -> GaussRat {
        self * &rhs.inv()
    }
}

impl Div for GaussRat {
    type Output = GaussRat;
    fn div(self, rhs: GaussRat) -> GaussRat {
        &self / &rhs
    }
}

/// Complex double-precision value for fast multi-point testing.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Complex64 {
    pub re: f64,
    pub im: f64,
}

impl Complex64 {
    pub fn new(re: f64, im: f64) -> Self {
        Self {
            re: if re == 0.0 { 0.0 } else { re },
            im: if im == 0.0 { 0.0 } else { im },
        }
    }

    pub fn is_finite(self) -> bool {
        self.re.is_finite() && self.im.is_finite()
    }

    pub fn norm(self) -> f64 {
        self.re.hypot(self.im)
    }

    pub fn exp(self) -> Option<Self> {
        if self.re > 700.0 || !self.is_finite() {
            return None;
        }
        let r = self.re.exp();
        let out = Self::new(r * self.im.cos(), r * self.im.sin());
        out.is_finite().then_some(out)
    }

    pub fn ln(self) -> Option<Self> {
        let r = self.norm();
        if r < 1e-300 || !self.is_finite() {
            return None;
        }
        Some(Self::new(r.ln(), self.im.atan2(self.re)))
    }

    pub fn eml(self, rhs: Self) -> Option<Self> {
        let ex = self.exp()?;
        let ly = rhs.ln()?;
        Some(Self::new(ex.re - ly.re, ex.im - ly.im))
    }

    pub fn add(self, rhs: Self) -> Self {
        Self::new(self.re + rhs.re, self.im + rhs.im)
    }

    pub fn sub(self, rhs: Self) -> Self {
        Self::new(self.re - rhs.re, self.im - rhs.im)
    }

    pub fn mul(self, rhs: Self) -> Self {
        Self::new(self.re * rhs.re - self.im * rhs.im, self.re * rhs.im + self.im * rhs.re)
    }

    pub fn div(self, rhs: Self) -> Option<Self> {
        let d = rhs.re * rhs.re + rhs.im * rhs.im;
        if d < 1e-300 || !d.is_finite() {
            return None;
        }
        Some(Self::new(
            (self.re * rhs.re + self.im * rhs.im) / d,
            (self.im * rhs.re - self.re * rhs.im) / d,
        ))
    }

    pub fn pow(self, rhs: Self) -> Option<Self> {
        if self.norm() < 1e-300 {
            if rhs.re > 0.0 && rhs.im.abs() < 1e-14 {
                return Some(Self::new(0.0, 0.0));
            }
            return None;
        }
        self.ln()?.mul(rhs).exp()
    }
}

/// Complex ball [center +/- rad] with conservative outward rounding for constant zero-testing.
#[derive(Clone, Copy, Debug)]
pub struct ComplexBall {
    pub center: Complex64,
    pub rad: f64,
}

impl ComplexBall {
    pub fn exact(re: f64, im: f64) -> Self {
        let eps = (re.abs() + im.abs()) * f64::EPSILON;
        Self { center: Complex64::new(re, im), rad: eps }
    }

    pub fn contains_zero(&self) -> bool {
        !self.center.is_finite() || !self.rad.is_finite() || self.center.norm() <= self.rad * 1.0625 + 1e-14
    }

    pub fn sub(self, rhs: Self) -> Self {
        let c = self.center.sub(rhs.center);
        let round_err = (c.re.abs() + c.im.abs()) * f64::EPSILON * 2.0;
        Self { center: c, rad: (self.rad + rhs.rad + round_err) * 1.0000001 }
    }

    pub fn exp(self) -> Option<Self> {
        if self.center.re + self.rad > 700.0 || self.rad > 50.0 {
            return None;
        }
        let c = self.center.exp()?;
        // |exp(z0 + dz) - exp(z0)| <= |exp(z0)| * (exp(|dz|) - 1)
        let mag = c.norm();
        let dr = mag * (self.rad.exp() - 1.0) + mag * f64::EPSILON * 4.0;
        Some(Self { center: c, rad: dr * 1.000001 })
    }

    pub fn ln(self) -> Option<Self> {
        let dist = self.center.norm();
        if dist <= self.rad * 1.05 + 1e-14 {
            return None; // ball touches 0 or branch singularity
        }
        // Check principal branch cut (negative real axis): if Re < 0 and |Im| <= rad, branch jump risks 2*pi
        if self.center.re < 0.0 && self.center.im.abs() <= self.rad * 1.05 {
            return None;
        }
        let c = self.center.ln()?;
        let min_dist = dist - self.rad;
        let dr = (self.rad / min_dist) + (c.norm() + 1.0) * f64::EPSILON * 4.0;
        Some(Self { center: c, rad: dr * 1.000001 })
    }

    pub fn eml(self, rhs: Self) -> Option<Self> {
        Some(self.exp()?.sub(rhs.ln()?))
    }
}
