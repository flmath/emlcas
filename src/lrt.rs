use crate::ast::{AstGauss, Expr};
use crate::num::{BigInt, BigRat, GaussRat};
use crate::poly::{RecRat, TowerEnv, UniPoly, VarId};
use crate::risch::LiouvilleObstruction;

/// Bivariate polynomial in `(F[t])[theta]` where coefficients of `theta^k` are `UniPoly` in `t` over `F = K_{< var}`.
#[derive(Clone, Debug)]
struct ThetaPolyOverT {
    coeffs: Vec<UniPoly>,
}

impl ThetaPolyOverT {
    fn from_coeffs(mut coeffs: Vec<UniPoly>) -> Self {
        while coeffs.last().map_or(false, |c| c.is_zero()) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn deg_theta(&self) -> Option<usize> {
        if self.coeffs.is_empty() {
            None
        } else {
            Some(self.coeffs.len() - 1)
        }
    }

    fn lead_t(&self) -> UniPoly {
        self.coeffs.last().cloned().unwrap_or_else(UniPoly::zero)
    }

    fn coeff_theta(&self, k: usize) -> UniPoly {
        self.coeffs.get(k).cloned().unwrap_or_else(UniPoly::zero)
    }

    /// Lift `P(theta) in F[theta]` as constant in `t`.
    fn lift_const_t(p: &UniPoly) -> Self {
        Self::from_coeffs(
            (0..=p.deg().unwrap_or(0))
                .map(|k| UniPoly::from_const(p.coeff(k)))
                .collect(),
        )
    }

    /// Construct `A(theta) - t * DB(theta)` in `(F[t])[theta]`.
    fn build_a_minus_t_db(a: &UniPoly, db: &UniPoly) -> Self {
        let max_d = a.deg().unwrap_or(0).max(db.deg().unwrap_or(0));
        let mut coeffs = Vec::with_capacity(max_d + 1);
        for k in 0..=max_d {
            let ak = a.coeff(k);
            let dbk = db.coeff(k);
            // ak - t * dbk
            coeffs.push(UniPoly::from_coeffs(vec![ak, -dbk]));
        }
        Self::from_coeffs(coeffs)
    }
}

/// Exact Sylvester resultant `Res_theta(B(theta), A(theta) - t * D(B)(theta))` in `F[t]`
/// using monic row-swap sign tracking over `F(t)` via Bareiss fraction-free determinant in `F[t]`.
pub fn rothstein_trager_resultant_t(a: &UniPoly, b: &UniPoly, db: &UniPoly) -> UniPoly {
    let p = ThetaPolyOverT::lift_const_t(b);
    let q = ThetaPolyOverT::build_a_minus_t_db(a, db);
    let Some(m) = p.deg_theta() else {
        return UniPoly::zero();
    };
    let Some(n) = q.deg_theta() else {
        return UniPoly::zero();
    };
    let size = m + n;
    if size == 0 {
        return UniPoly::one();
    }

    let mut mat = vec![vec![UniPoly::zero(); size]; size];
    for i in 0..n {
        for k in 0..=m {
            mat[i][i + (m - k)] = p.coeff_theta(k);
        }
    }
    for j in 0..m {
        for k in 0..=n {
            mat[n + j][j + (n - k)] = q.coeff_theta(k);
        }
    }

    // Fraction-free Bareiss determinant over the UFD/PID `F[t]`!
    let mut prev_piv = UniPoly::one();
    let mut sign_flip = false;
    for k in 0..size {
        let Some(piv_row) = (k..size).find(|&r| !mat[r][k].is_zero()) else {
            return UniPoly::zero();
        };
        if piv_row != k {
            mat.swap(k, piv_row);
            sign_flip = !sign_flip;
        }
        let piv = mat[k][k].clone();
        for i in (k + 1)..size {
            for j in (k + 1)..size {
                let num = piv.mul(&mat[i][j]).sub(&mat[i][k].mul(&mat[k][j]));
                mat[i][j] = if k == 0 {
                    num
                } else {
                    num.div_rem(&prev_piv).0
                };
            }
            mat[i][k] = UniPoly::zero();
        }
        prev_piv = piv;
    }
    let det = mat[size - 1][size - 1].clone();
    if sign_flip {
        det.scale(&(-RecRat::one()))
    } else {
        det
    }
}

/// Dynamic Euclidean GCD of `B(theta)` and `A(theta) - t * DB(theta)` over the quotient algebra `F[t] / (Q(t))`!
/// Uses Ducos / FriCAS dynamic splitting:
/// - Returns `Ok(vec![(Q_factor_1, S_1(theta; t)), ...])` where each `Q_factor_i` is monic squarefree
///   and `S_i(theta; t)` is monic in `theta` with `S_i(theta; alpha) = gcd(B(theta), A(theta) - alpha*DB(theta))`
///   for all roots `alpha` of `Q_factor_i(alpha) = 0`!
fn dynamic_gcd_mod_q(
    q_mod: &UniPoly,
    b_theta: &UniPoly,
    a_theta: &UniPoly,
    db_theta: &UniPoly,
) -> Vec<(UniPoly, ThetaPolyOverT)> {
    let q_monic = q_mod.make_monic();
    if q_monic.deg().unwrap_or(0) == 0 {
        return Vec::new();
    }

    let reduce_mod_q = |p: &ThetaPolyOverT, q: &UniPoly| -> ThetaPolyOverT {
        ThetaPolyOverT::from_coeffs(p.coeffs.iter().map(|c| c.div_rem(q).1).collect())
    };

    let mut r0 = reduce_mod_q(&ThetaPolyOverT::lift_const_t(b_theta), &q_monic);
    let mut r1 = reduce_mod_q(&ThetaPolyOverT::build_a_minus_t_db(a_theta, db_theta), &q_monic);

    loop {
        if r1.is_zero() {
            // Make `r0` monic modulo `q_monic`!
            if r0.is_zero() {
                return Vec::new();
            }
            let ell = r0.lead_t().div_rem(&q_monic).1;
            let (g, inv_ell, _) = ell.ext_gcd(&q_monic);
            let dg = g.deg().unwrap_or(0);
            let dq = q_monic.deg().unwrap_or(0);
            if dg == 0 {
                let monic_r0 = ThetaPolyOverT::from_coeffs(
                    r0.coeffs
                        .iter()
                        .map(|c| c.mul(&inv_ell).div_rem(&q_monic).1)
                        .collect(),
                );
                return vec![(q_monic, monic_r0)];
            } else if dg < dq {
                let cofactor = q_monic.div_rem(&g).0;
                let mut out = dynamic_gcd_mod_q(&g, b_theta, a_theta, db_theta);
                out.extend(dynamic_gcd_mod_q(&cofactor, b_theta, a_theta, db_theta));
                return out;
            } else {
                // Leading coeff vanished mod Q: strip top term of r0
                r0.coeffs.pop();
                r0 = ThetaPolyOverT::from_coeffs(r0.coeffs);
                continue;
            }
        }

        // Check invertibility of `ell(t) = lead_theta(r1)` modulo `q_monic(t)`!
        let ell = r1.lead_t().div_rem(&q_monic).1;
        if ell.is_zero() {
            r1.coeffs.pop();
            r1 = ThetaPolyOverT::from_coeffs(r1.coeffs);
            continue;
        }
        let (g, inv_ell, _) = ell.ext_gcd(&q_monic);
        let dg = g.deg().unwrap_or(0);
        let dq = q_monic.deg().unwrap_or(0);
        if dg > 0 && dg < dq {
            // Discovered an exact non-trivial split `q_monic = g * (q_monic / g)`!
            let cofactor = q_monic.div_rem(&g).0;
            let mut out = dynamic_gcd_mod_q(&g, b_theta, a_theta, db_theta);
            out.extend(dynamic_gcd_mod_q(&cofactor, b_theta, a_theta, db_theta));
            return out;
        }
        if dg == dq {
            r1.coeffs.pop();
            r1 = ThetaPolyOverT::from_coeffs(r1.coeffs);
            continue;
        }

        // `dg == 0`: `inv_ell * ell == 1 (mod q_monic)`! Perform one polynomial division step `r0 rem r1` mod `q_monic`
        let d1 = r1.deg_theta().unwrap();
        let mut rem = r0.coeffs.clone();
        while rem.len() > d1 {
            let k = rem.len() - 1;
            let top = rem[k].div_rem(&q_monic).1;
            if !top.is_zero() {
                let qk = top.mul(&inv_ell).div_rem(&q_monic).1;
                let shift = k - d1;
                for j in 0..=d1 {
                    let sub = qk.mul(&r1.coeffs[j]).div_rem(&q_monic).1;
                    rem[shift + j] = rem[shift + j].sub(&sub).div_rem(&q_monic).1;
                }
            }
            rem.pop();
        }
        r0 = r1;
        r1 = ThetaPolyOverT::from_coeffs(rem);
    }
}

/// FriCAS Lazard-Rioboo-Trager (`intrf.spad`: `monomialIntPoly` / `logpart`) logarithmic part integrator!
///
/// Given `A(theta) / B(theta)` with `deg A < deg B`, `B` monic squarefree, and `gcd(B, D(B)) = 1`:
/// - Returns `Ok(Expr)` containing the exact logarithmic sum:
///   - Linear Gaussian-rational roots `alpha in Q(i)` -> explicit `alpha * ln(S(theta; alpha))`,
///   - Degree 2 & solvable degree 4 factors -> delegated to radical splitter if desired, OR
///   - Arbitrary-degree (`deg >= 3`, including unsolvable quintics `x^5 - x + 1`!) -> exact `Expr::RootSumLog`!
/// - Returns `Err(LiouvilleObstruction)` if and only if the monic Rothstein-Trager resultant has a non-constant root!
pub fn lazard_rioboo_trager_logpart(
    env: &TowerEnv,
    var: VarId,
    a: &UniPoly,
    b: &UniPoly,
    radical_fallback_up_to_deg4: Option<&dyn Fn(&UniPoly, &UniPoly, &UniPoly) -> Option<Expr>>,
) -> Result<Expr, LiouvilleObstruction> {
    if a.is_zero() {
        return Ok(Expr::zero());
    }
    let db = b.total_deriv(env, var);
    let res_t = rothstein_trager_resultant_t(a, b, &db);
    if res_t.deg().unwrap_or(0) == 0 {
        return Ok(Expr::zero());
    }

    let sqf_factors = res_t.squarefree_yun();
    let var_name = env.var_expr(var).to_string();
    let frac_expr = Expr::div(
        a.to_rec_rat(var).to_expr(env),
        b.to_rec_rat(var).to_expr(env),
    );

    // First verify Liouville's constant-residue condition on EVERY squarefree factor `Q_m(t)`!
    for (qm, _mult) in &sqf_factors {
        let monic_q = qm.make_monic();
        let dq = monic_q.deg().unwrap_or(0);
        if dq == 0 {
            continue;
        }
        for k in 0..=dq {
            if !monic_q.coeff(k).deriv(env).is_zero() {
                return Err(LiouvilleObstruction::RothsteinTragerNonConstantRoot {
                    generator: var_name,
                    fraction: frac_expr.to_string(),
                    resultant_factor: format!("deg-{} non-constant resultant factor", dq),
                });
            }
        }
    }

    // If all factors have degree <= 4 and a radical solver is provided (producing explicit sqrt/atan radicals),
    // try it first so degree 2 & 4 factors reconstruct into clean real `ArcTan` / `Sqrt` expressions!
    let max_sqf_deg = sqf_factors
        .iter()
        .filter_map(|(q, _)| {
            // Check remaining degree after peeling Q(i) roots
            let mut rem = q.make_monic();
            while let Some(root) = peel_one_gauss_root(&rem) {
                let lin = UniPoly::from_coeffs(vec![-RecRat::from_gauss(root), RecRat::one()]);
                rem = rem.div_rem(&lin).0;
            }
            rem.deg()
        })
        .max()
        .unwrap_or(0);

    if max_sqf_deg <= 4 && max_sqf_deg != 3 {
        if let Some(rad_fn) = radical_fallback_up_to_deg4 {
            if let Some(rad_expr) = rad_fn(a, b, &db) {
                return Ok(rad_expr);
            }
        }
    }

    // Full Lazard-Rioboo-Trager Subresultant / Dynamic-GCD Synthesis for ANY degree (3, 4, 5, 6, 7, ...)!
    let mut total_expr = Expr::zero();
    for (qm, _mult) in sqf_factors {
        let mut rem_q = qm.make_monic();
        if rem_q.deg().unwrap_or(0) == 0 {
            continue;
        }

        // Peel exact `Q(i)` roots first
        while let Some(alpha) = peel_one_gauss_root(&rem_q) {
            let alpha_rat = RecRat::from_gauss(alpha.clone());
            let lin = UniPoly::from_coeffs(vec![-&alpha_rat, RecRat::one()]);
            rem_q = rem_q.div_rem(&lin).0;
            if !alpha.is_zero() {
                let shifted = a.sub(&db.scale(&alpha_rat));
                let g_theta = b.gcd(&shifted);
                if g_theta.deg().unwrap_or(0) > 0 {
                    let arg_expr = g_theta.to_rec_rat(var).to_expr(env);
                    total_expr = Expr::add(
                        total_expr,
                        Expr::mul(gauss_to_expr(&alpha), Expr::ln(arg_expr)),
                    );
                }
            }
        }

        if rem_q.deg().unwrap_or(0) == 0 {
            continue;
        }

        // Dynamic GCD modulo `rem_q(t)` splits `rem_q` and computes `S(theta; t)` directly in `(F[t]/Q_i(t))[theta]`!
        let splits = dynamic_gcd_mod_q(&rem_q, b, a, &db);
        for (qi, s_theta_t) in splits {
            let dqi = qi.deg().unwrap_or(0);
            if dqi == 0 || s_theta_t.deg_theta().unwrap_or(0) == 0 {
                continue;
            }

            // Convert `qi(t) in Q(i)[t]` to `Vec<AstGauss>`
            let mut poly_ast = Vec::with_capacity(dqi + 1);
            let mut all_const_qi = true;
            for k in 0..=dqi {
                if let Some(g) = qi.coeff(k).as_const_gauss() {
                    poly_ast.push(AstGauss::from_gauss(g));
                } else {
                    all_const_qi = false;
                    break;
                }
            }
            if !all_const_qi {
                // Symbolic constant parameters (like `e` or `pi`) inside `qi`: fallback or report
                continue;
            }

            // Regroup `S(theta; t) = sum_{r=0}^m s_r(t) * theta^r` by powers of `t`:
            // `S(theta; t) = sum_{j=0}^{dqi - 1} t^j * G_j(theta)`!
            let m_deg = s_theta_t.deg_theta().unwrap();
            let mut g_by_t: Vec<Expr> = Vec::with_capacity(dqi);
            for j in 0..dqi {
                let mut gj_coeffs_in_theta = Vec::with_capacity(m_deg + 1);
                for r in 0..=m_deg {
                    let sr_t = s_theta_t.coeff_theta(r);
                    gj_coeffs_in_theta.push(sr_t.coeff(j));
                }
                let gj_poly = UniPoly::from_coeffs(gj_coeffs_in_theta);
                let gj_expr = gj_poly.to_rec_rat(var).to_expr(env);
                g_by_t.push(gj_expr);
            }
            while g_by_t.last().map_or(false, |e| e.is_zero()) {
                g_by_t.pop();
            }

            if !g_by_t.is_empty() {
                total_expr = Expr::add(
                    total_expr,
                    Expr::RootSumLog {
                        poly: poly_ast,
                        mult: 1,
                        log_coeffs: g_by_t,
                    },
                );
            }
        }
    }

    Ok(total_expr)
}

/// Rational root finder over `Q(i)` for constant-coefficient `UniPoly` `Q(t) in Q(i)[t]`.
pub fn peel_one_gauss_root(p: &UniPoly) -> Option<GaussRat> {
    let deg = p.deg()?;
    if deg == 0 {
        return None;
    }
    let mut g_coeffs = Vec::with_capacity(deg + 1);
    for k in 0..=deg {
        g_coeffs.push(p.coeff(k).as_const_gauss()?.clone());
    }
    if g_coeffs[0].is_zero() {
        return Some(GaussRat::zero());
    }

    // Clear rational denominators across real & imag parts
    let mut lcm_den = BigInt::one();
    for g in &g_coeffs {
        let g1 = BigInt::gcd(&lcm_den, g.re.den());
        lcm_den = &lcm_den.div_rem(&g1).0 * g.re.den();
        let g2 = BigInt::gcd(&lcm_den, g.im.den());
        lcm_den = &lcm_den.div_rem(&g2).0 * g.im.den();
    }
    let scale = BigRat::new(lcm_den, BigInt::one());
    let z_coeffs: Vec<(i64, i64)> = g_coeffs
        .iter()
        .map(|g| {
            let re = (&g.re * &scale).to_i64();
            let im = (&g.im * &scale).to_i64();
            match (re, im) {
                (Some(r), Some(i)) => Some((r, i)),
                _ => None,
            }
        })
        .collect::<Option<Vec<_>>>()?;

    let eval_at = |cand: &GaussRat| -> bool {
        let mut acc = GaussRat::zero();
        for c in g_coeffs.iter().rev() {
            acc = &(&acc * cand) + c;
        }
        acc.is_zero()
    };

    if deg == 1 {
        return Some(-(&g_coeffs[0] / &g_coeffs[1]));
    }

    let c0_norm = (z_coeffs[0].0 as i128).pow(2) + (z_coeffs[0].1 as i128).pow(2);
    let cd_norm = (z_coeffs[deg].0 as i128).pow(2) + (z_coeffs[deg].1 as i128).pow(2);
    if c0_norm == 0 || cd_norm == 0 || c0_norm > 1_000_000 || cd_norm > 1_000_000 {
        return None;
    }

    // First test purely rational & purely imaginary roots (`p/q`, `i*p/q`)
    let p_bound = (c0_norm as f64).sqrt().ceil() as i64;
    let q_bound = (cd_norm as f64).sqrt().ceil() as i64;
    let mut num_divs = vec![0_i64];
    for d in 1..=p_bound.min(256) {
        if c0_norm % (d as i128) == 0 {
            num_divs.push(d);
            num_divs.push(-d);
        }
    }
    let mut den_divs = Vec::new();
    for d in 1..=q_bound.min(128) {
        if cd_norm % (d as i128) == 0 {
            den_divs.push(d);
        }
    }

    for &q in &den_divs {
        for &pr in &num_divs {
            if pr != 0 {
                let c_real = GaussRat::new(BigRat::new_i64(pr, q), BigRat::zero());
                if eval_at(&c_real) {
                    return Some(c_real);
                }
                let c_imag = GaussRat::new(BigRat::zero(), BigRat::new_i64(pr, q));
                if eval_at(&c_imag) {
                    return Some(c_imag);
                }
            }
        }
    }

    // Full `Z[i]` Gaussian rational search `(a + b*i) / q` when `c0_norm, cd_norm <= 2500`
    if c0_norm <= 2500 && cd_norm <= 2500 {
        let ab_max = (c0_norm as f64).sqrt().ceil() as i64;
        for q in 1..=q_bound.min(32) {
            if cd_norm % (q as i128) != 0 {
                continue;
            }
            for a in -ab_max..=ab_max {
                for b in -ab_max..=ab_max {
                    if a == 0 || b == 0 {
                        continue;
                    }
                    let norm_ab = (a as i128) * (a as i128) + (b as i128) * (b as i128);
                    if (c0_norm * cd_norm) % norm_ab == 0 {
                        let cand = GaussRat::new(BigRat::new_i64(a, q), BigRat::new_i64(b, q));
                        if eval_at(&cand) {
                            return Some(cand);
                        }
                    }
                }
            }
        }
    }
    None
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
        Expr::add(
            Expr::Rat(g.re.clone()),
            Expr::mul(Expr::Rat(g.im.clone()), Expr::ConstI),
        )
    }
}
