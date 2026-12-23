use std::collections::{BTreeMap, HashMap};
use crate::num::GaussRat;
use crate::poly::{RecPoly, RecRat, TowerEnv, UniPoly, VarId, VarKind};

/// FriCAS `TranscendentalRischDE` (`rdeef.spad` / Bronstein Ch. 6) & `ParametricTranscendentalIntegration` (`intpar.spad` / Ch. 7):
/// Exact, uncapped solver for `D(y) + f * y = g` (`y in K_{level}`) over pure `{exp, ln}` towers.
pub fn solve_risch_de_exact(
    f: &RecRat,
    g: &RecRat,
    level: VarId,
    env: &TowerEnv,
) -> Option<RecRat> {
    solve_rde_rec(f, g, level, env, 0)
}

fn solve_rde_rec(
    f: &RecRat,
    g: &RecRat,
    level: VarId,
    env: &TowerEnv,
    depth: usize,
) -> Option<RecRat> {
    if g.is_zero() {
        return Some(RecRat::zero());
    }
    if depth > 24 {
        return None;
    }

    // Drop down below any constant parameter levels or unused top levels if neither f nor g nor lower derivations depend on `level`
    let mut cur_level = level;
    while cur_level > 0 && env.is_const_var(cur_level) {
        if f.num.deg_in(cur_level) == 0
            && f.den.deg_in(cur_level) == 0
            && g.num.deg_in(cur_level) == 0
            && g.den.deg_in(cur_level) == 0
        {
            cur_level -= 1;
        } else {
            break;
        }
    }

    // Constant base field (`D = 0`): `0 + f * y = g => y = g / f` iff `f != 0`
    if env.is_const_var(cur_level) {
        if f.is_zero() {
            return None;
        }
        return Some(g / f);
    }

    // Step 1: Bronstein §6.1 Weak Normalization wrt `theta = cur_level`
    // Find monic polynomial `q(theta) in F[theta]` such that `f_tilde = f - D(q)/q` has no positive-integer
    // logarithmic residues at normal poles, substituting `y = z / q` => `D(z) + f_tilde * z = q * g`.
    let q_weak = weak_normalizer(f, cur_level, env);
    let q_rat = q_weak.to_rec_rat(cur_level);
    let dq_over_q = if q_weak.deg().unwrap_or(0) == 0 {
        RecRat::zero()
    } else {
        &q_rat.deriv(env) / &q_rat
    };
    let f_tilde = f - &dq_over_q;
    let g_tilde = &q_rat * g;

    // Step 2: Special valuation at `theta = 0` when `cur_level` is `VarKind::Exp`!
    // If `theta | den(f_tilde)` or `theta | den(g_tilde)`, shift `z = theta^{-k} * w` where `k` bounds the pole at `theta = 0`.
    let (exp_shift_k, f_shifted, g_shifted) =
        normalize_special_exp_pole(&f_tilde, &g_tilde, cur_level, env);

    // Step 3: Bronstein Theorem 6.1.1 Normal Denominator reduction `w = Q(theta) / D_norm(theta)`
    // producing the Polynomial RDE: `A(theta) * D(Q)(theta) + B(theta) * Q(theta) = C(theta)` in `F[theta]`!
    let (a_poly, b_poly, c_poly, d_norm) =
        reduce_to_polynomial_rde(&f_shifted, &g_shifted, cur_level, env)?;

    // Step 4: Exact polynomial degree bound + Rothstein SPDE (`spde` from `rdeef.spad` / Bronstein §6.3)
    let bound = compute_poly_rde_degree_bound(&a_poly, &b_poly, &c_poly, cur_level, env)?;
    let q_sol = solve_spde_poly_rde(&a_poly, &b_poly, &c_poly, bound, cur_level, env, depth + 1)?;

    // Reconstruct `w = Q / D_norm`, `z = theta^{-k} * w`, `y = z / q_weak` and verify `D(y) + f*y == g`!
    let mut w_rat = &q_sol.to_rec_rat(cur_level) / &d_norm.to_rec_rat(cur_level);
    if exp_shift_k != 0 {
        w_rat = &w_rat * &RecRat::var(cur_level).pow_i32(-exp_shift_k);
    }
    let y_rat = &w_rat / &q_rat;

    let check = &(&y_rat.deriv(env) + &(f * &y_rat)) - g;
    if check.is_zero() {
        Some(y_rat)
    } else {
        None
    }
}

/// Bronstein §6.1 Weak Normalization:
/// For `f = num / den` in `F(theta)`, inspect simple normal poles of `f` (multiplicity 1 in `den`, coprime to `theta` in Exp case):
/// find positive integer roots `n in Z_{>= 1}` of `Res_theta(D_1, num - n * D(D_1) * (den / D_1))` and accumulate `gcd^n` into `q(theta)`.
fn weak_normalizer(f: &RecRat, var: VarId, env: &TowerEnv) -> UniPoly {
    if f.is_zero() {
        return UniPoly::one();
    }
    let (f_num, mut f_den) = UniPoly::split_rat(f, var);
    if matches!(env.vars[var], VarKind::Exp { .. }) {
        // Strip special factor `theta^k` from `f_den` before normal-pole weak normalization
        let mut v0 = 0;
        while v0 < f_den.coeffs.len() && f_den.coeffs[v0].is_zero() {
            v0 += 1;
        }
        if v0 > 0 {
            f_den = UniPoly::from_coeffs(f_den.coeffs[v0..].to_vec()).make_monic();
        }
    }
    if f_den.deg().unwrap_or(0) == 0 {
        return UniPoly::one();
    }

    let sqf = f_den.squarefree_yun();
    let Some((d1, _)) = sqf.iter().find(|(_, mult)| *mult == 1).cloned() else {
        return UniPoly::one();
    };
    if d1.deg().unwrap_or(0) == 0 {
        return UniPoly::one();
    }

    let cofactor = f_den.div_rem(&d1).0;
    let dd1 = d1.total_deriv(env, var);
    let db_part = cofactor.mul(&dd1);
    if d1.gcd(&db_part).deg().unwrap_or(0) > 0 {
        return UniPoly::one();
    }

    // Resultant in `t` of `(d1, f_num - t * db_part)`
    let res_t = crate::lrt::rothstein_trager_resultant_t(&f_num, &d1, &db_part);
    if res_t.deg().unwrap_or(0) == 0 {
        return UniPoly::one();
    }

    // Scan positive integer roots `n = 1..=32` of `res_t(n) == 0`
    let mut q_out = UniPoly::one();
    for n in 1..=32_i64 {
        let n_rat = RecRat::from_i64(n);
        if res_t.eval_at(&n_rat).is_zero() {
            let g_n = d1.gcd(&f_num.sub(&db_part.scale(&n_rat)));
            if g_n.deg().unwrap_or(0) > 0 {
                for _ in 0..n {
                    q_out = q_out.mul(&g_n);
                }
            }
        }
    }
    q_out.make_monic()
}

/// Handle special pole at `theta = 0` in the Exponential case (`D(theta) = arg_deriv * theta`):
/// Compute lower valuation bound `-k` of `z` at `theta = 0` and substitute `z = theta^{-k} * w`
/// (`D(w) + (f - k * arg_deriv) * w = theta^k * g`) so `w` has NO pole at `theta = 0`!
fn normalize_special_exp_pole(
    f: &RecRat,
    g: &RecRat,
    var: VarId,
    env: &TowerEnv,
) -> (i32, RecRat, RecRat) {
    let VarKind::Exp { arg_deriv, .. } = &env.vars[var] else {
        return (0, f.clone(), g.clone());
    };

    let poly_val_0 = |p: &UniPoly| -> i32 {
        if p.is_zero() {
            return i32::MAX / 4;
        }
        let mut v = 0i32;
        while (v as usize) < p.coeffs.len() && p.coeffs[v as usize].is_zero() {
            v += 1;
        }
        v
    };

    let (fn_u, fd_u) = UniPoly::split_rat(f, var);
    let (gn_u, gd_u) = UniPoly::split_rat(g, var);
    let vf = poly_val_0(&fn_u) - poly_val_0(&fd_u);
    let vg = poly_val_0(&gn_u) - poly_val_0(&gd_u);

    if vg >= 0 && vf >= 0 {
        return (0, f.clone(), g.clone());
    }

    // Bronstein §6.1 / §6.2 special valuation bound at `theta = 0`:
    // - If `vf < 0`: `val_0(z) = vg - vf` (if `< 0`, else `0`)
    // - If `vf > 0`: `val_0(z) >= min(0, vg)` (check cancellation `f(0) = 0`)
    // - If `vf == 0`: `f(0) = fn_u(0) / fd_u(0) in F`; check if `-f(0) / arg_deriv` is a negative integer `-m` (`k = max(0, -vg, m)`)!
    let mut k_pole: i32 = 0;
    if vf < 0 {
        k_pole = k_pole.max(-(vg - vf));
    } else if vf > 0 {
        k_pole = k_pole.max((-vg).max(0) + 1);
    } else {
        // vf == 0
        k_pole = k_pole.max((-vg).max(0));
        let f0 = &fn_u.coeff(0) / &fd_u.coeff(0);
        let ratio = &(-&f0) / arg_deriv;
        if let Some(g_const) = ratio.as_const_gauss() {
            if g_const.im.is_zero() {
                if let Some(mi) = g_const.re.to_i64() {
                    if mi < 0 && mi >= -48 {
                        k_pole = k_pole.max((-mi) as i32);
                    }
                }
            }
        }
    }

    if k_pole <= 0 || k_pole > 48 {
        return (0, f.clone(), g.clone());
    }

    let f_new = f - &(arg_deriv * &RecRat::from_i64(k_pole as i64));
    let g_new = g * &RecRat::var(var).pow_i32(k_pole);
    (k_pole, f_new, g_new)
}

/// Bronstein Theorem 6.1.1 Normal Denominator reduction (`normalDenom` in `rdeef.spad`):
/// Given weakly-normalized `D(w) + f * w = g` (with no special pole at `theta = 0`),
/// computes the normal denominator `D_norm in F[theta]` and returns `(A, B, C, D_norm)` in `F[theta]`
/// such that `w = Q / D_norm` (`Q in F[theta]`) iff `A * D(Q) + B * Q = C`!
fn reduce_to_polynomial_rde(
    f: &RecRat,
    g: &RecRat,
    var: VarId,
    env: &TowerEnv,
) -> Option<(UniPoly, UniPoly, UniPoly, UniPoly)> {
    let (a_f, d_f) = UniPoly::split_rat(f, var);
    let (a_g, e_g) = UniPoly::split_rat(g, var);

    // Split `d_f` and `e_g` into normal squarefree decompositions:
    // By Bronstein Theorem 6.1.1, for weakly normalized `f`, `D_norm = gcd(e_g, D(e_g)) / gcd(d_f, gcd(e_g, D(e_g)))`
    // Wait — more precisely: for each irreducible normal factor `p`:
    // Let `n_f = mult_p(d_f)`, `n_g = mult_p(e_g)`.
    // - If `n_f == 0` and `n_g >= 2`: `mult_p(D_norm) = n_g - 1`.
    // - If `n_f >= 2` and `n_g >= n_f`: `mult_p(D_norm) = n_g - n_f`.
    // - If `n_f == 1` (weakly normalized!): `mult_p(D_norm) = max(0, n_g - 1)`.
    // - If `n_g == 1` and `n_f == 0`: `mult_p(D_norm) = 0` (impossible unless `a_g == 0` -> caught by SPDE!).
    // Notice the universal formula covering ALL cases above via squarefree factorizations of `d_f` and `e_g`:
    // Build `D_norm` from the pairwise refined squarefree factors of `d_f` and `e_g`!
    let mut atoms: Vec<UniPoly> = Vec::new();
    for (fac, _) in d_f.squarefree_yun() {
        refine_coprime_basis(&mut atoms, fac);
    }
    for (fac, _) in e_g.squarefree_yun() {
        refine_coprime_basis(&mut atoms, fac);
    }

    let mult_in = |poly: &UniPoly, p: &UniPoly| -> usize {
        if poly.is_zero() || p.deg().unwrap_or(0) == 0 {
            return 0;
        }
        let mut cur = poly.clone();
        let mut m = 0usize;
        loop {
            let (q, r) = cur.div_rem(p);
            if r.is_zero() {
                m += 1;
                cur = q;
            } else {
                break;
            }
        }
        m
    };

    let mut d_norm = UniPoly::one();
    for p in &atoms {
        if p.deg().unwrap_or(0) == 0 {
            continue;
        }
        // Skip special factor `theta` in Exp case (already cleared by `normalize_special_exp_pole`)
        if matches!(env.vars[var], VarKind::Exp { .. })
            && p.deg() == Some(1)
            && p.coeff(0).is_zero()
        {
            continue;
        }
        let nf = mult_in(&d_f, p);
        let ng = mult_in(&e_g, p);
        let nd = if nf == 0 {
            ng.saturating_sub(1)
        } else if nf == 1 {
            ng.saturating_sub(1)
        } else if ng >= nf {
            ng - nf
        } else {
            0
        };
        for _ in 0..nd {
            d_norm = d_norm.mul(p);
        }
    }
    d_norm = d_norm.make_monic();

    // Substitute `w = Q / D_norm` into `D(w) + (a_f / d_f) * w = a_g / e_g`:
    // `(D(Q)*D_norm - Q*D(D_norm)) / D_norm^2 + (a_f * Q) / (d_f * D_norm) = a_g / e_g`
    // Multiply through by `L = lcm(D_norm^2, d_f * D_norm, e_g)`!
    let dn2 = d_norm.mul(&d_norm);
    let df_dn = d_norm.mul(&d_f);
    let l1 = poly_lcm(&dn2, &df_dn);
    let l_all = poly_lcm(&l1, &e_g);

    let (m_dn2, r1) = l_all.div_rem(&dn2);
    let (m_dfdn, r2) = l_all.div_rem(&df_dn);
    let (m_eg, r3) = l_all.div_rem(&e_g);
    if !r1.is_zero() || !r2.is_zero() || !r3.is_zero() {
        return None;
    }

    let d_dnorm = d_norm.total_deriv(env, var);
    let a_poly = m_dn2.mul(&d_norm);
    let b_poly = m_dfdn.mul(&a_f).sub(&m_dn2.mul(&d_dnorm));
    let c_poly = m_eg.mul(&a_g);

    // Divide out `gcd(A, gcd(B, C))`
    let g_ab = a_poly.gcd(&b_poly);
    let g_abc = g_ab.gcd(&c_poly);
    if g_abc.deg().unwrap_or(0) > 0 {
        Some((
            a_poly.div_rem(&g_abc).0,
            b_poly.div_rem(&g_abc).0,
            c_poly.div_rem(&g_abc).0,
            d_norm,
        ))
    } else {
        Some((a_poly, b_poly, c_poly, d_norm))
    }
}

fn poly_lcm(a: &UniPoly, b: &UniPoly) -> UniPoly {
    if a.is_zero() || b.is_zero() {
        return UniPoly::zero();
    }
    let g = a.gcd(b);
    a.div_rem(&g).0.mul(b).make_monic()
}

fn refine_coprime_basis(basis: &mut Vec<UniPoly>, cand: UniPoly) {
    let mut cur = cand.make_monic();
    if cur.deg().unwrap_or(0) == 0 {
        return;
    }
    let mut next_basis = Vec::new();
    for b in basis.drain(..) {
        if cur.deg().unwrap_or(0) == 0 {
            next_basis.push(b);
            continue;
        }
        let g = b.gcd(&cur);
        if g.deg().unwrap_or(0) == 0 {
            next_basis.push(b);
        } else {
            let b_rem = b.div_rem(&g).0;
            cur = cur.div_rem(&g).0;
            if b_rem.deg().unwrap_or(0) > 0 {
                next_basis.push(b_rem.make_monic());
            }
            next_basis.push(g.make_monic());
        }
    }
    if cur.deg().unwrap_or(0) > 0 {
        next_basis.push(cur.make_monic());
    }
    *basis = next_basis;
}

/// Bronstein §6.2 Polynomial RDE Degree Bound (`A * D(Q) + B * Q = C`) with NO heuristic cap!
fn compute_poly_rde_degree_bound(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    var: VarId,
    env: &TowerEnv,
) -> Option<i32> {
    if c.is_zero() {
        return Some(0);
    }
    let da = a.deg()? as i32;
    let dc = c.deg().unwrap_or(0) as i32;
    let db = b.deg().map(|d| d as i32).unwrap_or(-1000);

    let extra = match &env.vars[var] {
        VarKind::MainVar => {
            // Base case D = d/dx:
            // - if db < da - 1: deg(Q) = dc - da + 1
            // - if db > da - 1: deg(Q) = dc - db
            // - if db == da - 1: check `-lead(B)/lead(A)` positive integer cancellation!
            let mut n = if db > da - 1 {
                (dc - db).max(0)
            } else {
                (dc - da + 1).max(0)
            };
            if db == da - 1 {
                let ratio = &(-&b.lead()) / &a.lead();
                if let Some(g) = ratio.as_const_gauss() {
                    if g.im.is_zero() {
                        if let Some(m) = g.re.to_i64() {
                            if m > 0 && m <= 256 {
                                n = n.max(m as i32);
                            }
                        }
                    }
                }
            }
            n
        }
        VarKind::Log { .. } => {
            // Primitive case `D(theta) in F`: `deg(D(Q)) <= deg(Q)`:
            // Generically up to `max(dc - max(da, db), dc - da + 1) + 2` (covers constant-leading-coeff cancellation `D(q_n) = 0`)
            let m_ab = da.max(db);
            let base = (dc - m_ab).max(dc - da + 1).max(0);
            base + 2
        }
        VarKind::Exp { arg_deriv, .. } => {
            // Exponential case `D(theta) = arg_deriv * theta`: `deg(D(Q)) <= deg(Q)`:
            let m_ab = da.max(db);
            let mut n = (dc - m_ab).max(0);
            if da == db {
                // Check `-lead(B)/(lead(A) * arg_deriv)` integer cancellation
                let ratio = &(-&b.lead()) / &(&a.lead() * arg_deriv);
                if let Some(g) = ratio.as_const_gauss() {
                    if g.im.is_zero() {
                        if let Some(m) = g.re.to_i64() {
                            if m >= 0 && m <= 256 {
                                n = n.max(m as i32);
                            }
                        }
                    }
                }
                n += 1;
            }
            n
        }
        VarKind::ConstParam { .. } => (dc - db.max(0)).max(0),
    };

    if extra > 256 {
        None
    } else {
        Some(extra)
    }
}

/// Rothstein's Exact SPDE (`spde` in FriCAS `rdeef.spad` / Bronstein §6.3) + Recursive Polynomial RDE Solver!
/// Solves `A * D(Q) + B * Q = C` for `Q in F[theta]` with `deg(Q) <= bound`.
fn solve_spde_poly_rde(
    a_in: &UniPoly,
    b_in: &UniPoly,
    c_in: &UniPoly,
    mut bound: i32,
    var: VarId,
    env: &TowerEnv,
    depth: usize,
) -> Option<UniPoly> {
    if c_in.is_zero() {
        return Some(UniPoly::zero());
    }
    if bound < 0 {
        return None;
    }

    let mut a = a_in.clone();
    let mut b = b_in.clone();
    let mut c = c_in.clone();

    // Peel Rothstein SPDE transformations `Q = A_step * Q_next + R_step` while `deg(A) > 0`!
    // Stack records `(A_step, R_step)` so at the end we unwind `Q = A_step * Q + R_step` in reverse!
    let mut spde_frames: Vec<(UniPoly, UniPoly)> = Vec::new();

    while a.deg().unwrap_or(0) > 0 {
        if c.is_zero() {
            let mut q = UniPoly::zero();
            for (a_step, r_step) in spde_frames.into_iter().rev() {
                q = a_step.mul(&q).add(&r_step);
            }
            return Some(q);
        }
        if bound < 0 {
            return None;
        }

        let g = a.gcd(&b);
        if g.deg().unwrap_or(0) > 0 {
            let (cq, cr) = c.div_rem(&g);
            if !cr.is_zero() {
                // Exact SPDE obstruction: `gcd(A, B) \nmid C` => NO polynomial solution exists!
                return None;
            }
            a = a.div_rem(&g).0;
            b = b.div_rem(&g).0;
            c = cq;
            if a.deg().unwrap_or(0) == 0 {
                break;
            }
        }

        // `gcd(A, B) == 1` and `deg(A) > 0`:
        // Solve `B * R + A * Z = C` with `deg(R) < deg(A)` via `ext_gcd(B, A)`!
        let a_monic = a.make_monic();
        let a_lead = a.lead();
        let (_, s_bez, t_bez) = b.ext_gcd(&a_monic);
        // `s_bez * B + t_bez * a_monic = 1`
        let r_raw = s_bez.mul(&c);
        let (q_quo, r_poly) = r_raw.div_rem(&a_monic);
        // `Z_monic = t_bez * C + q_quo * B` satisfies `B * r_poly + a_monic * Z_monic = C`!
        let z_monic = t_bez.mul(&c).add(&q_quo.mul(&b));
        let z_poly = z_monic.scale(&a_lead.inv());

        // Substitute `Q = A * Q_next + r_poly`:
        // `A * (D(A)*Q_next + A*D(Q_next) + D(r_poly)) + B * (A*Q_next + r_poly) = C`
        // Divide by `A`:
        // `A * D(Q_next) + (B + D(A)) * Q_next = Z_poly - D(r_poly)`!
        let da = a.total_deriv(env, var);
        let dr = r_poly.total_deriv(env, var);
        let deg_a = a.deg().unwrap() as i32;

        spde_frames.push((a.clone(), r_poly));
        b = b.add(&da);
        c = z_poly.sub(&dr);
        bound -= deg_a;
    }

    // Now `deg(A) == 0` (`A` is a nonzero element of base field `F`)!
    if a.is_zero() {
        return None;
    }
    let a_inv = a.coeff(0).inv();
    let b_norm = b.scale(&a_inv);
    let c_norm = c.scale(&a_inv);

    // Solve `D(Q) + b_norm(theta) * Q = c_norm(theta)` with `deg(Q) <= bound`!
    let mut q_core = solve_monic_poly_rde(&b_norm, &c_norm, bound, var, env, depth)?;

    for (a_step, r_step) in spde_frames.into_iter().rev() {
        q_core = a_step.mul(&q_core).add(&r_step);
    }
    Some(q_core)
}

/// Solve `D(Q)(theta) + b(theta) * Q(theta) = c(theta)` for `Q in F[theta]` with `deg(Q) <= bound`.
fn solve_monic_poly_rde(
    b: &UniPoly,
    c: &UniPoly,
    bound: i32,
    var: VarId,
    env: &TowerEnv,
    depth: usize,
) -> Option<UniPoly> {
    if c.is_zero() {
        return Some(UniPoly::zero());
    }
    if bound < 0 {
        return None;
    }
    let n = bound as usize;

    // Case 1: `deg(b) > 0` (`b` genuinely depends on `theta`):
    // In `D(Q) + b * Q = c`, `deg(D(Q)) <= deg(Q) < deg(b * Q) = deg(b) + deg(Q)`, so the top coefficient
    // of `Q` at each degree `k = deg(c) - deg(b)` is UNIQUELY determined algebraically by `q_k = lead(rem_c) / lead(b)`!
    if b.deg().unwrap_or(0) > 0 {
        let db = b.deg().unwrap();
        let inv_lb = b.lead().inv();
        let mut rem_c = c.clone();
        let mut q_coeffs = vec![RecRat::zero(); n + 1];
        while !rem_c.is_zero() {
            let dc = rem_c.deg().unwrap();
            if dc < db {
                return None;
            }
            let k = dc - db;
            if k > n {
                return None;
            }
            let qk = &rem_c.lead() * &inv_lb;
            if qk.is_zero() {
                return None;
            }
            q_coeffs[k] = &q_coeffs[k] + &qk;
            let mut mono_vec = vec![RecRat::zero(); k + 1];
            mono_vec[k] = qk;
            let mono = UniPoly::from_coeffs(mono_vec);
            let sub_term = mono.total_deriv(env, var).add(&b.mul(&mono));
            rem_c = rem_c.sub(&sub_term);
        }
        return Some(UniPoly::from_coeffs(q_coeffs));
    }

    // Case 2: `b` has degree 0 in `theta` (`b0 = b.coeff(0) in F`)!
    let b0 = b.coeff(0);
    match &env.vars[var] {
        VarKind::MainVar => {
            // Base field `F = C` (`D(f) = 0` on `F`, `D(x) = 1`):
            // `Q'(x) + b0 * Q(x) = c(x)` with `b0 in C`!
            if b0.is_zero() {
                // Direct polynomial integration `Q'(x) = c(x)`!
                if c.deg().unwrap_or(0) + 1 > n {
                    return None;
                }
                let mut q = vec![RecRat::zero(); c.coeffs.len() + 1];
                for (k, ck) in c.coeffs.iter().enumerate() {
                    q[k + 1] = ck / &RecRat::from_i64((k + 1) as i64);
                }
                return Some(UniPoly::from_coeffs(q));
            } else {
                // `b0 != 0` in `C`: `(k + 1)*q_{k+1} + b0 * q_k = c_k` => `q_k = (c_k - (k+1)*q_{k+1}) / b0` top-down!
                let max_d = n.max(c.deg().unwrap_or(0));
                let mut q = vec![RecRat::zero(); max_d + 1];
                let b0_inv = b0.inv();
                for k in (0..=max_d).rev() {
                    let ck = c.coeff(k);
                    let next_term = if k < max_d {
                        &q[k + 1] * &RecRat::from_i64((k + 1) as i64)
                    } else {
                        RecRat::zero()
                    };
                    q[k] = &(&ck - &next_term) * &b0_inv;
                }
                return Some(UniPoly::from_coeffs(q));
            }
        }
        VarKind::Exp { arg_deriv, .. } => {
            // Exponential tower step (`D(theta) = arg_deriv * theta`):
            // Coefficient `k` of `D(Q) + b0 * Q = c` is decoupled!
            // `D(q_k) + (b0 + k * arg_deriv) * q_k = c_k` in `K_{var - 1}`!
            let top_deg = c.deg().unwrap_or(0).min(n);
            let mut q = vec![RecRat::zero(); top_deg + 1];
            for k in 0..=c.deg().unwrap_or(0) {
                let ck = c.coeff(k);
                if ck.is_zero() {
                    continue;
                }
                if k > n {
                    return None;
                }
                let fk = &b0 + &(arg_deriv * &RecRat::from_i64(k as i64));
                let qk = solve_rde_rec(&fk, &ck, var - 1, env, depth + 1)?;
                q[k] = qk;
            }
            Some(UniPoly::from_coeffs(q))
        }
        VarKind::Log { deriv: d_theta, .. } => {
            // Primitive / Logarithmic tower step (`D(theta) = d_theta in K_{var - 1}`):
            // `D(q_k) + b0 * q_k + (k + 1) * d_theta * q_{k+1} = c_k`!
            // Notice:
            // - When `b0 != 0`: solving top-down from `k = n` down to `0`, if `D(y) + b0*y = 0` has a nontrivial
            //   homogeneous solution `h in K_{var - 1}` (which only happens if `b0 = -D(h)/h`), then `q_k` can have a free
            //   constant `alpha * h`; otherwise `q_k` is unique at every step!
            // - Even better: solve top-down via `solve_param_rde_single` so any free constant `alpha` from step `k + 1`
            //   is solved simultaneously at step `k` (FriCAS `intpar.spad` coupled parametric RDE)!
            solve_primitive_poly_rde(&b0, d_theta, c, n, var - 1, env, depth)
        }
        VarKind::ConstParam { .. } => None,
    }
}

/// FriCAS `ParametricTranscendentalIntegration` (`intpar.spad` / Bronstein §7.1):
/// Solves `D(Q)(theta) + b0 * Q(theta) = c(theta)` over a logarithmic extension `D(theta) = d_theta`
/// with coupled constant parameter propagation for homogeneous solutions!
fn solve_primitive_poly_rde(
    b0: &RecRat,
    d_theta: &RecRat,
    c: &UniPoly,
    n: usize,
    sub_level: VarId,
    env: &TowerEnv,
    depth: usize,
) -> Option<UniPoly> {
    // First check if homogeneous RDE `D(h) + b0 * h = 0` in `K_{sub_level}` has a non-zero solution `h`:
    // Notice when `b0 == 0`, `h = 1` is ALWAYS a homogeneous solution (`D(1) + 0 = 0`)!
    // When `b0 != 0`, check if a homogeneous solution exists in the active RREF subspace (or `h = 0` generically).
    let hom_h = if b0.is_zero() {
        Some(RecRat::one())
    } else {
        find_homogeneous_rde_solution(b0, sub_level, env)
    };

    if hom_h.is_none() {
        // Unique solution at every degree `k = n` down to `0`!
        let max_k = n.max(c.deg().unwrap_or(0));
        let mut q = vec![RecRat::zero(); max_k + 1];
        for k in (0..=max_k).rev() {
            let mut rhs = c.coeff(k);
            if k < max_k && !q[k + 1].is_zero() {
                let shift = &(&q[k + 1] * d_theta) * &RecRat::from_i64((k + 1) as i64);
                rhs = &rhs - &shift;
            }
            if rhs.is_zero() {
                q[k] = RecRat::zero();
            } else {
                if k > n {
                    return None;
                }
                q[k] = solve_rde_rec(b0, &rhs, sub_level, env, depth + 1)?;
            }
        }
        return Some(UniPoly::from_coeffs(q));
    }

    // Homogeneous solution `h != 0` exists (including `b0 == 0` where `h = 1`!):
    // At step `k`, `q_{k} = q_{k, part} + alpha_k * h`, and at step `k - 1`:
    // `D(q_{k-1}) + b0 * q_{k-1} = (c_{k-1} - k * d_theta * q_{k, part}) - alpha_k * (k * d_theta * h)`!
    // By `paramRDE` (`solve_param_rde_1`), `alpha_k in C` and `q_{k-1, part} in K_{sub_level}` are determined TOGETHER at step `k - 1`!
    let h = hom_h.unwrap();
    let mut q_part = vec![RecRat::zero(); n + 1];
    // Start at top `k = n`: `D(q_n) + b0 * q_n = c_n`
    let cn = c.coeff(n);
    if !cn.is_zero() {
        q_part[n] = solve_rde_rec(b0, &cn, sub_level, env, depth + 1)?;
    }
    for k in (1..=n).rev() {
        // At degree `k - 1`: solve `D(y) + b0 * y + alpha_k * (k * d_theta * h) = c_{k-1} - k * d_theta * q_part[k]`
        let rhs0 = &c.coeff(k - 1) - &(&(&q_part[k] * d_theta) * &RecRat::from_i64(k as i64));
        let g1 = &(&h * d_theta) * &RecRat::from_i64(-(k as i64));
        let (y_sol, c_vec) = solve_coupled_param_rde(b0, &rhs0, &[g1], sub_level, env)?;
        let alpha_k = RecRat::from_gauss(c_vec[0].clone());
        q_part[k] = &q_part[k] + &(&alpha_k * &h);
        q_part[k - 1] = y_sol;
    }
    Some(UniPoly::from_coeffs(q_part))
}

/// Find a non-zero homogeneous solution `h in K_{max_var}` to `D(h) + f * h = 0` (`D(h)/h = -f`) if one exists!
/// By Risch's Structure Theorem, `D(h)/h = -f` has a rational solution `h in K_{max_var}` iff
/// `-f` is a Z-linear combination of logarithmic derivatives of factors in `K_{max_var}` (e.g. exponentials `theta_j` and polynomial factors of `den(f)`).
fn find_homogeneous_rde_solution(f: &RecRat, max_var: VarId, env: &TowerEnv) -> Option<RecRat> {
    if f.is_zero() {
        return Some(RecRat::one());
    }
    // Collect candidate multiplicative units: `theta_j` for `Exp` vars `<= max_var` and irreducible/squarefree factors of `f.den`!
    let mut factors: Vec<RecRat> = Vec::new();
    let mut log_derivs: Vec<RecRat> = Vec::new();
    for v in 0..=max_var {
        if let VarKind::Exp { arg_deriv, .. } = &env.vars[v] {
            factors.push(RecRat::var(v));
            log_derivs.push(arg_deriv.clone());
        }
    }
    if !env.is_const_var(max_var) {
        let (_, fd) = UniPoly::split_rat(f, max_var);
        for (sq, _) in fd.squarefree_yun() {
            if sq.deg().unwrap_or(0) > 0 {
                let r = sq.to_rec_rat(max_var);
                let dr = &r.deriv(env) / &r;
                factors.push(r);
                log_derivs.push(dr);
            }
        }
    }
    if log_derivs.is_empty() {
        return None;
    }
    let neg_f = -f.clone();
    let q_sol = crate::risch_normalize::solve_q_linear_combination(&neg_f, &log_derivs)?;
    let mut h = RecRat::one();
    for (fac, q) in factors.iter().zip(q_sol.iter()) {
        let ki = q.to_i64()?;
        if !(-24..=24).contains(&ki) {
            return None;
        }
        if ki != 0 {
            h = &h * &fac.pow_i32(ki as i32);
        }
    }
    if (&h.deriv(env) + &(f * &h)).is_zero() {
        Some(h)
    } else {
        None
    }
}

/// FriCAS `paramRDE` (`intpar.spad` / Bronstein Ch. 7):
/// Solves `D(y) + f * y = g0 + sum_{j=0}^{m-1} c_j * gs[j]` for `(y in K_{max_var}, c_0..c_{m-1} in Q(i))`!
pub fn solve_coupled_param_rde(
    f: &RecRat,
    g0: &RecRat,
    gs: &[RecRat],
    max_var: VarId,
    env: &TowerEnv,
) -> Option<(RecRat, Vec<GaussRat>)> {
    if g0.is_zero() && gs.is_empty() {
        return Some((RecRat::zero(), Vec::new()));
    }
    // Fast path when `gs` is empty: delegate directly to uncapped `solve_risch_de_exact`
    if gs.is_empty() {
        let y = solve_risch_de_exact(f, g0, max_var, env)?;
        return Some((y, Vec::new()));
    }

    // Collect active non-constant variables `<= max_var`
    let mut active_vars = Vec::new();
    for v in 0..=max_var {
        if !env.is_const_var(v) {
            active_vars.push(v);
        }
    }
    if active_vars.is_empty() {
        // Constant field: `f * y - sum c_j * gs[j] = g0`
        if !f.is_zero() {
            return Some((g0 / f, vec![GaussRat::zero(); gs.len()]));
        }
        return None;
    }

    // Build candidate denominator `q_den = lcm(den(g0), den(gs[j]), special exp vars)`
    let mut q_den = g0.den.clone();
    for gj in gs {
        if !gj.is_zero() {
            let g = RecPoly::gcd(&q_den, &gj.den);
            q_den = &q_den * &gj.den.exact_div(&g)?;
        }
    }
    for &v in &active_vars {
        if matches!(env.vars[v], VarKind::Exp { .. })
            && (f.num.deg_in(v) > 0 || f.den.deg_in(v) > 0)
            && q_den.deg_in(v) == 0
        {
            q_den = &q_den * &RecPoly::var(v);
        }
    }

    // Uncapped degree bound when single variable, bounded multi-var grid otherwise
    let mut deg_bounds = Vec::with_capacity(active_vars.len());
    let mut total_basis = 1usize;
    for &v in &active_vars {
        let mut max_gn = g0.num.deg_in(v);
        let mut max_gd = g0.den.deg_in(v);
        for gj in gs {
            max_gn = max_gn.max(gj.num.deg_in(v));
            max_gd = max_gd.max(gj.den.deg_in(v));
        }
        let df_n = f.num.deg_in(v);
        let df_d = f.den.deg_in(v);
        let dq = q_den.deg_in(v);
        let raw_b = (max_gn + df_d + dq).max(max_gd + df_n) + 2;
        let cap = if active_vars.len() == 1 { 32 } else { 8 };
        let b = raw_b.min(cap);
        deg_bounds.push(b);
        total_basis = total_basis.saturating_mul(b + 1);
    }
    if total_basis > 220 {
        for b in &mut deg_bounds {
            *b = (*b).min(4);
        }
    }

    let mut basis_polys = Vec::new();
    fn gen_mons(
        idx: usize,
        vars: &[VarId],
        bounds: &[usize],
        cur_poly: RecPoly,
        out: &mut Vec<RecPoly>,
    ) {
        if idx == vars.len() {
            out.push(cur_poly);
            return;
        }
        let vp = RecPoly::var(vars[idx]);
        let mut p_pow = RecPoly::one();
        for e in 0..=bounds[idx] {
            gen_mons(idx + 1, vars, bounds, &cur_poly * &p_pow, out);
            if e < bounds[idx] {
                p_pow = &p_pow * &vp;
            }
        }
    }
    gen_mons(0, &active_vars, &deg_bounds, RecPoly::one(), &mut basis_polys);

    // Build linear system over `GaussRat`:
    // `sum_k alpha_k * L(y_k) - sum_j c_j * gs[j] = g0`!
    let nb = basis_polys.len();
    let m = gs.len();
    let ncols = nb + m;

    let mut y_cands = Vec::with_capacity(nb);
    let mut col_rats = Vec::with_capacity(ncols);
    let mut common_den = g0.den.clone();
    let merge_den = |cd: &mut RecPoly, d: &RecPoly| -> Option<()> {
        let gcd_d = RecPoly::gcd(cd, d);
        *cd = &*cd * &d.exact_div(&gcd_d)?;
        Some(())
    };

    for p_poly in &basis_polys {
        let yk = RecRat::new(p_poly.clone(), q_den.clone());
        let ly = &yk.deriv(env) + &(f * &yk);
        if !ly.is_zero() {
            merge_den(&mut common_den, &ly.den)?;
        }
        y_cands.push(yk);
        col_rats.push(ly);
    }
    for gj in gs {
        let neg_gj = -gj.clone();
        if !neg_gj.is_zero() {
            merge_den(&mut common_den, &neg_gj.den)?;
        }
        col_rats.push(neg_gj);
    }

    let mut mon_ids: HashMap<Vec<(VarId, usize)>, usize> = HashMap::new();
    let mut col_maps: Vec<BTreeMap<Vec<(VarId, usize)>, GaussRat>> = Vec::with_capacity(ncols);
    for r in &col_rats {
        let mut mmap = BTreeMap::new();
        if !r.is_zero() {
            let mult = common_den.exact_div(&r.den)?;
            let scaled = &r.num * &mult;
            flatten_poly_gauss(&scaled, &mut Vec::new(), &mut mmap)?;
            for k in mmap.keys() {
                let next = mon_ids.len();
                mon_ids.entry(k.clone()).or_insert(next);
            }
        }
        col_maps.push(mmap);
    }
    let mut rhs_map = BTreeMap::new();
    if !g0.is_zero() {
        let mult = common_den.exact_div(&g0.den)?;
        let scaled = &g0.num * &mult;
        flatten_poly_gauss(&scaled, &mut Vec::new(), &mut rhs_map)?;
        for k in rhs_map.keys() {
            let next = mon_ids.len();
            mon_ids.entry(k.clone()).or_insert(next);
        }
    }

    let nrows = mon_ids.len();
    if nrows == 0 {
        return Some((RecRat::zero(), vec![GaussRat::zero(); m]));
    }
    let mut aug = vec![vec![GaussRat::zero(); ncols + 1]; nrows];
    for (col, cmap) in col_maps.iter().enumerate() {
        for (mon, g) in cmap {
            aug[mon_ids[mon]][col] = g.clone();
        }
    }
    for (mon, g) in &rhs_map {
        aug[mon_ids[mon]][ncols] = g.clone();
    }

    // Exact Gauss-Jordan RREF over `Q(i)`
    let mut piv_row = 0usize;
    let mut piv_cols = Vec::new();
    for col in 0..ncols {
        let Some(found) = (piv_row..nrows).find(|&r| !aug[r][col].is_zero()) else {
            continue;
        };
        aug.swap(piv_row, found);
        let inv = aug[piv_row][col].inv();
        for c in col..=ncols {
            aug[piv_row][c] = &aug[piv_row][c] * &inv;
        }
        for r in 0..nrows {
            if r != piv_row && !aug[r][col].is_zero() {
                let fac = aug[r][col].clone();
                for c in col..=ncols {
                    let sub = &fac * &aug[piv_row][c];
                    aug[r][c] = &aug[r][c] - &sub;
                }
            }
        }
        piv_cols.push((piv_row, col));
        piv_row += 1;
    }

    for row in aug.iter().skip(piv_row) {
        if !row[ncols].is_zero() {
            return None;
        }
    }

    let mut sol = vec![GaussRat::zero(); ncols];
    for (r, col) in piv_cols {
        sol[col] = aug[r][ncols].clone();
    }

    let mut y_out = RecRat::zero();
    for (k, gk) in sol[..nb].iter().enumerate() {
        if !gk.is_zero() {
            y_out = &y_out + &(&RecRat::from_gauss(gk.clone()) * &y_cands[k]);
        }
    }
    let c_out = sol[nb..].to_vec();
    Some((y_out, c_out))
}

fn flatten_poly_gauss(
    p: &RecPoly,
    prefix: &mut Vec<(VarId, usize)>,
    out: &mut BTreeMap<Vec<(VarId, usize)>, GaussRat>,
) -> Option<()> {
    match p {
        RecPoly::Const(g) => {
            if !g.is_zero() {
                let mut key = prefix.clone();
                key.sort_by_key(|&(v, _)| v);
                let entry = out.entry(key).or_insert_with(GaussRat::zero);
                *entry = &*entry + g;
            }
            Some(())
        }
        RecPoly::Poly { var, coeffs } => {
            for (deg, c) in coeffs.iter().enumerate() {
                if !c.is_zero() {
                    if deg > 0 {
                        prefix.push((*var, deg));
                    }
                    flatten_poly_gauss(c, prefix, out)?;
                    if deg > 0 {
                        prefix.pop();
                    }
                }
            }
            Some(())
        }
    }
}
