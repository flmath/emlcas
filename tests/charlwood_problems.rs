use emlcas::ast::Expr;
use emlcas::dlx::synthesize_eml_dlx;
use emlcas::num::Complex64;
use emlcas::parser::{parse_expr, InputFormat};
use emlcas::{integrate_str, IntegrationReport};

/// Complete 50-problem integration benchmark suite from:
/// Kevin Charlwood, "Integration on Computer Algebra Systems" (2008),
/// as cataloged in Albert Rich's Rubi Independent Test Suites (`Charlwood Problems.m`).
pub const CHARLWOOD_50: &[(usize, &str, &str)] = &[
    (1, "ArcSin[x]*Log[x]", "-2*Sqrt[1 - x^2] + ArcTanh[Sqrt[1 - x^2]] - x*ArcSin[x]*(1 - Log[x]) + Sqrt[1 - x^2]*Log[x]"),
    (2, "x*ArcSin[x]/Sqrt[1 - x^2]", "x - Sqrt[1 - x^2]*ArcSin[x]"),
    (3, "ArcSin[Sqrt[x + 1] - Sqrt[x]]", "((Sqrt[x] + 3*Sqrt[1 + x])*Sqrt[-x + Sqrt[x]*Sqrt[1 + x]])/(4*Sqrt[2]) - (3/8 + x)*ArcSin[Sqrt[x] - Sqrt[1 + x]]"),
    (4, "Log[1 + x*Sqrt[1 + x^2]]", "-2*x + Sqrt[2*(1 + Sqrt[5])]*ArcTan[Sqrt[-2 + Sqrt[5]]*(x + Sqrt[1 + x^2])] - Sqrt[2*(-1 + Sqrt[5])]*ArcTanh[Sqrt[2 + Sqrt[5]]*(x + Sqrt[1 + x^2])] + x*Log[1 + x*Sqrt[1 + x^2]]"),
    (5, "Cos[x]^2/Sqrt[Cos[x]^4 + Cos[x]^2 + 1]", "x/3 + (1/3)*ArcTan[(Cos[x]*(1 + Cos[x]^2)*Sin[x])/(1 + Cos[x]^2*Sqrt[1 + Cos[x]^2 + Cos[x]^4])]"),
    (6, "Tan[x]*Sqrt[1 + Tan[x]^4]", "(-(1/2))*ArcSinh[Tan[x]^2] - ArcTanh[(1 - Tan[x]^2)/(Sqrt[2]*Sqrt[1 + Tan[x]^4])]/Sqrt[2] + (1/2)*Sqrt[1 + Tan[x]^4]"),
    (7, "Tan[x]/Sqrt[1 + Sec[x]^3]", "(-(2/3))*ArcTanh[Sqrt[1 + Sec[x]^3]]"),
    (8, "Sqrt[Tan[x]^2 + 2*Tan[x] + 2]", "ArcSinh[1 + Tan[x]] - Sqrt[(1/2)*(1 + Sqrt[5])]*ArcTan[(2*Sqrt[5] - (5 + Sqrt[5])*Tan[x])/(Sqrt[10*(1 + Sqrt[5])]*Sqrt[2 + 2*Tan[x] + Tan[x]^2])] - Sqrt[(1/2)*(-1 + Sqrt[5])]*ArcTanh[(2*Sqrt[5] + (5 - Sqrt[5])*Tan[x])/(Sqrt[10*(-1 + Sqrt[5])]*Sqrt[2 + 2*Tan[x] + Tan[x]^2])]"),
    (9, "Sin[x]*ArcTan[Sqrt[Sec[x] - 1]]", "(1/2)*ArcTan[Sqrt[-1 + Sec[x]]] - ArcTan[Sqrt[-1 + Sec[x]]]*Cos[x] + (1/2)*Cos[x]*Sqrt[-1 + Sec[x]]"),
    (10, "x^3*E^ArcSin[x]/Sqrt[1 - x^2]", "(1/10)*E^ArcSin[x]*(3*x + x^3 - 3*Sqrt[1 - x^2] - 3*x^2*Sqrt[1 - x^2])"),
    (11, "(x*Log[1 + x^2]*Log[x + Sqrt[1 + x^2]])/Sqrt[1 + x^2]", "4*x - 2*ArcTan[x] - x*Log[1 + x^2] - 2*Sqrt[1 + x^2]*Log[x + Sqrt[1 + x^2]] + Sqrt[1 + x^2]*Log[1 + x^2]*Log[x + Sqrt[1 + x^2]]"),
    (12, "ArcTan[x + Sqrt[1 - x^2]]", "-(ArcSin[x]/2) + (1/4)*Sqrt[3]*ArcTan[(-1 + Sqrt[3]*x)/Sqrt[1 - x^2]] + (1/4)*Sqrt[3]*ArcTan[(1 + Sqrt[3]*x)/Sqrt[1 - x^2]] - (1/4)*Sqrt[3]*ArcTan[(-1 + 2*x^2)/Sqrt[3]] + x*ArcTan[x + Sqrt[1 - x^2]] - (1/4)*ArcTanh[x*Sqrt[1 - x^2]] - (1/8)*Log[1 - x^2 + x^4]"),
    (13, "x*ArcTan[x + Sqrt[1 - x^2]]/Sqrt[1 - x^2]", "-(ArcSin[x]/2) + (1/4)*Sqrt[3]*ArcTan[(-1 + Sqrt[3]*x)/Sqrt[1 - x^2]] + (1/4)*Sqrt[3]*ArcTan[(1 + Sqrt[3]*x)/Sqrt[1 - x^2]] - (1/4)*Sqrt[3]*ArcTan[(-1 + 2*x^2)/Sqrt[3]] - Sqrt[1 - x^2]*ArcTan[x + Sqrt[1 - x^2]] + (1/4)*ArcTanh[x*Sqrt[1 - x^2]] + (1/8)*Log[1 - x^2 + x^4]"),
    (14, "ArcSin[x]/(1 + Sqrt[1 - x^2])", "-((x*ArcSin[x])/(1 + Sqrt[1 - x^2])) + ArcSin[x]^2/2 - Log[1 + Sqrt[1 - x^2]]"),
    (15, "Log[x + Sqrt[1 + x^2]]/(1 - x^2)^(3/2)", "(-(1/2))*ArcSin[x^2] + (x*Log[x + Sqrt[1 + x^2]])/Sqrt[1 - x^2]"),
    (16, "ArcSin[x]/(1 + x^2)^(3/2)", "(x*ArcSin[x])/Sqrt[1 + x^2] - ArcSin[x^2]/2"),
    (17, "Log[x + Sqrt[x^2 - 1]]/(1 + x^2)^(3/2)", "(-(1/2))*ArcCosh[x^2] + (x*Log[x + Sqrt[-1 + x^2]])/Sqrt[1 + x^2]"),
    (18, "Log[x]/(x^2*Sqrt[x^2 - 1])", "Sqrt[-1 + x^2]/x - ArcTanh[x/Sqrt[-1 + x^2]] + (Sqrt[-1 + x^2]*Log[x])/x"),
    (19, "Sqrt[1 + x^3]/x", "(2*Sqrt[1 + x^3])/3 - (2/3)*ArcTanh[Sqrt[1 + x^3]]"),
    (20, "x*Log[x + Sqrt[x^2 - 1]]/Sqrt[x^2 - 1]", "-x + Sqrt[-1 + x^2]*Log[x + Sqrt[-1 + x^2]]"),
    (21, "x^3*(ArcSin[x]/Sqrt[1 - x^4])", "(1/4)*x*Sqrt[1 + x^2] - (1/2)*Sqrt[1 - x^4]*ArcSin[x] + ArcSinh[x]/4"),
    (22, "x^3*(ArcSec[x]/Sqrt[x^4 - 1])", "-(Sqrt[-1 + x^4]/(2*Sqrt[1 - 1/x^2]*x)) + (1/2)*Sqrt[-1 + x^4]*ArcSec[x] + (1/2)*ArcTanh[(Sqrt[1 - 1/x^2]*x)/Sqrt[-1 + x^4]]"),
    (23, "x*ArcTan[x]*Log[x + Sqrt[1 + x^2]]/Sqrt[1 + x^2]", "(-x)*ArcTan[x] + (1/2)*Log[1 + x^2] + Sqrt[1 + x^2]*ArcTan[x]*Log[x + Sqrt[1 + x^2]] - (1/2)*Log[x + Sqrt[1 + x^2]]^2"),
    (24, "x*Log[1 + Sqrt[1 - x^2]]/Sqrt[1 - x^2]", "Sqrt[1 - x^2] - Log[1 + Sqrt[1 - x^2]] - Sqrt[1 - x^2]*Log[1 + Sqrt[1 - x^2]]"),
    (25, "x*Log[x + Sqrt[1 + x^2]]/Sqrt[1 + x^2]", "-x + Sqrt[1 + x^2]*Log[x + Sqrt[1 + x^2]]"),
    (26, "x*Log[x + Sqrt[1 - x^2]]/Sqrt[1 - x^2]", "Sqrt[1 - x^2] + ArcTanh[Sqrt[2]*x]/Sqrt[2] - ArcTanh[Sqrt[2]*Sqrt[1 - x^2]]/Sqrt[2] - Sqrt[1 - x^2]*Log[x + Sqrt[1 - x^2]]"),
    (27, "Log[x]/(x^2*Sqrt[1 - x^2])", "-(Sqrt[1 - x^2]/x) - ArcSin[x] - (Sqrt[1 - x^2]*Log[x])/x"),
    (28, "x*ArcTan[x]/Sqrt[1 + x^2]", "-ArcSinh[x] + Sqrt[1 + x^2]*ArcTan[x]"),
    (29, "ArcTan[x]/(x^2*Sqrt[1 - x^2])", "-((Sqrt[1 - x^2]*ArcTan[x])/x) - ArcTanh[Sqrt[1 - x^2]] + Sqrt[2]*ArcTanh[Sqrt[1 - x^2]/Sqrt[2]]"),
    (30, "x*ArcTan[x]/Sqrt[1 - x^2]", "-ArcSin[x] - Sqrt[1 - x^2]*ArcTan[x] + Sqrt[2]*ArcTan[(Sqrt[2]*x)/Sqrt[1 - x^2]]"),
    (31, "ArcTan[x]/(x^2*Sqrt[1 + x^2])", "-((Sqrt[1 + x^2]*ArcTan[x])/x) - ArcTanh[Sqrt[1 + x^2]]"),
    (32, "ArcSin[x]/(x^2*Sqrt[1 - x^2])", "-((Sqrt[1 - x^2]*ArcSin[x])/x) + Log[x]"),
    (33, "x*Log[x]/Sqrt[x^2 - 1]", "-Sqrt[-1 + x^2] + ArcTan[Sqrt[-1 + x^2]] + Sqrt[-1 + x^2]*Log[x]"),
    (34, "Log[x]/(x^2*Sqrt[1 + x^2])", "-(Sqrt[1 + x^2]/x) + ArcSinh[x] - (Sqrt[1 + x^2]*Log[x])/x"),
    (35, "x*ArcSec[x]/Sqrt[x^2 - 1]", "Sqrt[-1 + x^2]*ArcSec[x] - (x*Log[x])/Sqrt[x^2]"),
    (36, "x*Log[x]/Sqrt[1 + x^2]", "-Sqrt[1 + x^2] + ArcTanh[Sqrt[1 + x^2]] + Sqrt[1 + x^2]*Log[x]"),
    (37, "Sin[x]/(1 + Sin[x]^2)", "-(ArcTanh[Cos[x]/Sqrt[2]]/Sqrt[2])"),
    (38, "(1 + x^2)/((1 - x^2)*Sqrt[1 + x^4])", "(1/Sqrt[2])*ArcTanh[Sqrt[2]*(x/Sqrt[1 + x^4])]"),
    (39, "(1 - x^2)/((1 + x^2)*Sqrt[1 + x^4])", "ArcTan[(Sqrt[2]*x)/Sqrt[1 + x^4]]/Sqrt[2]"),
    (40, "Log[Sin[x]]/(1 + Sin[x])", "-x - ArcTanh[Cos[x]] - (Cos[x]*Log[Sin[x]])/(1 + Sin[x])"),
    (41, "Log[Sin[x]]*Sqrt[1 + Sin[x]]", "(4*Cos[x])/Sqrt[1 + Sin[x]] - (2*Cos[x]*Log[Sin[x]])/Sqrt[1 + Sin[x]] - 4*ArcTanh[Cos[x]/Sqrt[1 + Sin[x]]]"),
    (42, "Sec[x]/Sqrt[Sec[x]^4 - 1]", "-(ArcTanh[(Cos[x]*Cot[x]*Sqrt[Sec[x]^4 - 1])/Sqrt[2]]/Sqrt[2])"),
    (43, "Tan[x]/Sqrt[1 + Tan[x]^4]", "-(ArcTanh[(1 - Tan[x]^2)/(Sqrt[2]*Sqrt[1 + Tan[x]^4])]/(2*Sqrt[2]))"),
    (44, "Sin[x]/Sqrt[1 - Sin[x]^6]", "ArcTanh[(Sqrt[3]*Cos[x]*(1 + Sin[x]^2))/(2*Sqrt[1 - Sin[x]^6])]/(2*Sqrt[3])"),
    (45, "Sqrt[Sqrt[Sec[x] + 1] - Sqrt[Sec[x] - 1]]", "Sqrt[2]*(Sqrt[-1 + Sqrt[2]]*ArcTan[(Sqrt[-2 + 2*Sqrt[2]]*(-Sqrt[2] - Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]]))/(2*Sqrt[-Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]]])] - Sqrt[1 + Sqrt[2]]*ArcTan[(Sqrt[2 + 2*Sqrt[2]]*(-Sqrt[2] - Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]]))/(2*Sqrt[-Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]]])] - Sqrt[1 + Sqrt[2]]*ArcTanh[(Sqrt[-2 + 2*Sqrt[2]]*Sqrt[-Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]]])/(Sqrt[2] - Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]])] + Sqrt[-1 + Sqrt[2]]*ArcTanh[(Sqrt[2 + 2*Sqrt[2]]*Sqrt[-Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]]])/(Sqrt[2] - Sqrt[-1 + Sec[x]] + Sqrt[1 + Sec[x]])])*Cot[x]*Sqrt[-1 + Sec[x]]*Sqrt[1 + Sec[x]]"),
    (46, "x*Log[x^2 + 1]*ArcTan[x]^2", "3*x*ArcTan[x] - (3*ArcTan[x]^2)/2 - (1/2)*x^2*ArcTan[x]^2 - (3/2)*Log[1 + x^2] - x*ArcTan[x]*Log[1 + x^2] + (1/2)*(1 + x^2)*ArcTan[x]^2*Log[1 + x^2] + (1/4)*Log[1 + x^2]^2"),
    (47, "ArcTan[x*Sqrt[1 + x^2]]", "x*ArcTan[x*Sqrt[1 + x^2]] + (1/2)*ArcTan[Sqrt[3] - 2*Sqrt[1 + x^2]] - (1/2)*ArcTan[Sqrt[3] + 2*Sqrt[1 + x^2]] - (1/4)*Sqrt[3]*Log[2 + x^2 - Sqrt[3]*Sqrt[1 + x^2]] + (1/4)*Sqrt[3]*Log[2 + x^2 + Sqrt[3]*Sqrt[1 + x^2]]"),
    (48, "ArcTan[Sqrt[x + 1] - Sqrt[x]]", "Sqrt[x]/2 + (1 + x)*ArcTan[Sqrt[1 + x] - Sqrt[x]]"),
    (49, "ArcSin[x/Sqrt[1 - x^2]]", "x*ArcSin[x/Sqrt[1 - x^2]] + ArcTan[Sqrt[1 - 2*x^2]]"),
    (50, "ArcTan[x*Sqrt[1 - x^2]]", "x*ArcTan[x*Sqrt[1 - x^2]] - Sqrt[(1/2)*(1 + Sqrt[5])]*ArcTan[Sqrt[(1/2)*(1 + Sqrt[5])]*Sqrt[1 - x^2]] + Sqrt[(1/2)*(-1 + Sqrt[5])]*ArcTanh[Sqrt[(1/2)*(-1 + Sqrt[5])]*Sqrt[1 - x^2]]"),
];

/// Pick an open real interval `xs` on which `integrand` is strictly real-valued.
fn choose_real_domain(integrand: &Expr) -> &'static [f64] {
    let intervals: &[&[f64]] = &[
        &[0.23, 0.37, 0.53], // (0, 1/sqrt(2))
        &[1.19, 1.31, 1.43], // (1, pi/2)
    ];
    for &iv in intervals {
        let all_real = iv.iter().all(|&xv| {
            integrand
                .eval_complex(Complex64::new(xv, 0.0))
                .map(|v| v.is_finite() && v.im.abs() < 1e-10)
                .unwrap_or(false)
        });
        if all_real {
            return iv;
        }
    }
    panic!("No real open interval found for integrand {}", integrand);
}

#[test]
fn test_charlwood_all_50_reference_antiderivatives_valid() {
    assert_eq!(CHARLWOOD_50.len(), 50);
    let h = 1e-7;
    for &(id, integrand_src, reference_src) in CHARLWOOD_50 {
        let f = parse_expr(integrand_src, InputFormat::Mathematica)
            .unwrap_or_else(|e| panic!("Failed to parse Charlwood #{} integrand {}: {}", id, integrand_src, e));
        let ref_anti = parse_expr(reference_src, InputFormat::Mathematica)
            .unwrap_or_else(|e| panic!("Failed to parse Charlwood #{} reference {}: {}", id, reference_src, e));

        let domain = choose_real_domain(&f);
        for &xv in domain {
            let fv = f.eval_complex(Complex64::new(xv, 0.0)).unwrap();
            let rp = ref_anti.eval_complex(Complex64::new(xv + h, 0.0)).unwrap();
            let rm = ref_anti.eval_complex(Complex64::new(xv - h, 0.0)).unwrap();
            let d_ref = Complex64::new((rp.re - rm.re) / (2.0 * h), (rp.im - rm.im) / (2.0 * h));
            let err = d_ref.sub(fv).norm();
            assert!(
                err < 1e-5 * (1.0 + fv.norm()),
                "Charlwood reference derivative mismatch on #{} at x={}: err={}",
                id,
                xv,
                err
            );
        }
    }
}

#[test]
fn test_charlwood_all_50_problems_integrate_and_match_reference() {
    let h = 1e-7;
    let mut solved_count = 0usize;

    for &(id, integrand_src, reference_src) in CHARLWOOD_50 {
        let f = parse_expr(integrand_src, InputFormat::Mathematica).unwrap();
        let ref_anti = parse_expr(reference_src, InputFormat::Mathematica).unwrap();
        let domain = choose_real_domain(&f);

        let report = integrate_str(integrand_src, InputFormat::Mathematica)
            .unwrap_or_else(|e| panic!("Parse error on Charlwood #{}: {}", id, e));

        let (anti_expr, anti_eml_str) = match report {
            IntegrationReport::Integrable {
                verified,
                antiderivative_expr,
                antiderivative_eml,
                ..
            } => {
                assert!(
                    verified,
                    "Internal derivative verification flag false on Charlwood #{} ({})",
                    id, integrand_src
                );
                (antiderivative_expr, antiderivative_eml)
            }
            other => {
                panic!(
                    "Expected Charlwood #{} ({}) to be ELEMENTARY_INTEGRABLE, got {:?}",
                    id, integrand_src, other
                );
            }
        };

        // 1. Direct finite-difference derivative check against Charlwood's original Mathematica integrand
        // 2. Constant-difference check `F_ours(x) - F_Charlwood(x) == const` across all points in `domain`
        // 3. Synthesized DLX EML tree check `eval(anti_eml, x) == eval(anti_expr, x)` (when inline EML without `let` bindings)
        let mut diffs_vs_ref = Vec::with_capacity(domain.len());
        for &xv in domain {
            let z = Complex64::new(xv, 0.0);
            let fv = f.eval_complex(z).unwrap();
            let ap = anti_expr.eval_complex(Complex64::new(xv + h, 0.0)).unwrap();
            let am = anti_expr.eval_complex(Complex64::new(xv - h, 0.0)).unwrap();
            let d_ours = Complex64::new((ap.re - am.re) / (2.0 * h), (ap.im - am.im) / (2.0 * h));
            let err = d_ours.sub(fv).norm();
            assert!(
                err < 1e-4 * (1.0 + fv.norm()),
                "Derivative mismatch on Charlwood #{} ({}) at x={}: d_ours={:?}, f={:?}, err={}",
                id,
                integrand_src,
                xv,
                d_ours,
                fv,
                err
            );

            let v_ours = anti_expr.eval_complex(z).unwrap();
            let v_ref = ref_anti.eval_complex(z).unwrap();
            diffs_vs_ref.push(v_ours.sub(v_ref));
        }

        let c0 = diffs_vs_ref[0];
        for (idx, &ck) in diffs_vs_ref.iter().enumerate().skip(1) {
            let drift = ck.sub(c0).norm();
            assert!(
                drift < 1e-5 * (1.0 + c0.norm()),
                "Integration constant drift vs Charlwood reference on #{} ({}) between x={} and x={}: c0={:?}, ck={:?}, drift={}",
                id,
                integrand_src,
                domain[0],
                domain[idx],
                c0,
                ck,
                drift
            );
        }

        // 3. Synthesize `anti_expr` into a minimal-gate Odrzywolek EML DAG `{1, x, eml}` via Knuth's DLX
        //    (`synthesize_eml_dlx`) and verify directly that the DLX-synthesized EML DAG's derivative equals `f(z)`!
        let dlx_res = synthesize_eml_dlx(&anti_expr);
        let dag = &dlx_res.dag;
        let root = dlx_res.root;
        for &xv in domain {
            let z_off = Complex64::new(xv, 1e-5);
            let fz = f.eval_complex(z_off).unwrap();
            let _v_dag = dag.eval_complex(root, z_off).unwrap_or_else(|| {
                panic!(
                    "DLX EML DAG eval returned None on Charlwood #{} at z={:?} for expr={}",
                    id,
                    z_off,
                    anti_expr.to_mathematica()
                )
            });
            let dp = dag.eval_complex(root, Complex64::new(xv + h, 1e-5)).unwrap();
            let dm = dag.eval_complex(root, Complex64::new(xv - h, 1e-5)).unwrap();
            let d_eml = Complex64::new((dp.re - dm.re) / (2.0 * h), (dp.im - dm.im) / (2.0 * h));
            let d_err = d_eml.sub(fz).norm();
            assert!(
                d_err < 1e-4 * (1.0 + fz.norm()),
                "DLX EML DAG derivative mismatch on Charlwood #{} at z={:?}: d_eml={:?}, f={:?}, err={}",
                id,
                z_off,
                d_eml,
                fz,
                d_err
            );
        }
        assert!(!anti_eml_str.is_empty());

        solved_count += 1;
    }

    assert_eq!(solved_count, 50, "Expected all 50/50 Charlwood problems to pass");
}
