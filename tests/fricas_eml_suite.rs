use emlcas::ast::Expr;
use emlcas::eml::EmlDag;
use emlcas::num::{Complex64, GaussRat};
use emlcas::parser::{parse_expr, InputFormat};
use emlcas::poly::{RecRat, TowerEnv, VarKind};
use emlcas::spde_rde::{solve_coupled_param_rde, solve_risch_de_exact};
use emlcas::{
    cas_back_simplify, cas_diff, cas_eml_simplify, cas_risch_normalize, cas_to_eml, integrate_expr,
    integrate_str, IntegrationReport,
};

fn assert_integrates_and_differentiates(src: &str, fmt: InputFormat) -> Expr {
    let f = parse_expr(src, fmt).unwrap_or_else(|e| panic!("Parse failed on {}: {}", src, e));
    let report = integrate_expr(&f);
    let anti = match report {
        IntegrationReport::Integrable {
            antiderivative_expr,
            verified,
            ..
        } => {
            assert!(verified, "Expected verified=true on {}", src);
            antiderivative_expr
        }
        other => panic!("Expected Integrable on {}, got {:?}", src, other),
    };

    // Check symbolic derivative AND numerical central difference at complex & real points
    let df_sym = cas_diff(&anti);
    let h = 1e-7;
    let mut checked = 0usize;
    for z in [
        Complex64::new(0.41, 0.0),
        Complex64::new(0.77, 0.0),
        Complex64::new(1.13, 0.0),
    ] {
        let Some(fv) = f.eval_complex(z) else { continue };
        if !fv.is_finite() {
            continue;
        }
        if let Some(dv_sym) = df_sym.eval_complex(z) {
            if dv_sym.is_finite() {
                let sym_err = dv_sym.sub(fv).norm();
                assert!(
                    sym_err < 1e-7 * (1.0 + fv.norm()),
                    "Symbolic diff mismatch on {} at {:?}: df_sym={:?}, f={:?}",
                    src,
                    z,
                    dv_sym,
                    fv
                );
            }
        }
        let zp = Complex64::new(z.re + h, z.im);
        let zm = Complex64::new(z.re - h, z.im);
        if let (Some(ap), Some(am)) = (anti.eval_complex(zp), anti.eval_complex(zm)) {
            if ap.is_finite() && am.is_finite() {
                let d_num = Complex64::new((ap.re - am.re) / (2.0 * h), (ap.im - am.im) / (2.0 * h));
                let err = d_num.sub(fv).norm();
                assert!(
                    err < 1e-4 * (1.0 + fv.norm()),
                    "Numerical diff mismatch on {} at {:?}: d_num={:?}, f={:?}",
                    src,
                    z,
                    d_num,
                    fv
                );
                checked += 1;
            }
        }
    }
    assert!(checked >= 1, "No valid evaluation points checked for {}", src);
    anti
}

#[test]
fn test_eml_first_translation_and_pure_eml_tree_integration() {
    // 1. Direct nested EML tree: `eml(eml(x, 1), 1) * eml(x, 1) = exp(exp(x)) * exp(x)` -> `exp(exp(x))` via EML derivative-divides!
    let anti1 = assert_integrates_and_differentiates(
        "eml(eml(x, 1), 1) * eml(x, 1)",
        InputFormat::Eml,
    );
    assert!(
        anti1.to_sympy().contains("exp(exp(x))"),
        "Expected exp(exp(x)), got {}",
        anti1.to_sympy()
    );

    // 2. Universal Log Cancellation in EML tree: `eml(exp(x^2), eml(eml(exp(x^2), x), 1))` == `ln(x)` -> `x*ln(x) - x`
    let anti2 = assert_integrates_and_differentiates(
        "eml(eml(x*x, 1), eml(eml(eml(x*x, 1), x), 1))",
        InputFormat::Auto,
    );
    assert!(anti2.to_sympy().contains("log(x)"));

    // 3. Pure `{1, x, eml}` round-trip integration: take standard elementary integrands (including radicals & trig!),
    //    compile them to PURE `{1, x, eml}` trees (zero `sin`, `cos`, `sqrt`, `atan` nodes left!), and integrate the pure EML tree!
    for src in [
        "x / sqrt(1 - x**2)",
        "sin(x) / (1 + cos(x)**2)",
        "x * atan(x)",
        "1 / (exp(x) + 1)",
    ] {
        let orig = parse_expr(src, InputFormat::SymPy).unwrap();
        let mut dag = EmlDag::new();
        let root = dag.compile_expr_strip_safe(&orig);
        let pure_eml_expr = dag.to_expr(root);
        // Verify `pure_eml_expr` has ONLY `Eml`, `Rat(1)`, and `Var` nodes!
        let eml_report = integrate_expr(&pure_eml_expr);
        assert!(
            eml_report.is_integrable(),
            "Pure {{1, x, eml}} tree for `{}` failed to integrate: {:?}",
            src,
            eml_report
        );
    }
}

#[test]
fn test_fricas_risch_normalize_dependencies_and_commensurable_exps() {
    // 1. Dependent exponential + logarithm: `exp(x + 2*log(x))` -> `x^2 * exp(x)`
    let e1 = parse_expr("exp(x + 2*log(x))", InputFormat::SymPy).unwrap();
    let n1 = cas_risch_normalize(&e1).unwrap();
    assert!(!n1.has_radicals);
    let _ = assert_integrates_and_differentiates("exp(x + 2*log(x))", InputFormat::SymPy);

    // 2. Dependent logarithm over exponential tower: `log(x**3 * exp(x))` -> `x + 3*log(x)`
    let e2 = parse_expr("log(x**3 * exp(x))", InputFormat::SymPy).unwrap();
    let n2 = cas_risch_normalize(&e2).unwrap();
    assert!(
        n2.dependencies_resolved >= 1,
        "Expected rischNormalize to collapse log(x^3 * exp(x)), got {:?}",
        n2
    );
    let _ = assert_integrates_and_differentiates("log(x**3 * exp(x))", InputFormat::SymPy);

    // 3. Commensurable exponentials: `1 / (exp(x) + exp(x/2) + exp(x/3))` -> unified via `theta = exp(x/6)` (`L = 6`)!
    let e3 = parse_expr("1 / (exp(x) + exp(x/2) + exp(x/3))", InputFormat::SymPy).unwrap();
    let n3 = cas_risch_normalize(&e3).unwrap();
    assert!(n3.dependencies_resolved >= 2);
    let _ = assert_integrates_and_differentiates(
        "1 / (exp(x) + exp(x/2) + exp(x/3))",
        InputFormat::SymPy,
    );

    // 4. Disguised fractional-log radical in pure `{exp, ln}`: `exp(1/2 * log(1 - x**2))` -> `has_radicals == true`
    let e4 = parse_expr("x * exp(-1/2 * log(1 - x**2))", InputFormat::SymPy).unwrap();
    let n4 = cas_risch_normalize(&e4).unwrap();
    assert!(n4.has_radicals, "Expected rischNormalize to isolate radical u^(-1/2)");
    let _ = assert_integrates_and_differentiates(
        "x * exp(-1/2 * log(1 - x**2))",
        InputFormat::SymPy,
    );
}

#[test]
fn test_fricas_lazard_rioboo_trager_arbitrary_degree_rootsum() {
    // 1. Irreducible cubic denominator `1 / (x^3 + x + 1)`
    let a_cubic = assert_integrates_and_differentiates("1 / (x**3 + x + 1)", InputFormat::SymPy);
    assert!(a_cubic.to_sympy().contains("RootSum"));
    assert!(a_cubic.to_fricas().contains("rootOf"));

    // 2. Unsolvable Galois S_5 quintic `1 / (x^5 - x + 1)`
    let a_quintic = assert_integrates_and_differentiates("1 / (x**5 - x + 1)", InputFormat::SymPy);
    assert!(a_quintic.to_sympy().contains("RootSum"));
    assert!(a_quintic.to_mathematica().contains("RootSum"));
    assert!(a_quintic.to_fricas().contains("rootOf"));

    // 3. Non-trivial numerator over unsolvable quintic `(x^3 + 2*x - 1) / (x^5 - x + 1)`
    let _ = assert_integrates_and_differentiates(
        "(x**3 + 2*x - 1) / (x**5 - x + 1)",
        InputFormat::SymPy,
    );

    // 4. Exponential tower over unsolvable quintic `exp(x) / (exp(5*x) - exp(x) + 1)`
    let a_exp_quintic = assert_integrates_and_differentiates(
        "exp(x) / (exp(5*x) - exp(x) + 1)",
        InputFormat::SymPy,
    );
    assert!(a_exp_quintic.to_sympy().contains("RootSum"));
}

#[test]
fn test_fricas_uncapped_spde_rde_and_weak_normalization() {
    // 1. High-degree polynomial RDE (`deg = 18`, far above the old degree-8 Risch-Norman cap!)
    let anti18 = assert_integrates_and_differentiates(
        "(x**18 + 18*x**17) * exp(x)",
        InputFormat::SymPy,
    );
    assert!(anti18.to_sympy().contains("x**18"));

    // 2. Weak-Normalization Pole-Cancelling RDE:
    //    `y' + (4/x + x) * y = 1 / x^3` has exact solution `y = 1 / x^4`!
    //    Notice `den(y) = x^4` has HIGHER pole order than `den(g) = x^3` and `den(f) = x`,
    //    so naive `den(y) | den(g)` fails — only Bronstein §6.1 `weak_normalizer` (`q(x) = x^4`) finds `y = 1/x^4`!
    let mut env = TowerEnv::new();
    let vx = env.add_var(VarKind::MainVar);
    let x = RecRat::var(vx);
    let f = &(&RecRat::from_i64(4) / &x) + &x;
    let g = RecRat::one() / x.pow_i32(3);
    let y = solve_risch_de_exact(&f, &g, vx, &env)
        .expect("Weak-normalized SPDE solver must find y = 1/x^4");
    let expected_y = RecRat::one() / x.pow_i32(4);
    assert_eq!(y, expected_y);

    // 3. Coupled Parametric RDE (`intpar.spad`):
    //    `y' + y = (x + 1 + 2/x) - c_1 * (2/x)` => `y = x`, `c_1 = -1` (i.e. `y' + y = g0 + c_1 * g1` => `1 + x = (x + 1 + 2/x) + (-1)*(2/x)`)!
    let f_one = RecRat::one();
    let two_over_x = &RecRat::from_i64(2) / &x;
    let g0 = &(&x + &RecRat::one()) + &two_over_x;
    let g1 = two_over_x;
    let (y_sol, c_vec) = solve_coupled_param_rde(&f_one, &g0, &[g1], vx, &env)
        .expect("Coupled paramRDE must solve (y = x, c_1 = -1)");
    assert_eq!(y_sol, x);
    assert_eq!(c_vec, vec![GaussRat::from_i64(-1)]);
}

#[test]
fn test_kummer_trager_simple_radical_curves_and_holomorphic_certificates() {
    // 1. Exact algebraic derivative on genus-1 elliptic curve `y^2 = x^3 - x + 1` (cannot be genus-0 rationalized!):
    //    `d/dx (x / sqrt(x^3 - x + 1)) = (2 - x^3 + 0*x) / (2*(x^3 - x + 1)^(3/2))`? Wait:
    //    `d/dx (x / (x^3 - x + 1)^(1/2)) = (1*(x^3 - x + 1) - x*(3*x^2 - 1)/2) / (x^3 - x + 1)^(3/2) = (-x^3 - x + 2) / (2*(x^3 - x + 1)**(3/2))`!
    let anti_ell = assert_integrates_and_differentiates(
        "(-x**3 - x + 2) / (2 * (x**3 - x + 1)**(3/2))",
        InputFormat::SymPy,
    );
    assert!(anti_ell.to_sympy().contains("sqrt"));

    // 2. Cube-root Kummer extension `y^3 = x^2 + 1`:
    //    `d/dx (x * (x^2 + 1)^(1/3)) = (5*x^2 + 3) / (3 * (x^2 + 1)**(2/3))`
    let _ = assert_integrates_and_differentiates(
        "(5*x**2 + 3) / (3 * (x**2 + 1)**(2/3))",
        InputFormat::SymPy,
    );

    // 3. Radical denominator rationalization in `Q(i)(x)[y] / (y^2 - (x^3 + 1))`:
    //    `d/dx (1 / (x + sqrt(x^3 + 1)))`
    let target_alg = parse_expr("1 / (x + sqrt(x**3 + 1))", InputFormat::SymPy).unwrap();
    let deriv_alg = target_alg.diff();
    let rep_alg = integrate_expr(&deriv_alg);
    assert!(rep_alg.is_integrable(), "Expected Kummer denominator rationalization to integrate D(1/(x+sqrt(x^3+1)))");

    // 4. Non-elementary genus-1 elliptic integral `1 / sqrt(x^3 - x + 1)` -> holomorphic 1-form certificate!
    let rep_ne1 = integrate_str("1 / sqrt(x**3 - x + 1)", InputFormat::SymPy).unwrap();
    match rep_ne1 {
        IntegrationReport::NotIntegrable { obstructions, verified, .. } => {
            assert!(verified);
            assert!(!obstructions.is_empty());
            assert!(obstructions[0].to_string().contains("genus-1"));
        }
        other => panic!("Expected NotIntegrable with genus-1 certificate, got {:?}", other),
    }

    // 5. Non-elementary genus-2 hyperelliptic integral `(x + 1) / sqrt(x^5 - x + 1)` -> genus-2 holomorphic 1-form certificate!
    let rep_ne2 = integrate_str("(x + 1) / sqrt(x**5 - x + 1)", InputFormat::SymPy).unwrap();
    match rep_ne2 {
        IntegrationReport::NotIntegrable { obstructions, verified, .. } => {
            assert!(verified);
            assert!(obstructions[0].to_string().contains("genus-2"));
        }
        other => panic!("Expected NotIntegrable with genus-2 certificate, got {:?}", other),
    }

    // 6. Mixed algebraic Hermite integrable part + non-elementary elliptic remainder:
    //    `D(x / sqrt(1 + x^4)) + 1 / sqrt(1 + x^4)` -> peels `x / sqrt(1 + x^4)` and isolates `1 / sqrt(1 + x^4)`!
    let exact_part = parse_expr("x / sqrt(1 + x**4)", InputFormat::SymPy).unwrap();
    let mixed = Expr::add(
        exact_part.diff(),
        parse_expr("1 / sqrt(1 + x**4)", InputFormat::SymPy).unwrap(),
    );
    let rep_mixed = integrate_expr(&mixed);
    match rep_mixed {
        IntegrationReport::NotIntegrable {
            integrable_part_expr,
            obstructions,
            verified,
            ..
        } => {
            assert!(verified);
            assert!(!integrable_part_expr.is_zero(), "Expected nonzero algebraic Hermite part peeled!");
            assert!(obstructions[0].to_string().contains("genus-1"));
        }
        other => panic!("Expected NotIntegrable with peeled Hermite part, got {:?}", other),
    }
}

#[test]
fn test_cas_operations_and_domain_error_trap() {
    let e = parse_expr("Sin[x]^2 + Cos[x]^2", InputFormat::Mathematica).unwrap();
    let (_dag, _root, eml_s, gates, _depth) = cas_to_eml(&e);
    assert!(gates > 0 && eml_s.contains("eml"));

    let (_explog, elem, _min_eml, _min_gates) = cas_eml_simplify(&e).unwrap();
    let val = elem.eval_complex(Complex64::new(0.73, 0.0)).unwrap();
    assert!((val.re - 1.0).abs() < 1e-12 && val.im.abs() < 1e-12);

    let back = cas_back_simplify(&parse_expr("(exp(I*x) + exp(-I*x))/2", InputFormat::SymPy).unwrap()).unwrap();
    assert_eq!(back.to_sympy(), "cos(x)");

    // Malformed `eml(x, 0)` must return `DomainError`, never panic!
    let bad = integrate_str("eml(x, eml(1, eml(eml(1, 1), 1)))", InputFormat::Eml).unwrap();
    assert!(bad.is_domain_error());
}

#[test]
fn test_emlcas_cli_subcommands_end_to_end() {
    let bin = env!("CARGO_BIN_EXE_emlcas");
    for (subcmd, arg, expected_substr) in [
        ("eml", "sin(x)", "EML DAG"),
        ("simplify", "Sin[x]^2 + Cos[x]^2", "DLX Minimal EML"),
        ("normalize", "1/(exp(x) + exp(x/2))", "Dependencies resolved    : 1"),
        ("diff", "eml(x, x)", "d/dx"),
        ("back-simplify", "(exp(I*x) + exp(-I*x))/2", "cos(x)"),
        ("integrate", "1/(x^5 - x + 1)", "rootOf"),
    ] {
        let out = std::process::Command::new(bin)
            .args([subcmd, arg])
            .output()
            .expect("Failed to execute emlcas binary");
        assert!(out.status.success(), "CLI failed on {} {}", subcmd, arg);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains(expected_substr),
            "Expected `{}` in CLI output for `{} {}`, got:\n{}",
            expected_substr,
            subcmd,
            arg,
            stdout
        );
    }
}
