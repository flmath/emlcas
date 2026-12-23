pub mod algebraic;
pub mod ast;
pub mod dlx;
pub mod elementary;
pub mod eml;
pub mod eml_transform;
pub mod lrt;
pub mod num;
pub mod parser;
pub mod poly;
pub mod radical_alg;
pub mod risch;
pub mod risch_normalize;
pub mod simplify;
pub mod spde_rde;

use algebraic::verify_on_real_domain;
use ast::Expr;
use dlx::synthesize_eml_dlx;
use elementary::{to_elementary_antiderivative, to_elementary_value};
use eml::EmlDag;
use eml_transform::{prepare_eml_tree, try_eml_tree_derivative_divides};
use parser::{parse_expr, InputFormat, ParseError};
use radical_alg::{integrate_radical_or_curve, RadicalOutcome};
use risch::{dissolve_expr, verify_decomposition_numerically, LiouvilleObstruction};
use risch_normalize::{risch_normalize, NormalizedExpr};
use simplify::SimplifyError;

/// Complete integration report returned by `emlcas`.
#[derive(Clone, Debug)]
pub enum IntegrationReport {
    DomainError {
        message: String,
    },
    Integrable {
        input_expr: Expr,
        input_eml: String,
        input_eml_dag_gates: usize,
        input_eml_depth: usize,
        explog_simplified_expr: Expr,
        risch_normalized_expr: Expr,
        dependencies_resolved: usize,
        antiderivative_expr: Expr,
        antiderivative_eml: String,
        antiderivative_eml_dag_gates: usize,
        antiderivative_eml_depth: usize,
        dlx_tiles_used: usize,
        verified: bool,
    },
    NotIntegrable {
        input_expr: Expr,
        input_eml: String,
        input_eml_dag_gates: usize,
        input_eml_depth: usize,
        explog_simplified_expr: Expr,
        risch_normalized_expr: Expr,
        dependencies_resolved: usize,
        integrable_part_expr: Expr,
        integrable_part_eml: String,
        irreducible_kernel_expr: Expr,
        obstructions: Vec<LiouvilleObstruction>,
        verified: bool,
    },
}

impl IntegrationReport {
    pub fn is_integrable(&self) -> bool {
        matches!(self, IntegrationReport::Integrable { .. })
    }

    pub fn is_not_integrable(&self) -> bool {
        matches!(self, IntegrationReport::NotIntegrable { .. })
    }

    pub fn is_domain_error(&self) -> bool {
        matches!(self, IntegrationReport::DomainError { .. })
    }
}

/// CAS Operation 1 (`eml-parse`): Translate any expression into a pure `{1, x, eml}` DAG.
pub fn cas_to_eml(expr: &Expr) -> (EmlDag, usize, String, usize, usize) {
    let mut dag = EmlDag::new();
    let root = dag.compile_expr_strip_safe(expr);
    let formatted = dag.format_eml(root, 48);
    let gates = dag.dag_gate_count(root);
    let depth = dag.depth(root);
    (dag, root, formatted, gates, depth)
}

/// CAS Operation 2 (`eml-simplify`): Simplify via EML tree identities + 7-rule dissolution + DLX re-synthesis.
pub fn cas_eml_simplify(expr: &Expr) -> Result<(Expr, Expr, String, usize), SimplifyError> {
    let prep = prepare_eml_tree(expr)?;
    let elem = to_elementary_value(&prep.explog_expr);
    let dlx = synthesize_eml_dlx(&elem);
    let min_eml = dlx.dag.format_eml(dlx.root, 48);
    let gates = dlx.dag.dag_gate_count(dlx.root);
    Ok((prep.explog_expr, elem, min_eml, gates))
}

/// CAS Operation 3 (`diff`): Exact symbolic derivative (followed by lightweight elementary cleanup).
pub fn cas_diff(expr: &Expr) -> Expr {
    expr.diff()
}

/// CAS Operation 4 (`rischNormalize`): Translate through EML simplification into FriCAS `rischNormalize`.
pub fn cas_risch_normalize(expr: &Expr) -> Result<NormalizedExpr, SimplifyError> {
    let prep = prepare_eml_tree(expr)?;
    Ok(risch_normalize(&prep.explog_expr))
}

/// CAS Operation 5 (`back-simplify`): Reconstruct clean real elementary functions from EML or `{exp, ln}`.
pub fn cas_back_simplify(expr: &Expr) -> Result<Expr, SimplifyError> {
    let prep = prepare_eml_tree(expr)?;
    Ok(to_elementary_value(&prep.explog_expr))
}

/// Parse an expression in Mathematica, SymPy, or EML format and run the full `emlcas` pipeline.
pub fn integrate_str(input: &str, format: InputFormat) -> Result<IntegrationReport, ParseError> {
    let expr = parse_expr(input, format)?;
    Ok(integrate_expr(&expr))
}

/// Run the 5-stage `emlcas` (EML Tree Simplification + Simplified-FriCAS `exp`/`ln` Risch) pipeline.
pub fn integrate_expr(expr: &Expr) -> IntegrationReport {
    // Stage 1: Translate input to `{1, x, eml}` tree/DAG, trap `ln(0)`, dissolve EML identities,
    // and recover fractional-log exponentials `exp((p/q)*ln(u)) -> u^(p/q)`.
    let prep = match prepare_eml_tree(expr) {
        Ok(p) => p,
        Err(SimplifyError::DomainErrorLnZero { node }) => {
            return IntegrationReport::DomainError {
                message: format!(
                    "DOMAIN_ERROR: EML right branch at node #{} is identically 0 (ln(0) undefined)",
                    node
                ),
            };
        }
    };
    let input_eml = prep.dag.format_eml(prep.root, 32);
    let explog_simplified_expr = prep.explog_expr.clone();

    // Stage 2: FriCAS `rischNormalize` over `{exp, ln}` (commensurable exponentials, Q-linear Structure Theorem, radical isolation)
    let norm = risch_normalize(&explog_simplified_expr);
    let risch_normalized_expr = norm.expr.clone();
    let dependencies_resolved = norm.dependencies_resolved;

    let build_integrable_report = |raw_anti: Expr, verified_hint: bool| -> IntegrationReport {
        let elementary_anti = to_elementary_antiderivative(&raw_anti);
        let dlx = synthesize_eml_dlx(&elementary_anti);
        let anti_eml = dlx.dag.format_eml(dlx.root, 32);
        let anti_gates = dlx.dag.dag_gate_count(dlx.root);
        let anti_depth = dlx.dag.depth(dlx.root);
        let verified = verified_hint
            || verify_decomposition_numerically(&risch_normalized_expr, &elementary_anti, &Expr::zero())
            || verify_on_real_domain(expr, &elementary_anti);

        IntegrationReport::Integrable {
            input_expr: expr.clone(),
            input_eml: input_eml.clone(),
            input_eml_dag_gates: prep.raw_eml_gates,
            input_eml_depth: prep.raw_eml_depth,
            explog_simplified_expr: explog_simplified_expr.clone(),
            risch_normalized_expr: risch_normalized_expr.clone(),
            dependencies_resolved,
            antiderivative_expr: elementary_anti,
            antiderivative_eml: anti_eml,
            antiderivative_eml_dag_gates: anti_gates,
            antiderivative_eml_depth: anti_depth,
            dlx_tiles_used: dlx.tiles_selected,
            verified,
        }
    };

    // Stage 3: EML / `{exp, ln}` Tree-Level Integral Pre-Simplification (Derivative-Divides / Log-Derivative on EML subtrees)
    fn fast_inner_integrate(e: &Expr, depth: usize) -> Option<Expr> {
        if depth > 3 {
            return None;
        }
        let n = risch_normalize(e);
        if let Some(a) = try_eml_tree_derivative_divides(&n.expr, &fast_inner_integrate, depth) {
            return Some(a);
        }
        if n.has_radicals {
            if let RadicalOutcome::Integrable(a) = integrate_radical_or_curve(&n.expr) {
                return Some(a);
            }
            return None;
        }
        let dec = dissolve_expr(&n.expr);
        if dec.residual_rat.is_zero() {
            Some(dec.integrable_part)
        } else {
            None
        }
    }

    if let Some(tree_anti) =
        try_eml_tree_derivative_divides(&risch_normalized_expr, &fast_inner_integrate, 0)
    {
        return build_integrable_report(tree_anti, true);
    }

    // Stage 4a: If `rischNormalize` detected algebraic radicals `u^(p/q)` (or original AST had radicals/inverse-trig),
    // run Curve Rationalization + Kummer-Trager Simple-Radical Function Field Integration (`radical_alg.rs`)!
    // Notice we try BOTH the elementary-reconstructed view (so raw EML inputs encoding `cos(x)`/`sqrt(...)` get
    // full trig-radical rationalizations!) and the `rischNormalize` form!
    if norm.has_radicals {
        for candidate in [
            expr.clone(),
            to_elementary_value(&explog_simplified_expr),
            risch_normalized_expr.clone(),
        ] {
            match integrate_radical_or_curve(&candidate) {
                RadicalOutcome::Integrable(alg_anti) => {
                    return build_integrable_report(alg_anti, true);
                }
                RadicalOutcome::NonElementary {
                    integrable_part,
                    residual,
                    obstruction,
                } => {
                    let elem_part = to_elementary_antiderivative(&integrable_part);
                    let elem_res = to_elementary_value(&residual);
                    let part_dlx = synthesize_eml_dlx(&elem_part);
                    let part_eml = part_dlx.dag.format_eml(part_dlx.root, 32);
                    let verified =
                        verify_decomposition_numerically(&risch_normalized_expr, &elem_part, &elem_res);
                    return IntegrationReport::NotIntegrable {
                        input_expr: expr.clone(),
                        input_eml,
                        input_eml_dag_gates: prep.raw_eml_gates,
                        input_eml_depth: prep.raw_eml_depth,
                        explog_simplified_expr,
                        risch_normalized_expr,
                        dependencies_resolved,
                        integrable_part_expr: elem_part,
                        integrable_part_eml: part_eml,
                        irreducible_kernel_expr: elem_res,
                        obstructions: vec![obstruction],
                        verified,
                    };
                }
                RadicalOutcome::Unhandled => {}
            }
        }
    }

    // Stage 4b: Simplified-FriCAS Pure `{exp, ln}` Risch Engine (`rischNormalize` + Hermite + Lazard-Rioboo-Trager `RootSumLog`
    // + Weak/Normal-Denominator Rothstein SPDE/RDE + Coupled PRDE + Quotient Residual Projection)
    let decomp = dissolve_expr(&risch_normalized_expr);
    let verified = verify_decomposition_numerically(
        &risch_normalized_expr,
        &decomp.integrable_part,
        &decomp.residual_expr,
    );

    if decomp.residual_rat.is_zero() {
        build_integrable_report(decomp.integrable_part, verified)
    } else {
        let elementary_part = to_elementary_antiderivative(&decomp.integrable_part);
        let elementary_kernel = to_elementary_value(&decomp.residual_expr);
        let part_dlx = synthesize_eml_dlx(&elementary_part);
        let part_eml = part_dlx.dag.format_eml(part_dlx.root, 32);

        IntegrationReport::NotIntegrable {
            input_expr: expr.clone(),
            input_eml,
            input_eml_dag_gates: prep.raw_eml_gates,
            input_eml_depth: prep.raw_eml_depth,
            explog_simplified_expr,
            risch_normalized_expr,
            dependencies_resolved,
            integrable_part_expr: elementary_part,
            integrable_part_eml: part_eml,
            irreducible_kernel_expr: elementary_kernel,
            obstructions: decomp.obstructions,
            verified,
        }
    }
}
