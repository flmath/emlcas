use std::env;
use std::io::{self, BufRead, Write};
use emlcas::parser::{parse_expr, InputFormat};
use emlcas::{
    cas_back_simplify, cas_diff, cas_eml_simplify, cas_risch_normalize, cas_to_eml, integrate_expr,
    IntegrationReport,
};

fn print_usage() {
    println!("emlcas 0.1.0 (GPL-3.0) — EML-First + Simplified-FriCAS Symbolic Integration CAS");
    println!();
    println!("Usage:");
    println!("  emlcas                          Start interactive emlcas> REPL");
    println!("  emlcas integrate \"<expr>\"       Integrate via EML simplification + Simplified-FriCAS exp/ln Risch");
    println!("  emlcas eml \"<expr>\"             Translate expression into pure {{1, x, eml}} tree/DAG (eml-parse)");
    println!("  emlcas simplify \"<expr>\"        Simplify via EML rules + 7-rule dissolution + DLX circuit synthesis");
    println!("  emlcas normalize \"<expr>\"       Run EML lowering + FriCAS rischNormalize over {{exp, ln}}");
    println!("  emlcas diff \"<expr>\"            Exact symbolic differentiation d/dx");
    println!("  emlcas back-simplify \"<expr>\"   Reconstruct standard real elementary functions from EML / exp-log");
    println!();
    println!("Accepts Mathematica InputForm/FullForm, SymPy syntax, and raw eml(L, R) trees.");
}

fn run_command_line(cmd: &str, expr_src: &str) {
    let expr = match parse_expr(expr_src, InputFormat::Auto) {
        Ok(e) => e,
        Err(err) => {
            eprintln!("PARSE_ERROR: {}", err);
            return;
        }
    };

    match cmd {
        "eml" | "eml-parse" | ":eml" => {
            let (_dag, _root, eml_str, gates, depth) = cas_to_eml(&expr);
            println!("Input (SymPy)      : {}", expr.to_sympy());
            println!("Input (Mathematica): {}", expr.to_mathematica());
            println!("Pure {{exp, ln}}     : {}", expr.lower_to_strict_explog().to_sympy());
            println!("EML DAG ({{1,x,eml}}): {}  [{} gates, depth {}]", eml_str, gates, depth);
        }
        "simplify" | "eml-simplify" | ":simplify" => match cas_eml_simplify(&expr) {
            Ok((explog, elem, min_eml, gates)) => {
                println!("Dissolved {{exp,ln}}: {}", explog.to_sympy());
                println!("Elementary (SymPy) : {}", elem.to_sympy());
                println!("Elementary (MMA)   : {}", elem.to_mathematica());
                println!("DLX Minimal EML    : {}  [{} gates]", min_eml, gates);
            }
            Err(e) => println!("{}", e),
        },
        "normalize" | "rischNormalize" | "risch-normalize" | ":normalize" => {
            match cas_risch_normalize(&expr) {
                Ok(norm) => {
                    println!("rischNormalize ({{exp,ln}}): {}", norm.expr.to_sympy());
                    println!("FriCAS syntax            : {}", norm.expr.to_fricas());
                    println!("Dependencies resolved    : {}", norm.dependencies_resolved);
                    println!("Isolated radicals (u^p/q): {}", norm.has_radicals);
                }
                Err(e) => println!("{}", e),
            }
        }
        "diff" | ":diff" => {
            let d = cas_diff(&expr);
            println!("d/dx (SymPy)      : {}", d.to_sympy());
            println!("d/dx (Mathematica): {}", d.to_mathematica());
            println!("d/dx (FriCAS)     : {}", d.to_fricas());
        }
        "back-simplify" | "back" | ":back" => match cas_back_simplify(&expr) {
            Ok(elem) => {
                println!("Elementary (SymPy)      : {}", elem.to_sympy());
                println!("Elementary (Mathematica): {}", elem.to_mathematica());
                println!("Elementary (FriCAS)     : {}", elem.to_fricas());
            }
            Err(e) => println!("{}", e),
        },
        "integrate" | "int" | ":integrate" | ":int" => {
            let report = integrate_expr(&expr);
            print_integration_report(&report);
        }
        _ => {
            eprintln!("Unknown command '{}'. Run `emlcas --help` for usage.", cmd);
        }
    }
}

fn print_integration_report(report: &IntegrationReport) {
    match report {
        IntegrationReport::DomainError { message } => {
            println!("Status             : DOMAIN_ERROR");
            println!("Reason             : {}", message);
        }
        IntegrationReport::Integrable {
            input_eml,
            input_eml_dag_gates,
            input_eml_depth,
            explog_simplified_expr,
            risch_normalized_expr,
            dependencies_resolved,
            antiderivative_expr,
            antiderivative_eml,
            antiderivative_eml_dag_gates,
            antiderivative_eml_depth,
            dlx_tiles_used,
            verified,
            ..
        } => {
            println!("Status             : INTEGRABLE (verified={})", verified);
            println!(
                "Input EML          : {}  [{} gates, depth {}]",
                input_eml, input_eml_dag_gates, input_eml_depth
            );
            println!("EML -> {{exp, ln}}   : {}", explog_simplified_expr.to_sympy());
            println!(
                "rischNormalize     : {}  (resolved={})",
                risch_normalized_expr.to_sympy(),
                dependencies_resolved
            );
            println!("Antideriv (SymPy)  : {}", antiderivative_expr.to_sympy());
            println!("Antideriv (MMA)    : {}", antiderivative_expr.to_mathematica());
            println!("Antideriv (FriCAS) : {}", antiderivative_expr.to_fricas());
            println!(
                "Antideriv EML (DLX): {}  [{} gates, depth {}, {} DLX tiles]",
                antiderivative_eml,
                antiderivative_eml_dag_gates,
                antiderivative_eml_depth,
                dlx_tiles_used
            );
        }
        IntegrationReport::NotIntegrable {
            input_eml,
            input_eml_dag_gates,
            input_eml_depth,
            risch_normalized_expr,
            dependencies_resolved,
            integrable_part_expr,
            irreducible_kernel_expr,
            obstructions,
            verified,
            ..
        } => {
            println!("Status             : NOT_ELEMENTARY_INTEGRABLE (verified={})", verified);
            println!(
                "Input EML          : {}  [{} gates, depth {}]",
                input_eml, input_eml_dag_gates, input_eml_depth
            );
            println!(
                "rischNormalize     : {}  (resolved={})",
                risch_normalized_expr.to_sympy(),
                dependencies_resolved
            );
            println!("Integrable Part    : {}", integrable_part_expr.to_sympy());
            println!("Irreducible Kernel : Integral({}, x)", irreducible_kernel_expr.to_sympy());
            for (idx, obs) in obstructions.iter().enumerate() {
                println!("Obstruction [{}]    : {}", idx + 1, obs);
            }
        }
    }
}

fn run_repl() {
    println!("emlcas 0.1.0 (GPL-3.0) — Interactive EML + Simplified-FriCAS Session");
    println!("Commands: :eml <e> | :simplify <e> | :normalize <e> | :diff <e> | :back <e> | :int <e> | :quit");
    println!("(Typing an expression directly defaults to `:int <e>`.)");
    let stdin = io::stdin();
    let mut stdout = io::stdout();
    loop {
        print!("emlcas> ");
        if stdout.flush().is_err() {
            break;
        }
        let mut line = String::new();
        match stdin.lock().read_line(&mut line) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if matches!(trimmed, ":q" | ":quit" | "quit" | "exit") {
            break;
        }
        if matches!(trimmed, ":h" | ":help" | "help") {
            print_usage();
            continue;
        }
        if trimmed.starts_with(':') {
            if let Some((cmd, rest)) = trimmed.split_once(char::is_whitespace) {
                run_command_line(cmd, rest.trim());
            } else {
                eprintln!("Expected expression after '{}'", trimmed);
            }
        } else {
            run_command_line("integrate", trimmed);
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || (args.len() == 1 && args[0] == "repl") {
        run_repl();
        return;
    }
    if args.len() == 1 && matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }
    if args.len() == 1 {
        // Convenience: `emlcas "sin(x)"` integrates directly
        run_command_line("integrate", &args[0]);
        return;
    }
    let cmd = &args[0];
    let expr_src = args[1..].join(" ");
    run_command_line(cmd, &expr_src);
}
