# `emlcas` — EML-First + Simplified-FriCAS Symbolic Integration CAS

[![License: GPL v3](https://img.shields.io/badge/License-GPLv3-blue.svg)](https://www.gnu.org/licenses/gpl-3.0)

`emlcas` is a zero-dependency symbolic integration Computer Algebra System written in pure Rust (**GPL-3.0**). It combines **Andrzej Odrzywołek's universal EML operator** ($\operatorname{eml}(x, y) = \exp(x) - \ln(y)$) with a pure-Rust port of **FriCAS's `exp`/`ln` Risch integration core** (`rischNormalize`, Lazard–Rioboo–Trager with `RootSum`/`rootOf`, Weak/Normal-Denominator Rothstein `SPDE`/`RDE`, Coupled Parametric RDE, and Kummer–Trager Simple-Radical Function Field reduction).

---

## Core Idea: Why EML Makes a "Simplified FriCAS" Possible

In full FriCAS (`src/algebra/*.spad`), the symbolic integrator spans ~20,000+ lines of SPAD across separate engines for logarithms, exponentials, hypertangents (`tanintegrate`), inverse trigonometric functions, hyperbolics, and algebraic curves.

In `emlcas`, **every input expression** (Mathematica, SymPy, or raw `eml(L, R)`) is first translated into a uniform `{1, x, eml}` binary tree/DAG and dissolved via EML tree identities into **only two transcendental primitives (`exp` and `ln`)** over $\mathbb{Q}(i)$:

```text
Input (Mathematica / SymPy / raw EML)
   │
   ▼  Stage 1: EML Translation & Tree Dissolution (src/eml.rs, src/eml_transform.rs, src/simplify.rs)
Pure {1, x, eml} DAG ──► Universal Log Cancellation + Multiplicative Dissolution ──► Pure {exp, ln}
   │
   ▼  Stage 2: FriCAS rischNormalize (src/risch_normalize.rs)
Exact Q-linear Risch Structure Theorem over {exp, ln}:
  • Collapses dependent kernels:  exp(x + 2*ln(x)) ──► x^2 * exp(x),  ln(x^3 * exp(x)) ──► x + 3*ln(x)
  • Unifies commensurable exps:   exp(x), exp(x/2), exp(x/3) ──► powers of theta = exp(x/6)
  • Isolates disguised radicals:  exp((p/q)*ln(u)) ──► u^(p/q)  (preserves monomial independence!)
   │
   ▼  Stage 3: EML-Tree Integral Pre-Simplification (src/eml_transform.rs)
Direct derivative-divides & log-derivative reduction across {exp, ln, eml} subtrees
   │
   ▼  Stage 4: Simplified-FriCAS Core (src/lrt.rs, src/spde_rde.rs, src/radical_alg.rs, src/risch.rs)
  • Transcendental {exp, ln} Risch:
      - Hermite reduction + Full Lazard–Rioboo–Trager subresultant/dynamic-GCD logpart
        with exact `RootSum` / FriCAS `rootOf` for arbitrary degree (e.g. 1/(x^5 - x + 1))
      - Bronstein §6.1 Weak Normalizer + Normal Denominator + Rothstein SPDE + Uncapped Poly RDE
      - Coupled Parametric RDE (`intpar.spad`) & Quotient-Space RREF obstruction certificates
  • Simple-Radical & Curve Engine (when u^(p/q) is isolated by rischNormalize):
      - Genus-0 / symmetry / order-3 pseudo-elliptic curve rationalizations (50/50 Charlwood)
      - Kummer–Trager Simple-Radical Field Q(i)(x)[y]/(y^q - P(x)): radical denominator
        rationalization, exact Kummer SPDE/RDE, Trager algebraic Hermite reduction, and
        holomorphic 1-form non-elementarity certificates on genus g >= 1 curves
   │
   ▼  Stage 5: Real Back-Simplification & Knuth DLX Synthesis (src/elementary.rs, src/dlx.rs)
Clean real elementary functions (Sin, Cos, ArcTan, ArcSin, Sqrt, Log, Exp, RootSum)
  + Verified minimum-gate {1, x, eml} circuit via two-level Dancing Links (DLX)
```

---

## CLI & Interactive REPL Usage

Build and run with Cargo (`0` external crate dependencies):

```bash
cargo build --release
```

### Subcommands

```bash
# 1. Integrate (SymPy, Mathematica, or raw EML input)
./target/x86_64-unknown-linux-musl/release/emlcas integrate "1/(x^5 - x + 1)"
./target/x86_64-unknown-linux-musl/release/emlcas integrate "1/(exp(x) + exp(x/2) + exp(x/3))"
./target/x86_64-unknown-linux-musl/release/emlcas integrate "(x^18 + 18*x^17)*exp(x)"
./target/x86_64-unknown-linux-musl/release/emlcas integrate "Cos[x]^2/Sqrt[Cos[x]^4 + Cos[x]^2 + 1]"
./target/x86_64-unknown-linux-musl/release/emlcas integrate "1/sqrt(1 + x^4)"

# 2. Translate to pure {1, x, eml} tree/DAG
./target/x86_64-unknown-linux-musl/release/emlcas eml "sin(x) + atan(x)"

# 3. EML tree simplification + DLX minimum-gate re-synthesis
./target/x86_64-unknown-linux-musl/release/emlcas simplify "Sin[x]^2 + Cos[x]^2"

# 4. Run FriCAS rischNormalize on {exp, ln} towers
./target/x86_64-unknown-linux-musl/release/emlcas normalize "log(x^3 * exp(x)) + exp(x/2) + exp(x/3)"

# 5. Exact symbolic differentiation d/dx
./target/x86_64-unknown-linux-musl/release/emlcas diff "eml(eml(x, 1), x)"

# 6. Reconstruct real elementary functions from complex {exp, ln} or raw EML
./target/x86_64-unknown-linux-musl/release/emlcas back-simplify "(exp(I*x) + exp(-I*x))/2"

# 7. Interactive REPL
./target/x86_64-unknown-linux-musl/release/emlcas
```

---

## Test Suites

```bash
cargo test --release
```

* **[`tests/charlwood_problems.rs`](tests/charlwood_problems.rs):** Solves and triple-verifies **50 / 50 (100%)** of Kevin Charlwood's 2008 symbolic integration benchmark problems (derivative check, constant-difference check against Charlwood's reference antiderivatives, and DLX `{1, x, eml}` circuit derivative verification).
* **[`tests/fricas_eml_suite.rs`](tests/fricas_eml_suite.rs):** Verifies pure `{1, x, eml}` round-trip integration, FriCAS `rischNormalize` ($\mathbb{Q}$-linear dependencies & commensurable exponentials), Lazard–Rioboo–Trager arbitrary-degree `RootSum`/`rootOf` (cubics, unsolvable $S_5$ quintics, exponential quintics), uncapped Rothstein SPDE & weak-normalization pole-cancelling RDEs, coupled parametric RDEs, and Kummer–Trager simple-radical Hermite reductions & higher-genus holomorphic 1-form non-elementarity certificates.

---

## License

Copyright (C) 2026 Mathias Green (`flmathematic@gmail.com`).

Distributed under the **GNU General Public License v3.0 only (`GPL-3.0-only`)**. See [`LICENSE`](LICENSE) for the full text.
