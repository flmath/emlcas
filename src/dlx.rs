use std::collections::HashMap;
use crate::ast::Expr;
use crate::eml::{EmlDag, NodeId};
use crate::num::{BigRat, Complex64};

#[derive(Clone, Debug)]
struct DlxCell {
    left: usize,
    right: usize,
    up: usize,
    down: usize,
    col: usize,
    row_id: usize,
}

/// Knuth's Dancing Links (Algorithm X) with branch-and-bound row-cost minimization.
pub struct DlxSolver {
    cells: Vec<DlxCell>,
    col_sizes: Vec<usize>,
    row_costs: Vec<usize>,
}

impl DlxSolver {
    pub fn new(num_cols: usize) -> Self {
        let mut cells = Vec::with_capacity(num_cols + 1);
        // Header 0 = master root; headers 1..=num_cols = primary columns
        for i in 0..=num_cols {
            let left = if i == 0 { num_cols } else { i - 1 };
            let right = if i == num_cols { 0 } else { i + 1 };
            cells.push(DlxCell {
                left,
                right,
                up: i,
                down: i,
                col: i,
                row_id: usize::MAX,
            });
        }
        Self {
            cells,
            col_sizes: vec![0; num_cols + 1],
            row_costs: Vec::new(),
        }
    }

    /// Add a candidate row covering `cols` (0-indexed column IDs `0..num_cols`) with non-negative integer `cost`.
    pub fn add_row(&mut self, cost: usize, cols: &[usize]) -> usize {
        let row_id = self.row_costs.len();
        self.row_costs.push(cost);
        let mut first_idx: Option<usize> = None;
        for &c0 in cols {
            let col_hdr = c0 + 1;
            let idx = self.cells.len();
            let up = self.cells[col_hdr].up;
            let (left, right) = if let Some(f) = first_idx {
                let prev = self.cells[f].left;
                (prev, f)
            } else {
                (idx, idx)
            };
            self.cells.push(DlxCell {
                left,
                right,
                up,
                down: col_hdr,
                col: col_hdr,
                row_id,
            });
            self.cells[up].down = idx;
            self.cells[col_hdr].up = idx;
            self.col_sizes[col_hdr] += 1;

            if let Some(f) = first_idx {
                let prev = self.cells[f].left;
                self.cells[prev].right = idx;
                self.cells[f].left = idx;
            } else {
                first_idx = Some(idx);
            }
        }
        row_id
    }

    fn cover(&mut self, c: usize) {
        let l = self.cells[c].left;
        let r = self.cells[c].right;
        self.cells[r].left = l;
        self.cells[l].right = r;

        let mut i = self.cells[c].down;
        while i != c {
            let mut j = self.cells[i].right;
            while j != i {
                let u = self.cells[j].up;
                let d = self.cells[j].down;
                let col = self.cells[j].col;
                self.cells[d].up = u;
                self.cells[u].down = d;
                self.col_sizes[col] -= 1;
                j = self.cells[j].right;
            }
            i = self.cells[i].down;
        }
    }

    fn uncover(&mut self, c: usize) {
        let mut i = self.cells[c].up;
        while i != c {
            let mut j = self.cells[i].left;
            while j != i {
                let col = self.cells[j].col;
                let u = self.cells[j].up;
                let d = self.cells[j].down;
                self.col_sizes[col] += 1;
                self.cells[d].up = j;
                self.cells[u].down = j;
                j = self.cells[j].left;
            }
            i = self.cells[i].up;
        }

        let l = self.cells[c].left;
        let r = self.cells[c].right;
        self.cells[r].left = c;
        self.cells[l].right = c;
    }

    /// Find a minimum-cost exact cover within `step_budget` search steps.
    pub fn solve_min_cost(&mut self, mut step_budget: usize) -> Option<(usize, Vec<usize>)> {
        let mut cur_sol = Vec::new();
        let mut best: Option<(usize, Vec<usize>)> = None;
        self.search(0, &mut cur_sol, &mut best, &mut step_budget);
        best
    }

    fn search(
        &mut self,
        cur_cost: usize,
        cur_sol: &mut Vec<usize>,
        best: &mut Option<(usize, Vec<usize>)>,
        budget: &mut usize,
    ) {
        if *budget == 0 {
            return;
        }
        *budget -= 1;

        if let Some((best_cost, _)) = best {
            if cur_cost >= *best_cost {
                return;
            }
        }

        // If master header points to itself, all columns are covered!
        let first_col = self.cells[0].right;
        if first_col == 0 {
            *best = Some((cur_cost, cur_sol.clone()));
            return;
        }

        // Knuth's S-heuristic (MRV): choose column `c` with minimum `col_sizes[c]`
        let mut c_best = first_col;
        let mut min_size = self.col_sizes[first_col];
        let mut c = self.cells[first_col].right;
        while c != 0 {
            if self.col_sizes[c] < min_size {
                min_size = self.col_sizes[c];
                c_best = c;
                if min_size == 0 {
                    break;
                }
            }
            c = self.cells[c].right;
        }

        if min_size == 0 {
            return;
        }

        self.cover(c_best);

        // Try lower-cost tiles first so branch-and-bound prunes tightly
        let mut row_cells = Vec::with_capacity(min_size);
        let mut r = self.cells[c_best].down;
        while r != c_best {
            row_cells.push(r);
            r = self.cells[r].down;
        }
        row_cells.sort_by_key(|&cell_idx| self.row_costs[self.cells[cell_idx].row_id]);

        for r_cell in row_cells {
            let rid = self.cells[r_cell].row_id;
            let r_cost = self.row_costs[rid];
            if let Some((best_cost, _)) = best {
                if cur_cost + r_cost >= *best_cost {
                    continue;
                }
            }

            cur_sol.push(rid);
            let mut j = self.cells[r_cell].right;
            while j != r_cell {
                let col = self.cells[j].col;
                self.cover(col);
                j = self.cells[j].right;
            }

            self.search(cur_cost + r_cost, cur_sol, best, budget);

            let mut j = self.cells[r_cell].left;
            while j != r_cell {
                let col = self.cells[j].col;
                self.uncover(col);
                j = self.cells[j].left;
            }
            cur_sol.pop();
        }

        self.uncover(c_best);
    }
}

/// Core binary Exp-Log-Sub tree whose internal operator nodes become exact-cover columns for DLX tiling.
#[derive(Clone, Debug)]
enum CoreNode {
    LeafOne,
    LeafVar,
    LeafZero,
    LeafE,
    LeafPre(NodeId),
    OpExp { op_id: usize, arg: Box<CoreNode> },
    OpLn { op_id: usize, arg: Box<CoreNode> },
    OpSub { op_id: usize, left: Box<CoreNode>, right: Box<CoreNode> },
}

impl CoreNode {
    fn id_key(&self) -> usize {
        match self {
            CoreNode::OpExp { op_id, .. }
            | CoreNode::OpLn { op_id, .. }
            | CoreNode::OpSub { op_id, .. } => *op_id,
            _ => usize::MAX,
        }
    }

    fn op_count(&self) -> usize {
        match self {
            CoreNode::LeafOne
            | CoreNode::LeafVar
            | CoreNode::LeafZero
            | CoreNode::LeafE
            | CoreNode::LeafPre(_) => 0,
            CoreNode::OpExp { arg, .. } | CoreNode::OpLn { arg, .. } => 1 + arg.op_count(),
            CoreNode::OpSub { left, right, .. } => 1 + left.op_count() + right.op_count(),
        }
    }

    fn reindex_ops(&mut self, next_op: &mut usize) {
        match self {
            CoreNode::LeafOne
            | CoreNode::LeafVar
            | CoreNode::LeafZero
            | CoreNode::LeafE
            | CoreNode::LeafPre(_) => {}
            CoreNode::OpExp { op_id, arg } | CoreNode::OpLn { op_id, arg } => {
                arg.reindex_ops(next_op);
                *op_id = *next_op;
                *next_op += 1;
            }
            CoreNode::OpSub { op_id, left, right } => {
                left.reindex_ops(next_op);
                right.reindex_ops(next_op);
                *op_id = *next_op;
                *next_op += 1;
            }
        }
    }
}

#[derive(Clone, Debug)]
enum TileAction {
    /// `eml(A, B)` covering `Sub(Exp(A), Ln(B))` (cost 1, covers 3 ops)
    EmlDirect { root_op: usize, a: CoreNode, b: CoreNode },
    /// `eml(1, B)` covering `Sub(e, Ln(B))` (cost 1, covers 2 ops)
    EMinusLn { root_op: usize, b: CoreNode },
    /// `eml(0, B)` covering `Sub(1, Ln(B))` (cost 1, covers 2 ops)
    OneMinusLn { root_op: usize, b: CoreNode },
    /// `eml(1, eml(B, 1))` covering `Sub(e, B)` (cost 2, covers 1 op; real-strip only)
    EMinus { root_op: usize, b: CoreNode },
    /// `eml(0, eml(B, 1))` covering `Sub(1, B)` (cost 2, covers 1 op; real-strip only)
    OneMinus { root_op: usize, b: CoreNode },
    /// `eml(eml(A, B), 1)` covering `Exp(Sub(Exp(A), Ln(B)))` (cost 2, covers 4 ops)
    ExpDivEml { root_op: usize, a: CoreNode, b: CoreNode },
    /// `eml(A, 1)` covering `Exp(A)` (cost 1, covers 1 op)
    ExpSingle { root_op: usize, a: CoreNode },
    /// `eml(1, eml(eml(1, B), 1))` covering `Ln(B)` (cost 3, covers 1 op)
    LnSingle { root_op: usize, b: CoreNode },
    /// `dag.sub(A, B)` (or `dag.sub_complex_safe(A, B)`) covering `Sub(A, B)` (cost 5, covers 1 op)
    SubGeneral { root_op: usize, a: CoreNode, b: CoreNode },
}

impl TileAction {
    fn root_op(&self) -> usize {
        match self {
            TileAction::EmlDirect { root_op, .. }
            | TileAction::EMinusLn { root_op, .. }
            | TileAction::OneMinusLn { root_op, .. }
            | TileAction::EMinus { root_op, .. }
            | TileAction::OneMinus { root_op, .. }
            | TileAction::ExpDivEml { root_op, .. }
            | TileAction::ExpSingle { root_op, .. }
            | TileAction::LnSingle { root_op, .. }
            | TileAction::SubGeneral { root_op, .. } => *root_op,
        }
    }
}

pub struct DlxSynthesisResult {
    pub dag: EmlDag,
    pub root: NodeId,
    pub tiles_selected: usize,
    pub total_tile_cost: usize,
}

struct TilingCtx {
    dag: EmlDag,
    use_complex_safe: bool,
    shared_counts: HashMap<Expr, usize>,
    memo: HashMap<Expr, NodeId>,
    tiles_selected: usize,
    total_tile_cost: usize,
}

/// Synthesize a minimal-cost EML DAG for `expr` using:
/// 1. Strip-safe lowering (bounded half-angle `ArcTan`, reciprocal `Sin`/`Cos`, constant zero-folding),
/// 2. Reference-counted DAG memoization so shared subexpressions are DLX-tiled once and reused at 0 extra gate cost,
/// 3. Commutative DLX Exact-Cover set-partitioning on `Add` groups (pairing `+exp(A)` with `-ln(B)` across any permutation), and
/// 4. Compositional bottom-up DLX Exact-Cover AST tiling with no hard 96-op bailout.
pub fn synthesize_eml_dlx(expr: &Expr) -> DlxSynthesisResult {
    let lowered = lower_for_dlx(expr);
    let use_complex_safe = expr_has_const_i(&lowered);

    let mut shared_counts = HashMap::new();
    count_subexpr_refs(&lowered, &mut shared_counts);

    let mut ctx = TilingCtx {
        dag: EmlDag::new(),
        use_complex_safe,
        shared_counts,
        memo: HashMap::new(),
        tiles_selected: 0,
        total_tile_cost: 0,
    };

    let root = tile_expr(&lowered, &mut ctx);
    if ctx.tiles_selected == 0 {
        let g = ctx.dag.dag_gate_count(root);
        ctx.tiles_selected = g;
        ctx.total_tile_cost = g;
    }

    DlxSynthesisResult {
        dag: ctx.dag,
        root,
        tiles_selected: ctx.tiles_selected,
        total_tile_cost: ctx.total_tile_cost,
    }
}

fn expr_has_var(e: &Expr) -> bool {
    match e {
        Expr::Var => true,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI => false,
        Expr::Neg(a)
        | Expr::Exp(a)
        | Expr::Ln(a)
        | Expr::Sqrt(a)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sinh(a)
        | Expr::Cosh(a)
        | Expr::Tanh(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => expr_has_var(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(expr_has_var),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            expr_has_var(a) || expr_has_var(b)
        }
        Expr::RootSumLog { log_coeffs, .. } => log_coeffs.iter().any(expr_has_var),
        Expr::RootSumRat { num_coeffs, den_coeffs, .. } => {
            num_coeffs.iter().any(expr_has_var) || den_coeffs.iter().any(expr_has_var)
        }
    }
}

fn expr_has_const_i(e: &Expr) -> bool {
    match e {
        Expr::ConstI => true,
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::Var => false,
        Expr::Neg(a)
        | Expr::Exp(a)
        | Expr::Ln(a)
        | Expr::Sqrt(a)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sinh(a)
        | Expr::Cosh(a)
        | Expr::Tanh(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => expr_has_const_i(a),
        Expr::Add(v) | Expr::Mul(v) => v.iter().any(expr_has_const_i),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            expr_has_const_i(a) || expr_has_const_i(b)
        }
        Expr::RootSumLog { poly, log_coeffs, .. } => {
            poly.iter().any(|g| !g.im.is_zero()) || log_coeffs.iter().any(expr_has_const_i)
        }
        Expr::RootSumRat { poly, num_coeffs, den_coeffs, .. } => {
            poly.iter().any(|g| !g.im.is_zero())
                || num_coeffs.iter().any(expr_has_const_i)
                || den_coeffs.iter().any(expr_has_const_i)
        }
    }
}

fn expr_ast_weight(e: &Expr) -> usize {
    match e {
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI | Expr::Var => 1,
        Expr::Neg(a) | Expr::Exp(a) | Expr::Ln(a) | Expr::Sqrt(a) => 1 + expr_ast_weight(a),
        Expr::Add(v) | Expr::Mul(v) => 1 + v.iter().map(expr_ast_weight).sum::<usize>(),
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            1 + expr_ast_weight(a) + expr_ast_weight(b)
        }
        _ => 2,
    }
}

fn count_subexpr_refs(e: &Expr, counts: &mut HashMap<Expr, usize>) {
    let entry = counts.entry(e.clone()).or_insert(0);
    *entry += 1;
    if *entry > 1 {
        // Still count first visit of children only once? Counting every visit is small on ASTs,
        // and returning early on *entry > 1 keeps ref-counting strictly O(DAG size)!
        return;
    }
    match e {
        Expr::Neg(a) | Expr::Exp(a) | Expr::Ln(a) | Expr::Sqrt(a) => count_subexpr_refs(a, counts),
        Expr::Add(v) | Expr::Mul(v) => {
            for item in v {
                count_subexpr_refs(item, counts);
            }
        }
        Expr::Sub(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) | Expr::Eml(a, b) => {
            count_subexpr_refs(a, counts);
            count_subexpr_refs(b, counts);
        }
        _ => {}
    }
}

/// Strip-safe lowering to `Eml`/`Exp`/`Ln`/`Add`/`Sub`/`Mul`/`Div`/`Neg`/`Pow`:
/// - Uses bounded half-angle `ArcTan(w) = -i * ln((1 + i*h)/(1 - i*h))` (`|h| < 1 < pi` on all of R),
/// - Uses reciprocal `e_neg = 1 / exp(i*u)` in `Sin`/`Cos` (`|Im(e_neg)| <= 1 < pi` on all of R),
/// - Pre-folds `x`-free constant expressions equal to `0`, `1`, or `-1`.
fn lower_for_dlx(expr: &Expr) -> Expr {
    if !matches!(expr, Expr::Eml(_, _) | Expr::Rat(_) | Expr::Var) && !expr_has_var(expr) {
        if let Some(c) = expr.eval_complex(Complex64::new(0.0, 0.0)) {
            if c.norm() < 1e-13 {
                return Expr::zero();
            }
            if (c.re - 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                return Expr::one();
            }
            if (c.re + 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                return Expr::int(-1);
            }
        }
    }

    match expr {
        Expr::Rat(_) | Expr::ConstE | Expr::ConstPi | Expr::ConstI | Expr::Var => expr.clone(),
        Expr::Eml(l, r) => Expr::Eml(Box::new(lower_for_dlx(l)), Box::new(lower_for_dlx(r))),
        Expr::Neg(a) => Expr::neg(lower_for_dlx(a)),
        Expr::Exp(a) => Expr::exp(lower_for_dlx(a)),
        Expr::Ln(a) => Expr::ln(lower_for_dlx(a)),
        Expr::Sqrt(a) => {
            let la = lower_for_dlx(a);
            Expr::exp(Expr::mul(Expr::rat(1, 2), Expr::ln(la)))
        }
        Expr::Sub(a, b) => Expr::sub(lower_for_dlx(a), lower_for_dlx(b)),
        Expr::Div(a, b) => Expr::div(lower_for_dlx(a), lower_for_dlx(b)),
        Expr::Mul(v) => v
            .iter()
            .fold(Expr::one(), |acc, x| Expr::mul(acc, lower_for_dlx(x))),
        Expr::Add(v) => {
            let mut const_terms = Vec::new();
            let mut var_terms = Vec::new();
            for item in v {
                let li = lower_for_dlx(item);
                if !matches!(li, Expr::Eml(_, _)) && !expr_has_var(&li) {
                    const_terms.push(li);
                } else {
                    var_terms.push(li);
                }
            }
            let mut acc = Expr::zero();
            if const_terms.len() >= 2 {
                let csum = const_terms
                    .iter()
                    .fold(Expr::zero(), |s, x| Expr::add(s, x.clone()));
                if let Some(c) = csum.eval_complex(Complex64::new(0.0, 0.0)) {
                    if c.norm() < 1e-13 {
                        acc = Expr::zero();
                    } else if (c.re - 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                        acc = Expr::one();
                    } else if (c.re + 1.0).abs() < 1e-13 && c.im.abs() < 1e-13 {
                        acc = Expr::int(-1);
                    } else {
                        acc = csum;
                    }
                } else {
                    acc = csum;
                }
            } else if let Some(only) = const_terms.into_iter().next() {
                acc = only;
            }
            for vt in var_terms {
                acc = Expr::add(acc, vt);
            }
            acc
        }
        Expr::Pow(a, b) => {
            let la = lower_for_dlx(a);
            let lb = lower_for_dlx(b);
            if la == Expr::ConstE {
                return Expr::exp(lb);
            }
            if let Expr::Rat(r) = &lb {
                if r.is_zero() {
                    return Expr::one();
                }
                if r.is_one() {
                    return la;
                }
                if r.is_integer() {
                    return Expr::Pow(Box::new(la), Box::new(lb));
                }
            }
            Expr::exp(Expr::mul(lb, Expr::ln(la)))
        }
        Expr::Atan(a) => {
            let w = lower_for_dlx(a);
            let one_p_w2 = Expr::add(Expr::one(), Expr::pow(w.clone(), Expr::int(2)));
            let sq = Expr::exp(Expr::mul(Expr::rat(1, 2), Expr::ln(one_p_w2)));
            let h = Expr::div(w, Expr::add(Expr::one(), sq));
            let ih = Expr::mul(Expr::ConstI, h);
            let quot = Expr::div(Expr::add(Expr::one(), ih.clone()), Expr::sub(Expr::one(), ih));
            Expr::div(Expr::ln(quot), Expr::ConstI)
        }
        Expr::Sin(a) => {
            let u = lower_for_dlx(a);
            let e_pos = Expr::exp(Expr::mul(Expr::ConstI, u));
            let e_neg = Expr::div(Expr::one(), e_pos.clone());
            Expr::div(
                Expr::sub(e_pos, e_neg),
                Expr::mul(Expr::int(2), Expr::ConstI),
            )
        }
        Expr::Cos(a) => {
            let u = lower_for_dlx(a);
            let e_pos = Expr::exp(Expr::mul(Expr::ConstI, u));
            let e_neg = Expr::div(Expr::one(), e_pos.clone());
            Expr::div(Expr::add(e_pos, e_neg), Expr::int(2))
        }
        Expr::Tan(a) => lower_for_dlx(&Expr::div(
            Expr::Sin(a.clone()),
            Expr::Cos(a.clone()),
        )),
        Expr::RootSumLog { .. } | Expr::RootSumRat { .. } => {
            lower_for_dlx(&expr.expand_rootsum_dyadic())
        }
        other => lower_for_dlx(&other.lower_to_explog()),
    }
}

/// Tile `e` into `ctx.dag` with CSE memoization across shared subexpressions.
fn tile_expr(e: &Expr, ctx: &mut TilingCtx) -> NodeId {
    if let Some(&cached) = ctx.memo.get(e) {
        return cached;
    }
    let mut next_op = 0usize;
    let core = build_core_tree(e, ctx, &mut next_op, true);
    let id = solve_core_compositional(core, ctx);
    ctx.memo.insert(e.clone(), id);
    id
}

/// Solve a `CoreNode` tree of arbitrary size by bottom-up chunking subtrees > 40 ops into exact DLX tiles.
fn solve_core_compositional(mut core: CoreNode, ctx: &mut TilingCtx) -> NodeId {
    const MAX_CHUNK_OPS: usize = 40;
    if core.op_count() > MAX_CHUNK_OPS {
        core = chunk_large_subtrees(core, ctx, MAX_CHUNK_OPS);
    }
    let mut num_ops = 0usize;
    core.reindex_ops(&mut num_ops);
    if num_ops == 0 {
        return emit_leaf(&core, &mut ctx.dag);
    }
    solve_single_dlx_chunk(&core, num_ops, ctx)
}

fn chunk_large_subtrees(node: CoreNode, ctx: &mut TilingCtx, limit: usize) -> CoreNode {
    if node.op_count() <= limit {
        return node;
    }
    match node {
        CoreNode::OpExp { op_id, arg } => {
            let mut ca = chunk_large_subtrees(*arg, ctx, limit);
            if ca.op_count() > limit / 2 {
                let cid = solve_core_compositional(ca, ctx);
                ca = CoreNode::LeafPre(cid);
            }
            CoreNode::OpExp { op_id, arg: Box::new(ca) }
        }
        CoreNode::OpLn { op_id, arg } => {
            let mut ca = chunk_large_subtrees(*arg, ctx, limit);
            if ca.op_count() > limit / 2 {
                let cid = solve_core_compositional(ca, ctx);
                ca = CoreNode::LeafPre(cid);
            }
            CoreNode::OpLn { op_id, arg: Box::new(ca) }
        }
        CoreNode::OpSub { op_id, left, right } => {
            let mut cl = chunk_large_subtrees(*left, ctx, limit);
            let mut cr = chunk_large_subtrees(*right, ctx, limit);
            if cl.op_count() + cr.op_count() + 1 > limit {
                if cl.op_count() >= cr.op_count() && cl.op_count() > 4 {
                    let lid = solve_core_compositional(cl, ctx);
                    cl = CoreNode::LeafPre(lid);
                }
                if cl.op_count() + cr.op_count() + 1 > limit && cr.op_count() > 4 {
                    let rid = solve_core_compositional(cr, ctx);
                    cr = CoreNode::LeafPre(rid);
                }
            }
            CoreNode::OpSub {
                op_id,
                left: Box::new(cl),
                right: Box::new(cr),
            }
        }
        other => other,
    }
}

fn solve_single_dlx_chunk(core: &CoreNode, num_ops: usize, ctx: &mut TilingCtx) -> NodeId {
    let mut dlx = DlxSolver::new(num_ops);
    let mut actions: Vec<TileAction> = Vec::new();
    collect_candidate_tiles(core, &mut dlx, &mut actions, ctx.use_complex_safe);

    if let Some((best_cost, chosen_rows)) = dlx.solve_min_cost(40_000) {
        ctx.tiles_selected += chosen_rows.len();
        ctx.total_tile_cost += best_cost;
        let mut tile_by_root: HashMap<usize, &TileAction> = HashMap::new();
        for &rid in &chosen_rows {
            let act = &actions[rid];
            tile_by_root.insert(act.root_op(), act);
        }
        assemble_tiled(core, &tile_by_root, &mut ctx.dag, ctx.use_complex_safe)
    } else {
        // Fallback: every single operator has a 1-op row (`ExpSingle`, `LnSingle`, `SubGeneral`),
        // so this branch is only reachable if the 40,000-step budget ended before the first leaf;
        // assemble directly with 1-op primitives so no orphan failure can ever occur.
        assemble_fallback_core(core, &mut ctx.dag, ctx.use_complex_safe, &mut ctx.tiles_selected, &mut ctx.total_tile_cost)
    }
}

fn alloc_op(next_op: &mut usize) -> usize {
    let id = *next_op;
    *next_op += 1;
    id
}

#[derive(Clone, Debug)]
enum SignedSummand {
    PosExp(Expr),
    PosE,
    PosOne,
    PosOther,
    NegLn(Expr),
    NegOther(Expr),
}

fn classify_summand(e: &Expr) -> SignedSummand {
    match e {
        Expr::Exp(a) => SignedSummand::PosExp((**a).clone()),
        Expr::ConstE => SignedSummand::PosE,
        Expr::Rat(r) if r.is_one() => SignedSummand::PosOne,
        Expr::Rat(r) if r.is_neg() => SignedSummand::NegOther(Expr::Rat(-r)),
        Expr::Neg(inner) => match &**inner {
            Expr::Ln(b) => SignedSummand::NegLn((**b).clone()),
            other => SignedSummand::NegOther(other.clone()),
        },
        Expr::Mul(factors) => {
            // Check `-1 * Ln(b)` or negative rational factor `-q * rest`
            if let Some(Expr::Rat(r)) = factors.first() {
                if r.is_neg() {
                    let pos_r = -r;
                    let mut rest = Vec::with_capacity(factors.len());
                    if !pos_r.is_one() {
                        rest.push(Expr::Rat(pos_r));
                    }
                    rest.extend(factors[1..].iter().cloned());
                    let pos_expr = if rest.is_empty() {
                        Expr::one()
                    } else if rest.len() == 1 {
                        rest.into_iter().next().unwrap()
                    } else {
                        Expr::Mul(rest)
                    };
                    if let Expr::Ln(b) = pos_expr {
                        return SignedSummand::NegLn(*b);
                    }
                    return SignedSummand::NegOther(pos_expr);
                }
            }
            SignedSummand::PosOther
        }
        _ => SignedSummand::PosOther,
    }
}

#[derive(Clone, Debug)]
enum AddGroup {
    PosExpr(Expr),
    NegExpr(Expr),
    PairedSub(Expr, Expr), // A - B
}

/// Use Knuth's Dancing Links (`DlxSolver`) to find the globally minimum-cost commutative pairing
/// of an `m`-term additive group `t_0 + ... + t_{m-1}` across all `m!` term permutations!
fn pair_add_summands_dlx(terms: &[Expr], use_complex_safe: bool) -> Vec<AddGroup> {
    let m = terms.len();
    if m == 0 {
        return Vec::new();
    }
    if m > 16 {
        return terms
            .iter()
            .map(|t| match classify_summand(t) {
                SignedSummand::NegLn(b) => AddGroup::NegExpr(Expr::ln(b)),
                SignedSummand::NegOther(b) => AddGroup::NegExpr(b),
                _ => AddGroup::PosExpr(t.clone()),
            })
            .collect();
    }

    let classified: Vec<SignedSummand> = terms.iter().map(classify_summand).collect();
    let mut dlx = DlxSolver::new(m);
    let mut row_groups: Vec<AddGroup> = Vec::new();

    // 1. Singleton rows for every summand `i`
    for (i, cls) in classified.iter().enumerate() {
        let (cost, grp) = match cls {
            SignedSummand::PosExp(_) => (8, AddGroup::PosExpr(terms[i].clone())),
            SignedSummand::PosE | SignedSummand::PosOne | SignedSummand::PosOther => {
                (7, AddGroup::PosExpr(terms[i].clone()))
            }
            SignedSummand::NegLn(b) => (8, AddGroup::NegExpr(Expr::ln(b.clone()))),
            SignedSummand::NegOther(b) => (5, AddGroup::NegExpr(b.clone())),
        };
        dlx.add_row(cost, &[i]);
        row_groups.push(grp);
    }

    // 2. Pair rows `(i, j)` matching positive summand `i` with negative summand `j` into EML macro patterns!
    for i in 0..m {
        let pos_part: Option<(&SignedSummand, Expr)> = match &classified[i] {
            s @ SignedSummand::PosExp(_) => Some((s, terms[i].clone())),
            s @ SignedSummand::PosE => Some((s, Expr::ConstE)),
            s @ SignedSummand::PosOne => Some((s, Expr::one())),
            s @ SignedSummand::PosOther => Some((s, terms[i].clone())),
            _ => None,
        };
        let Some((pos_kind, pos_e)) = pos_part else { continue };

        for j in 0..m {
            if i == j {
                continue;
            }
            match (&pos_kind, &classified[j]) {
                // `exp(A) - ln(B)` -> `eml(A, B)` (1 gate + combine = cost 8 vs 16!)
                (SignedSummand::PosExp(a), SignedSummand::NegLn(b)) => {
                    dlx.add_row(8, &[i, j]);
                    row_groups.push(AddGroup::PosExpr(Expr::Eml(
                        Box::new(a.clone()),
                        Box::new(b.clone()),
                    )));
                }
                // `e - ln(B)` -> `eml(1, B)` (1 gate + combine = cost 8 vs 15!)
                (SignedSummand::PosE, SignedSummand::NegLn(b)) => {
                    dlx.add_row(8, &[i, j]);
                    row_groups.push(AddGroup::PosExpr(Expr::Eml(
                        Box::new(Expr::one()),
                        Box::new(b.clone()),
                    )));
                }
                // `1 - ln(B)` -> `eml(0, B)` (cost 8 vs 15!)
                (SignedSummand::PosOne, SignedSummand::NegLn(b)) => {
                    dlx.add_row(8, &[i, j]);
                    row_groups.push(AddGroup::PairedSub(Expr::one(), Expr::ln(b.clone())));
                }
                // `e - B` -> `eml(1, eml(B, 1))` (cost 9 vs 12; real-strip only)
                (SignedSummand::PosE, SignedSummand::NegOther(b)) if !use_complex_safe => {
                    dlx.add_row(9, &[i, j]);
                    row_groups.push(AddGroup::PairedSub(Expr::ConstE, b.clone()));
                }
                // `1 - B` -> `eml(0, eml(B, 1))` (cost 9 vs 12; real-strip only)
                (SignedSummand::PosOne, SignedSummand::NegOther(b)) if !use_complex_safe => {
                    dlx.add_row(9, &[i, j]);
                    row_groups.push(AddGroup::PairedSub(Expr::one(), b.clone()));
                }
                // General `A - B` (saves negating `A` or `B` when root!)
                (_, SignedSummand::NegOther(b)) => {
                    dlx.add_row(11, &[i, j]);
                    row_groups.push(AddGroup::PairedSub(pos_e.clone(), b.clone()));
                }
                (_, SignedSummand::NegLn(b)) => {
                    dlx.add_row(14, &[i, j]);
                    row_groups.push(AddGroup::PairedSub(pos_e.clone(), Expr::ln(b.clone())));
                }
                _ => {}
            }
        }
    }

    if let Some((_, chosen)) = dlx.solve_min_cost(10_000) {
        let mut groups: Vec<AddGroup> = chosen.into_iter().map(|rid| row_groups[rid].clone()).collect();
        // Put a positive or paired group first so we don't start with `0 - b` when a positive anchor exists!
        groups.sort_by_key(|g| match g {
            AddGroup::PosExpr(_) | AddGroup::PairedSub(_, _) => 0usize,
            AddGroup::NegExpr(_) => 1usize,
        });
        groups
    } else {
        terms.iter().cloned().map(AddGroup::PosExpr).collect()
    }
}

fn build_core_tree(
    e: &Expr,
    ctx: &mut TilingCtx,
    next_op: &mut usize,
    is_root_of_memo: bool,
) -> CoreNode {
    // Share repeated non-trivial subexpressions (`ref_count >= 2`, weight >= 3) via `memo`!
    // Never short-circuit `Exp(_)` or `Ln(_)` directly so parent `Sub(Exp(A), Ln(B))` still sees `EmlDirect`,
    // while sharing their inner arguments or larger rational/radical subtrees!
    if !is_root_of_memo
        && !matches!(e, Expr::Exp(_) | Expr::Ln(_))
        && expr_ast_weight(e) >= 3
        && ctx.shared_counts.get(e).copied().unwrap_or(0) >= 2
    {
        let id = tile_expr(e, ctx);
        return CoreNode::LeafPre(id);
    }

    match e {
        Expr::Rat(r) => {
            if r.is_zero() {
                CoreNode::LeafZero
            } else if r.is_one() {
                CoreNode::LeafOne
            } else {
                CoreNode::LeafPre(ctx.dag.const_rat(r))
            }
        }
        Expr::ConstE => CoreNode::LeafE,
        Expr::ConstPi => CoreNode::LeafPre(ctx.dag.const_pi()),
        Expr::ConstI => CoreNode::LeafPre(ctx.dag.const_i()),
        Expr::Var => CoreNode::LeafVar,
        Expr::Eml(l, r) => {
            let cl = build_core_tree(l, ctx, next_op, false);
            let cr = build_core_tree(r, ctx, next_op, false);
            let exp_node = CoreNode::OpExp {
                op_id: alloc_op(next_op),
                arg: Box::new(cl),
            };
            let ln_node = CoreNode::OpLn {
                op_id: alloc_op(next_op),
                arg: Box::new(cr),
            };
            CoreNode::OpSub {
                op_id: alloc_op(next_op),
                left: Box::new(exp_node),
                right: Box::new(ln_node),
            }
        }
        Expr::Exp(a) => {
            let ca = build_core_tree(a, ctx, next_op, false);
            CoreNode::OpExp {
                op_id: alloc_op(next_op),
                arg: Box::new(ca),
            }
        }
        Expr::Ln(a) => {
            let ca = build_core_tree(a, ctx, next_op, false);
            CoreNode::OpLn {
                op_id: alloc_op(next_op),
                arg: Box::new(ca),
            }
        }
        Expr::Neg(a) => {
            let ca = build_core_tree(a, ctx, next_op, false);
            CoreNode::OpSub {
                op_id: alloc_op(next_op),
                left: Box::new(CoreNode::LeafZero),
                right: Box::new(ca),
            }
        }
        Expr::Sub(a, b) => {
            let ca = build_core_tree(a, ctx, next_op, false);
            let cb = build_core_tree(b, ctx, next_op, false);
            CoreNode::OpSub {
                op_id: alloc_op(next_op),
                left: Box::new(ca),
                right: Box::new(cb),
            }
        }
        Expr::Add(v) => {
            if v.is_empty() {
                return CoreNode::LeafZero;
            }
            let groups = pair_add_summands_dlx(v, ctx.use_complex_safe);
            if groups.is_empty() {
                return CoreNode::LeafZero;
            }
            let build_grp = |g: &AddGroup, ctx: &mut TilingCtx, next_op: &mut usize| -> (bool, CoreNode) {
                match g {
                    AddGroup::PosExpr(pe) => (true, build_core_tree(pe, ctx, next_op, false)),
                    AddGroup::NegExpr(ne) => (false, build_core_tree(ne, ctx, next_op, false)),
                    AddGroup::PairedSub(a, b) => {
                        let ca = build_core_tree(a, ctx, next_op, false);
                        let cb = build_core_tree(b, ctx, next_op, false);
                        (
                            true,
                            CoreNode::OpSub {
                                op_id: alloc_op(next_op),
                                left: Box::new(ca),
                                right: Box::new(cb),
                            },
                        )
                    }
                }
            };

            let (first_pos, first_node) = build_grp(&groups[0], ctx, next_op);
            let mut acc = if first_pos {
                first_node
            } else {
                CoreNode::OpSub {
                    op_id: alloc_op(next_op),
                    left: Box::new(CoreNode::LeafZero),
                    right: Box::new(first_node),
                }
            };

            for grp in &groups[1..] {
                let (is_pos, node) = build_grp(grp, ctx, next_op);
                if is_pos {
                    let neg_node = CoreNode::OpSub {
                        op_id: alloc_op(next_op),
                        left: Box::new(CoreNode::LeafZero),
                        right: Box::new(node),
                    };
                    acc = CoreNode::OpSub {
                        op_id: alloc_op(next_op),
                        left: Box::new(acc),
                        right: Box::new(neg_node),
                    };
                } else {
                    acc = CoreNode::OpSub {
                        op_id: alloc_op(next_op),
                        left: Box::new(acc),
                        right: Box::new(node),
                    };
                }
            }
            acc
        }
        Expr::Div(a, b) => {
            if let Expr::Exp(u) = &**a {
                let cu = build_core_tree(u, ctx, next_op, false);
                let cb = build_core_tree(b, ctx, next_op, false);
                let lnb = CoreNode::OpLn {
                    op_id: alloc_op(next_op),
                    arg: Box::new(cb),
                };
                let diff = CoreNode::OpSub {
                    op_id: alloc_op(next_op),
                    left: Box::new(cu),
                    right: Box::new(lnb),
                };
                return CoreNode::OpExp {
                    op_id: alloc_op(next_op),
                    arg: Box::new(diff),
                };
            }
            if **a == Expr::ConstE {
                let cb = build_core_tree(b, ctx, next_op, false);
                let lnb = CoreNode::OpLn {
                    op_id: alloc_op(next_op),
                    arg: Box::new(cb),
                };
                let diff = CoreNode::OpSub {
                    op_id: alloc_op(next_op),
                    left: Box::new(CoreNode::LeafOne),
                    right: Box::new(lnb),
                };
                return CoreNode::OpExp {
                    op_id: alloc_op(next_op),
                    arg: Box::new(diff),
                };
            }
            let ca = build_core_tree(a, ctx, next_op, false);
            let cb = build_core_tree(b, ctx, next_op, false);
            let lna = CoreNode::OpLn {
                op_id: alloc_op(next_op),
                arg: Box::new(ca),
            };
            let lnb = CoreNode::OpLn {
                op_id: alloc_op(next_op),
                arg: Box::new(cb),
            };
            let diff = CoreNode::OpSub {
                op_id: alloc_op(next_op),
                left: Box::new(lna),
                right: Box::new(lnb),
            };
            CoreNode::OpExp {
                op_id: alloc_op(next_op),
                arg: Box::new(diff),
            }
        }
        Expr::Mul(v) => {
            if v.is_empty() {
                return CoreNode::LeafOne;
            }
            // Handle `-1 * rest` cleanly as `0 - rest` so `-1` never takes `ln(-1) = i*pi` unnecessarily!
            if let Some(Expr::Rat(r)) = v.first() {
                if *r == BigRat::from_i64(-1) && v.len() >= 2 {
                    let rest = if v.len() == 2 {
                        v[1].clone()
                    } else {
                        Expr::Mul(v[1..].to_vec())
                    };
                    let cr = build_core_tree(&rest, ctx, next_op, false);
                    return CoreNode::OpSub {
                        op_id: alloc_op(next_op),
                        left: Box::new(CoreNode::LeafZero),
                        right: Box::new(cr),
                    };
                }
            }
            let mut sum_logs: Option<CoreNode> = None;
            for fac in v {
                let log_fac = if let Expr::Exp(u) = fac {
                    build_core_tree(u, ctx, next_op, false)
                } else if *fac == Expr::ConstE {
                    CoreNode::LeafOne
                } else {
                    let cf = build_core_tree(fac, ctx, next_op, false);
                    CoreNode::OpLn {
                        op_id: alloc_op(next_op),
                        arg: Box::new(cf),
                    }
                };
                sum_logs = Some(match sum_logs {
                    None => log_fac,
                    Some(prev) => {
                        let neg_lf = CoreNode::OpSub {
                            op_id: alloc_op(next_op),
                            left: Box::new(CoreNode::LeafZero),
                            right: Box::new(log_fac),
                        };
                        CoreNode::OpSub {
                            op_id: alloc_op(next_op),
                            left: Box::new(prev),
                            right: Box::new(neg_lf),
                        }
                    }
                });
            }
            CoreNode::OpExp {
                op_id: alloc_op(next_op),
                arg: Box::new(sum_logs.unwrap()),
            }
        }
        Expr::Pow(a, b) => {
            // Tile base `a` recursively with DLX (zero orphan columns!), then apply integer or rational power!
            let base_id = tile_expr(a, ctx);
            if let Expr::Rat(r) = &**b {
                if r.is_zero() {
                    return CoreNode::LeafOne;
                }
                if r.is_one() {
                    return CoreNode::LeafPre(base_id);
                }
                if let Some(ei) = r.to_i64() {
                    if (-8..=8).contains(&ei) {
                        let mut acc = ctx.dag.one();
                        for _ in 0..ei.unsigned_abs() {
                            acc = ctx.dag.mul(acc, base_id);
                        }
                        let pow_id = if ei >= 0 {
                            acc
                        } else {
                            let o = ctx.dag.one();
                            ctx.dag.div(o, acc)
                        };
                        return CoreNode::LeafPre(pow_id);
                    }
                }
            }
            let exp_id = tile_expr(b, ctx);
            let la = ctx.dag.ln(base_id);
            let prod = ctx.dag.mul(exp_id, la);
            CoreNode::LeafPre(ctx.dag.exp(prod))
        }
        other => CoreNode::LeafPre(ctx.dag.compile_expr(other)),
    }
}

fn collect_candidate_tiles(
    node: &CoreNode,
    dlx: &mut DlxSolver,
    actions: &mut Vec<TileAction>,
    use_complex_safe: bool,
) {
    match node {
        CoreNode::LeafOne
        | CoreNode::LeafVar
        | CoreNode::LeafZero
        | CoreNode::LeafE
        | CoreNode::LeafPre(_) => {}
        CoreNode::OpExp { op_id, arg } => {
            // 1. Single-op tile: `eml(A, 1)` (cost 1)
            dlx.add_row(1, &[*op_id]);
            actions.push(TileAction::ExpSingle {
                root_op: *op_id,
                a: (**arg).clone(),
            });

            // 2. 4-op compound tile: `Exp(Sub(Exp(A), Ln(B)))` -> `eml(eml(A, B), 1)` (cost 2, covers 4 ops!)
            if let CoreNode::OpSub { op_id: sub_id, left, right } = &**arg {
                if let (
                    CoreNode::OpExp { op_id: exp_id, arg: a },
                    CoreNode::OpLn { op_id: ln_id, arg: b },
                ) = (&**left, &**right)
                {
                    dlx.add_row(2, &[*op_id, *sub_id, *exp_id, *ln_id]);
                    actions.push(TileAction::ExpDivEml {
                        root_op: *op_id,
                        a: (**a).clone(),
                        b: (**b).clone(),
                    });
                }
            }

            collect_candidate_tiles(arg, dlx, actions, use_complex_safe);
        }
        CoreNode::OpLn { op_id, arg } => {
            // `eml(1, eml(eml(1, B), 1))` (cost 3, covers 1 op)
            dlx.add_row(3, &[*op_id]);
            actions.push(TileAction::LnSingle {
                root_op: *op_id,
                b: (**arg).clone(),
            });
            collect_candidate_tiles(arg, dlx, actions, use_complex_safe);
        }
        CoreNode::OpSub { op_id, left, right } => {
            // 1. 3-op compound tile: `Sub(Exp(A), Ln(B))` -> `eml(A, B)` (cost 1, covers 3 ops!)
            if let (
                CoreNode::OpExp { op_id: exp_id, arg: a },
                CoreNode::OpLn { op_id: ln_id, arg: b },
            ) = (&**left, &**right)
            {
                dlx.add_row(1, &[*op_id, *exp_id, *ln_id]);
                actions.push(TileAction::EmlDirect {
                    root_op: *op_id,
                    a: (**a).clone(),
                    b: (**b).clone(),
                });
            }

            // 2. 2-op compound tile: `Sub(e, Ln(B))` -> `eml(1, B)` (cost 1, covers 2 ops!)
            if matches!(&**left, CoreNode::LeafE) {
                if let CoreNode::OpLn { op_id: ln_id, arg: b } = &**right {
                    dlx.add_row(1, &[*op_id, *ln_id]);
                    actions.push(TileAction::EMinusLn {
                        root_op: *op_id,
                        b: (**b).clone(),
                    });
                }
                if !use_complex_safe {
                    // `Sub(e, B)` -> `eml(1, eml(B, 1))` (cost 2, covers 1 op)
                    dlx.add_row(2, &[*op_id]);
                    actions.push(TileAction::EMinus {
                        root_op: *op_id,
                        b: (**right).clone(),
                    });
                }
            }

            // 3. 2-op compound tile: `Sub(1, Ln(B))` -> `eml(0, B)` (cost 1 + shared 0, covers 2 ops!)
            if matches!(&**left, CoreNode::LeafOne) {
                if let CoreNode::OpLn { op_id: ln_id, arg: b } = &**right {
                    dlx.add_row(1, &[*op_id, *ln_id]);
                    actions.push(TileAction::OneMinusLn {
                        root_op: *op_id,
                        b: (**b).clone(),
                    });
                }
                if !use_complex_safe {
                    // `Sub(1, B)` -> `eml(0, eml(B, 1))` (cost 2, covers 1 op)
                    dlx.add_row(2, &[*op_id]);
                    actions.push(TileAction::OneMinus {
                        root_op: *op_id,
                        b: (**right).clone(),
                    });
                }
            }

            // 4. General 1-op fallback tile: `dag.sub` / `dag.sub_complex_safe` (cost 5)
            dlx.add_row(5, &[*op_id]);
            actions.push(TileAction::SubGeneral {
                root_op: *op_id,
                a: (**left).clone(),
                b: (**right).clone(),
            });

            collect_candidate_tiles(left, dlx, actions, use_complex_safe);
            collect_candidate_tiles(right, dlx, actions, use_complex_safe);
        }
    }
}

fn emit_leaf(node: &CoreNode, dag: &mut EmlDag) -> NodeId {
    match node {
        CoreNode::LeafOne => dag.one(),
        CoreNode::LeafVar => dag.var(),
        CoreNode::LeafZero => dag.zero(),
        CoreNode::LeafE => dag.const_e(),
        CoreNode::LeafPre(id) => *id,
        _ => unreachable!("expected leaf"),
    }
}

fn assemble_tiled(
    node: &CoreNode,
    tiles: &HashMap<usize, &TileAction>,
    dag: &mut EmlDag,
    use_complex_safe: bool,
) -> NodeId {
    let op_id = node.id_key();
    if op_id == usize::MAX {
        return emit_leaf(node, dag);
    }
    let act = tiles[&op_id];
    match act {
        TileAction::EmlDirect { a, b, .. } => {
            let aid = assemble_tiled(a, tiles, dag, use_complex_safe);
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            dag.eml(aid, bid)
        }
        TileAction::EMinusLn { b, .. } => {
            let o = dag.one();
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            dag.eml(o, bid)
        }
        TileAction::OneMinusLn { b, .. } => {
            let z = dag.zero();
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            dag.eml(z, bid)
        }
        TileAction::EMinus { b, .. } => {
            let o = dag.one();
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            let eb = dag.exp(bid);
            dag.eml(o, eb)
        }
        TileAction::OneMinus { b, .. } => {
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            dag.one_minus(bid)
        }
        TileAction::ExpDivEml { a, b, .. } => {
            let aid = assemble_tiled(a, tiles, dag, use_complex_safe);
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            let inner = dag.eml(aid, bid);
            dag.exp(inner)
        }
        TileAction::ExpSingle { a, .. } => {
            let aid = assemble_tiled(a, tiles, dag, use_complex_safe);
            dag.exp(aid)
        }
        TileAction::LnSingle { b, .. } => {
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            dag.ln(bid)
        }
        TileAction::SubGeneral { a, b, .. } => {
            let aid = assemble_tiled(a, tiles, dag, use_complex_safe);
            let bid = assemble_tiled(b, tiles, dag, use_complex_safe);
            if use_complex_safe {
                dag.sub_complex_safe(aid, bid)
            } else {
                dag.sub(aid, bid)
            }
        }
    }
}

fn assemble_fallback_core(
    node: &CoreNode,
    dag: &mut EmlDag,
    use_complex_safe: bool,
    tiles_acc: &mut usize,
    cost_acc: &mut usize,
) -> NodeId {
    match node {
        CoreNode::LeafOne
        | CoreNode::LeafVar
        | CoreNode::LeafZero
        | CoreNode::LeafE
        | CoreNode::LeafPre(_) => emit_leaf(node, dag),
        CoreNode::OpExp { arg, .. } => {
            let aid = assemble_fallback_core(arg, dag, use_complex_safe, tiles_acc, cost_acc);
            *tiles_acc += 1;
            *cost_acc += 1;
            dag.exp(aid)
        }
        CoreNode::OpLn { arg, .. } => {
            let bid = assemble_fallback_core(arg, dag, use_complex_safe, tiles_acc, cost_acc);
            *tiles_acc += 1;
            *cost_acc += 3;
            dag.ln(bid)
        }
        CoreNode::OpSub { left, right, .. } => {
            let aid = assemble_fallback_core(left, dag, use_complex_safe, tiles_acc, cost_acc);
            let bid = assemble_fallback_core(right, dag, use_complex_safe, tiles_acc, cost_acc);
            *tiles_acc += 1;
            *cost_acc += 5;
            if use_complex_safe {
                dag.sub_complex_safe(aid, bid)
            } else {
                dag.sub(aid, bid)
            }
        }
    }
}
