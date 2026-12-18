//! The missing precondition of an integer operation that may panic (D242): an overflow of `+`, `-` or `*`, a
//! division by zero, a shift by an amount out of range. The operations are the arithmetic checks of the report
//! (D-2026-12-17a) and the sites that `--report=panics` lists and that `@nopanic` forbids, and they get the advice
//! there.
//!
//! The candidates, for an operand that is a parameter the body never assigns:
//!
//! - a divisor `d`: `d != 0`, and `d > 0` for a signed divisor (`MIN / -1` overflows);
//! - the subtrahend `b` of an unsigned `a - b`: `b <= a` if `a` is a parameter too; the minuend `a` of `a - c` with a
//!   constant `c`: `a >= c`;
//! - an operand `x` of `+`, `*`, `-` (the subtrahend) or the amount of a shift: the bound `x <= c` with the largest
//!   `c` under which the operation is proven, found by bisection over the range of the type (the bound is the
//!   weakest of its form: `b <= 155` for `a + b` of `u8` with `a: a <= 100`); where no single bound helps and both
//!   operands of `+` or `*` are parameters, the same bound on both (`a <= 127`, `b <= 127`), as advice without a
//!   quick fix (a quick fix is one insertion).
//!
//! A candidate is proven with the analyses that remove these checks, run on the body with the candidate assumed
//! ([`super::assumed`]): the interval analysis (`ranges`), the order facts of the bounds analysis (`b <= a` for an
//! unsigned `a - b`) and the facts of the conditions (divisions).

use super::{Advice, Candidate, Term, alternative, assumed, moved, searched, suggestion, unchanged_parameters};
use crate::datastructures::instrumentation::Remedy;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Const, Local, Operand, Place, Rvalue, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::passes::hbc::bounds::proves_arithmetic;
use crate::passes::hbc::conditions::proves_division;
use crate::passes::hbc::ranges::OverflowProver;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::item_path;

/// The search for the missing preconditions of the integer operations of a program's bodies.
pub(crate) struct Arithmetic<'a, 'r> {
    rel: &'a TypeRel<'r>,
    overflow: OverflowProver,
}

/// An integer operation of a body: the statement `statement` of the block `block`.
struct Site<'b> {
    body: &'b Body,
    block: usize,
    statement: usize,
    op: BinOp,
    int: IntTy,
}

impl<'a, 'r> Arithmetic<'a, 'r> {
    /// The search with the range summaries of the program `bodies`.
    pub(crate) fn new(rel: &'a TypeRel<'r>, bodies: &FxHashMap<DefId, Body>) -> Arithmetic<'a, 'r> {
        Arithmetic { rel, overflow: OverflowProver::new(rel, bodies) }
    }

    /// Why the integer operation of the statement `statement` of the block `block` of `body` may panic, and the
    /// precondition after which it cannot, if a precondition on parameters does it.
    pub(crate) fn missing(&self, body: &Body, block: usize, statement: usize) -> Option<Advice> {
        if !searched(self.rel, body) {
            return None;
        }
        let StatementKind::Assign(_, Rvalue::Binary(op, x, y)) = &body.blocks[block].statements[statement].kind else {
            return None;
        };
        let int = match (self.int_of(body, x), self.int_of(body, y)) {
            (Some(i), _) | (None, Some(i)) => i,
            _ => return None,
        };
        let site = Site { body, block, statement, op: *op, int };
        let params = unchanged_parameters(body);
        let param = |o: &Operand| self.parameter(body, o).filter(|p| params.contains(p));
        let constant = |o: &Operand| match o {
            Operand::Const(Const::Int { value, .. }) => Some(*value),
            _ => None,
        };
        let expr = self.expression(body, block, statement);
        match op {
            BinOp::Div | BinOp::Rem => self.divisor(&site, param(y)?, &expr),
            BinOp::Sub if !int.is_signed() => match (param(x), param(y), constant(y)) {
                (Some(a), Some(b), _) => self.ordered(&site, b, a, &expr),
                (Some(a), None, Some(c)) => self.minimum(&site, a, c, &expr),
                (_, Some(b), _) => self.bounded(&site, b, &expr),
                _ => None,
            },
            BinOp::Add | BinOp::Mul | BinOp::Shl | BinOp::Shr if !int.is_signed() || op_is_shift(*op) => {
                let single = [param(y), param(x).filter(|_| !op_is_shift(*op))];
                single.into_iter().flatten().find_map(|p| self.bounded(&site, p, &expr)).or_else(|| {
                    match (param(x), param(y)) {
                        (Some(a), Some(b)) if a != b && !op_is_shift(*op) => self.both_bounded(&site, a, b, &expr),
                        _ => None,
                    }
                })
            }
            _ => None,
        }
    }

    /// `d != 0` (or `d > 0`) for the divisor `d`.
    fn divisor(&self, site: &Site, d: Local, expr: &str) -> Option<Advice> {
        let ops: &[BinOp] = if site.int.is_signed() { &[BinOp::Ne, BinOp::Gt] } else { &[BinOp::Ne] };
        let c = ops
            .iter()
            .map(|op| Candidate::new(Term::Param(d), *op, Term::Int(0), d))
            .find(|c| self.proves(site, std::slice::from_ref(c)))?;
        let (name, function) = (self.name(site.body, d), item_path(self.rel.tcx.program, site.body.owner));
        let why = format!("nothing in `{function}` excludes 0 for the parameter `{name}`: {expr} panics when `{name}` is 0");
        self.advice(site.body, &c, why)
    }

    /// `b <= a` for the unsigned `a - b` of two parameters.
    fn ordered(&self, site: &Site, b: Local, a: Local, expr: &str) -> Option<Advice> {
        let c = Candidate::new(Term::Param(b), BinOp::Le, Term::Param(a), b);
        if !self.proves(site, std::slice::from_ref(&c)) {
            return self.bounded(site, b, expr);
        }
        let (a, b) = (self.name(site.body, a), self.name(site.body, b));
        let function = item_path(self.rel.tcx.program, site.body.owner);
        let why = format!("nothing in `{function}` shows that `{b}` is at most `{a}`: {expr} panics for calls with `{b} > {a}`");
        self.advice(site.body, &c, why)
    }

    /// `a >= c` for the unsigned `a - c` of a parameter and a constant.
    fn minimum(&self, site: &Site, a: Local, c: u128, expr: &str) -> Option<Advice> {
        let cand = Candidate::new(Term::Param(a), BinOp::Ge, Term::Int(c), a);
        self.proves(site, std::slice::from_ref(&cand)).then_some(())?;
        let name = self.name(site.body, a);
        let function = item_path(self.rel.tcx.program, site.body.owner);
        let why = format!("nothing in `{function}` shows that `{name}` is at least {c}: {expr} panics for calls with `{name} < {c}`");
        self.advice(site.body, &cand, why)
    }

    /// The weakest bound `p <= c` under which the operation is proven, unless it leaves `p` no useful value (`b <= 0`
    /// for `a + b`, `b <= 1` for `a * b`: the other operand is not bounded).
    fn bounded(&self, site: &Site, p: Local, expr: &str) -> Option<Advice> {
        let c = self.largest_bound(site, &[p])?;
        let neutral = match site.op {
            BinOp::Add => Some(0),
            BinOp::Mul => Some(1),
            _ => None,
        };
        if neutral.is_some_and(|n| c <= n) {
            return None;
        }
        let cand = Candidate::new(Term::Param(p), BinOp::Le, Term::Int(c), p);
        let name = self.name(site.body, p);
        let function = item_path(self.rel.tcx.program, site.body.owner);
        let why = match site.op {
            BinOp::Shl | BinOp::Shr => {
                format!("nothing in `{function}` bounds the parameter `{name}`: {expr} panics when `{name}` is larger than {c}")
            }
            _ => format!(
                "nothing in `{function}` bounds the parameter `{name}`: {expr} may overflow `{}` when `{name}` is \
                 larger than {c}",
                site.int.name()
            ),
        };
        self.advice(site.body, &cand, why)
    }

    /// The same bound on both operands, where no bound on one of them helps (advice without a quick fix).
    fn both_bounded(&self, site: &Site, a: Local, b: Local, expr: &str) -> Option<Advice> {
        let c = self.largest_bound(site, &[a, b])?;
        let (a, b) = (self.name(site.body, a), self.name(site.body, b));
        let function = item_path(self.rel.tcx.program, site.body.owner);
        let why = format!(
            "nothing in `{function}` bounds the parameters `{a}` and `{b}`: {expr} may overflow `{}` when they are \
             large",
            site.int.name()
        );
        // there is no saturating multiplication operator, only the method of `std.num`
        let saturating = match site.op {
            BinOp::Mul => format!("`{a}.saturating_mul({b})`"),
            op => format!("`{}|`", op_symbol(op)),
        };
        let hint = format!(
            "add the preconditions `{a} <= {c}` and `{b} <= {c}` to the parameters `{a}` and `{b}` of `{function}` (or \
             other bounds whose {} fits in `{}`); the callers then show them where they call `{function}`. Or use \
             wrapping (`{}%`) or saturating ({saturating}) arithmetic where overflow is intended.",
            if site.op == BinOp::Mul { "product" } else { "sum" },
            site.int.name(),
            op_symbol(site.op),
        );
        Some(Advice { why, remedy: Remedy { hint, insertion: None } })
    }

    /// The largest `c` such that the operation is proven with `p <= c` for every parameter `p` of `params` (of one
    /// integer type), by bisection over the range of that type (the analyses prove more with a smaller bound).
    fn largest_bound(&self, site: &Site, params: &[Local]) -> Option<u128> {
        let with = |c: u128| -> Vec<Candidate> {
            params.iter().map(|p| Candidate::new(Term::Param(*p), BinOp::Le, Term::Int(c), *p)).collect()
        };
        self.proves(site, &with(0)).then_some(())?;
        let int = self.int_of(site.body, &Operand::Copy(Place::local(params[0])))?;
        let (mut lo, mut hi) = (0u128, int.range().1.max(0) as u128);
        while lo < hi {
            let mid = lo + (hi - lo).div_ceil(2);
            if self.proves(site, &with(mid)) { lo = mid } else { hi = mid - 1 }
        }
        Some(lo)
    }

    /// Whether one of the analyses proves the operation with `conds` assumed.
    fn proves(&self, site: &Site, conds: &[Candidate]) -> bool {
        let body = assumed(self.rel, site.body, conds);
        let block = moved(site.body, site.block, conds.len());
        match site.op {
            BinOp::Div | BinOp::Rem => proves_division(self.rel, &body, block, site.statement),
            _ => {
                self.overflow.proves(self.rel, &body, block, site.statement)
                    || proves_arithmetic(self.rel, &body, block, site.statement)
            }
        }
    }

    /// The advice of the precondition `c`.
    fn advice(&self, body: &Body, c: &Candidate, why: String) -> Option<Advice> {
        let cond = c.text(self.rel, body)?;
        let case = format!("`{}`", c.negated_text(self.rel, body)?);
        let remedy = suggestion(self.rel, body, c, &cond, &alternative(self.rel, body, &cond, &case));
        Some(Advice { why, remedy })
    }

    /// The parameter an operand holds: the parameter itself, or a temporary that is a copy of it (assigned once).
    fn parameter(&self, body: &Body, o: &Operand) -> Option<Local> {
        let mut l = o.place().and_then(Place::whole_local)?;
        for _ in 0..8 {
            if body.args().any(|a| a == l) {
                return Some(l);
            }
            let mut defs = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
                StatementKind::Assign(d, rv) if d.whole_local() == Some(l) => Some(rv),
                _ => None,
            });
            let (Some(Rvalue::Use(Operand::Copy(p) | Operand::Move(p))), None) = (defs.next(), defs.next()) else {
                return None;
            };
            l = p.whole_local()?;
        }
        None
    }

    fn int_of(&self, body: &Body, o: &Operand) -> Option<IntTy> {
        let ty = match o {
            Operand::Const(Const::Int { ty, .. }) => *ty,
            Operand::Copy(p) | Operand::Move(p) => self.rel.place_ty(&body.locals, p)?,
            _ => return None,
        };
        match self.rel.kind(ty) {
            TyKind::Int(i) => Some(*i),
            _ => None,
        }
    }

    fn name(&self, body: &Body, l: Local) -> String {
        body.local(l).name.clone().unwrap_or_default()
    }

    /// The operation as written (`` `a + b` ``), or "the operation" if its source text is long.
    fn expression(&self, body: &Body, block: usize, statement: usize) -> String {
        let span = body.blocks[block].statements[statement].origin.span;
        quoted_operation(&self.rel.tcx.program.module(self.rel.tcx.def_module(body.owner)).source, span)
    }
}

/// The source text at `span` of `source` quoted (`` `a + b` ``), or "the operation" if it is empty, spans lines or
/// is too long to read in a sentence.
pub(crate) fn quoted_operation(source: &str, span: Span) -> String {
    let text = source.get(span.lo..span.hi).unwrap_or_default();
    match text.contains('\n') || text.is_empty() || text.len() > 40 {
        true => "the operation".to_string(),
        false => format!("`{text}`"),
    }
}

fn op_is_shift(op: BinOp) -> bool {
    matches!(op, BinOp::Shl | BinOp::Shr)
}

/// The operator of an arithmetic operation (`+`).
fn op_symbol(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        _ => "",
    }
}
