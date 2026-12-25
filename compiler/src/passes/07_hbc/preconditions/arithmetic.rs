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

use super::{
    Advice, Candidate, Condition, Term, alternative, assumed, copied_from, moved, searched, suggestion, unchanged_parameters,
};
use crate::datastructures::instrumentation::Remedy;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Const, Local, Operand, Place, Rvalue, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::passes::hbc::bounds::proves_arithmetic;
use crate::passes::hbc::conditions::proves_division;
use crate::passes::hbc::ranges::OverflowProver;
use crate::passes::hbc::types::TypeRel;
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

/// The bounds of a parameter of which one must prove the operation before the largest one is searched.
const SMALL_BOUNDS: [u128; 3] = [0, 15, 255];

impl<'a, 'r> Arithmetic<'a, 'r> {
    /// The search with the range summaries of the program in `overflow`.
    pub(crate) fn new(rel: &'a TypeRel<'r>, overflow: OverflowProver) -> Arithmetic<'a, 'r> {
        Arithmetic { rel, overflow }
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
        self.advice(site.body, &c, !site.int.is_signed(), why)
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
        self.advice(site.body, &c, true, why)
    }

    /// `a >= c` for the unsigned `a - c` of a parameter and a constant.
    fn minimum(&self, site: &Site, a: Local, c: u128, expr: &str) -> Option<Advice> {
        let cand = Candidate::new(Term::Param(a), BinOp::Ge, Term::Int(c), a);
        self.proves(site, std::slice::from_ref(&cand)).then_some(())?;
        let name = self.name(site.body, a);
        let function = item_path(self.rel.tcx.program, site.body.owner);
        let why = format!("nothing in `{function}` shows that `{name}` is at least {c}: {expr} panics for calls with `{name} < {c}`");
        self.advice(site.body, &cand, true, why)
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
        let ty = format!("`{}` ({} bits)", site.int.name(), site.int.bits());
        let largest = self.is_largest(site, &[p], c);
        let exact = largest || op_is_shift(site.op) && c + 1 == u128::from(site.int.bits());
        let why = match site.op {
            BinOp::Shl | BinOp::Shr => format!(
                "nothing in `{function}` limits the parameter `{name}` enough: {expr} panics when `{name}` is larger than {c}, \
                 since {ty} can only be shifted by less than its number of bits"
            ),
            _ if largest => format!(
                "nothing in `{function}` limits the parameter `{name}` enough: {c} is the largest `{name}` for which \
                 {expr} fits in {ty}; any smaller limit works too"
            ),
            _ => format!(
                "nothing in `{function}` limits the parameter `{name}` enough: the compiler can prove that {expr} fits in \
                 {ty} for `{name}` up to {c}; any smaller limit works too"
            ),
        };
        self.advice(site.body, &cand, exact, why)
    }

    /// Whether `c` is exactly the largest value of the operands `params` for which the result fits: it fits for `c`
    /// and not for `c + 1`. Known only where the other operand is one of `params` too or a constant; elsewhere the
    /// bound is the largest one the analyses prove.
    fn is_largest(&self, site: &Site, params: &[Local], c: u128) -> bool {
        let StatementKind::Assign(_, Rvalue::Binary(op, x, y)) = &site.body.blocks[site.block].statements[site.statement].kind
        else {
            return false;
        };
        let value = |o: &Operand, v: u128| match o {
            Operand::Const(Const::Int { value, .. }) => Some(*value),
            _ => self.parameter(site.body, o).filter(|p| params.contains(p)).map(|_| v),
        };
        // (`None`: an operand is not known)
        let fits = |v: u128| {
            let (x, y) = (value(x, v)?, value(y, v)?);
            let result = match op {
                BinOp::Add => x.checked_add(y),
                BinOp::Sub => x.checked_sub(y),
                BinOp::Mul => x.checked_mul(y),
                _ => return None,
            };
            Some(result.is_some_and(|r| r <= site.int.range().1.max(0) as u128))
        };
        fits(c) == Some(true) && c.checked_add(1).and_then(fits) == Some(false)
    }

    /// The same bound on both operands, where no bound on one of them helps (advice without a quick fix).
    fn both_bounded(&self, site: &Site, a: Local, b: Local, expr: &str) -> Option<Advice> {
        let c = self.largest_bound(site, &[a, b])?;
        let conditions = [a, b].map(|p| Candidate::new(Term::Param(p), BinOp::Le, Term::Int(c), p).condition(self.rel, site.body, false));
        let largest = self.is_largest(site, &[a, b], c);
        let (a, b) = (self.name(site.body, a), self.name(site.body, b));
        let function = item_path(self.rel.tcx.program, site.body.owner);
        let ty = format!("`{}` ({} bits)", site.int.name(), site.int.bits());
        let bound = match largest {
            true => format!("{c} is the largest common limit for which {expr} fits in {ty}"),
            false => format!("the compiler can prove that {expr} fits in {ty} when both are at most {c}"),
        };
        let why = format!("nothing in `{function}` limits the parameters `{a}` and `{b}` enough: {bound}");
        let hint = format!(
            "add the preconditions `{a} <= {c}` and `{b} <= {c}` to the parameters `{a}` and `{b}` of `{function}` (or \
             other limits whose {} fits); the callers then show them where they call `{function}`.",
            if site.op == BinOp::Mul { "product" } else { "sum" },
        );
        let condition = match conditions {
            [Some(a), Some(b)] => Some(Condition {
                holds: format!("{} && {}", a.holds, b.holds),
                fails: format!("{} || {}", a.fails, b.fails),
                exact: false,
            }),
            _ => None,
        };
        Some(Advice { why, remedy: Remedy { hint, insertion: None }, alternative: None, condition })
    }

    /// The largest `c` such that the operation is proven with `p <= c` for every parameter `p` of `params` (of one
    /// integer type), by bisection over the range of that type (the analyses prove more with a smaller bound).
    fn largest_bound(&self, site: &Site, params: &[Local]) -> Option<u128> {
        let with = |c: u128| -> Vec<Candidate> {
            params.iter().map(|p| Candidate::new(Term::Param(*p), BinOp::Le, Term::Int(c), *p)).collect()
        };
        let int = self.int_of(site.body, &Operand::Copy(Place::local(params[0])))?;
        let mut hi = int.range().1.max(0) as u128;
        // (a bound of 0 proves nothing where a test before the operation excludes it, as `n > 2 && ..` does)
        let mut lo = SMALL_BOUNDS.into_iter().find(|c| *c <= hi && self.proves(site, &with(*c)))?;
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

    /// The advice of the precondition `c`; `exact`: see [`Condition::exact`].
    fn advice(&self, body: &Body, c: &Candidate, exact: bool, why: String) -> Option<Advice> {
        let cond = c.text(self.rel, body)?;
        let case = format!("`{}`", c.negated_text(self.rel, body)?);
        let remedy = suggestion(self.rel, body, c, &cond, "");
        let alternative = Some(alternative(self.rel, body, &cond, &case)).filter(|a| !a.is_empty());
        Some(Advice { why, remedy, alternative, condition: c.condition(self.rel, body, exact) })
    }

    /// The parameter an operand holds: the parameter itself, or a temporary that is a copy of it (assigned once).
    fn parameter(&self, body: &Body, o: &Operand) -> Option<Local> {
        copied_from(body, o).find(|l| body.args().any(|a| a == *l))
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
