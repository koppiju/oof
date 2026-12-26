//! Midpoints of two unsigned values, as the bounds analysis ([`super::bounds`]) and the conditions pass
//! ([`super::conditions`]) see them: `mid = lo + (hi - lo) / 2` and `mid = (lo + hi) / 2`.
//!
//! The lowering computes each in consecutive statements of one block (`t = hi - lo; h = t / 2; mid = lo + h`, or
//! `s = lo + hi; mid = s / 2`). Arithmetic on unsigned integers panics instead of wrapping, so a midpoint that is
//! reached was computed exactly:
//!
//! - `lo + (hi - lo) / 2`: `hi - lo` did not panic, so `lo <= hi`, and `lo <= mid <= hi`; if `lo < hi`, `mid < hi`;
//! - `(lo + hi) / 2`: if `lo <= hi`, `lo <= mid <= hi`; if `lo < hi`, `mid < hi`.
//!
//! In between, `lo`, `hi`, `t`, `h` and `s` must keep their values: nothing may assign them, nor write through a link
//! that may lead to them. The first statement must not store its result in `lo` or `hi` itself (`hi = hi - lo`).
//!
//! What makes `mid = lo + h` a midpoint is the statements before it, not its text: the same assignment after `h = j` is
//! none. So a midpoint belongs to one statement of the body ([`Midpoints::of`]), also where the body has copies of it.
//!
//! (Mechanized as `halved_between`, `halved_below`, `averaged_between` and `averaged_below` of the bounds model.)

use std::collections::HashMap;
use std::marker::PhantomData;

use super::types::TypeRel;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Const, Local, Operand, RtOpKind, Rvalue, Statement, StatementKind};
use crate::datastructures::types::ty::TyKind;

/// How a midpoint is computed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    /// `lo + (hi - lo) / 2`: between `lo` and `hi` wherever it is reached
    Halved,
    /// `(lo + hi) / 2`: between `lo` and `hi` where `lo <= hi`
    Averaged,
}

/// A midpoint of the unsigned locals `lo` and `hi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Midpoint {
    pub lo: Local,
    pub hi: Local,
    pub form: Form,
}

/// The midpoints computed in a body, each by the assignment that computes it: the key is the address of its right-hand
/// side in the body, which stays borrowed and so identifies the statement like its position.
pub(crate) struct Midpoints<'b> {
    computed: HashMap<usize, Midpoint>,
    body: PhantomData<&'b Body>,
}

impl<'b> Midpoints<'b> {
    pub fn new(rel: &TypeRel, body: &'b Body) -> Midpoints<'b> {
        let unsigned = |l: Local| matches!(rel.kind(body.local(l).ty), TyKind::Int(i) if !i.is_signed());
        let mut computed = HashMap::new();
        for bb in &body.blocks {
            for (i, st) in bb.statements.iter().enumerate() {
                if let StatementKind::Assign(dest, rv) = &st.kind
                    && let Some(mid) = dest.whole_local().filter(|m| unsigned(*m))
                    && let Some(m) = midpoint(&bb.statements[..i], rv).filter(|m| unsigned(m.lo) && unsigned(m.hi))
                    && mid != m.lo
                    && mid != m.hi
                {
                    computed.insert(address(rv), m);
                }
            }
        }
        Midpoints { computed, body: PhantomData }
    }

    /// The midpoint that the assignment with the right-hand side `rv` computes, if it is one. `rv` has to be the one in
    /// the body: an equal one elsewhere, or a copy, is not known.
    pub fn of(&self, rv: &Rvalue) -> Option<Midpoint> {
        self.computed.get(&address(rv)).copied()
    }
}

/// What identifies an assignment of a borrowed body.
fn address(rv: &Rvalue) -> usize {
    std::ptr::from_ref(rv).addr()
}

/// The midpoint `rv` computes from the statements `before` it in its block (the last of them first).
fn midpoint(before: &[Statement], rv: &Rvalue) -> Option<Midpoint> {
    let (Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b)) = rv else { return None };
    match op {
        // `mid = lo + h`, `h = t / 2`, `t = hi - lo`
        BinOp::Add => {
            let (lo, h) = (local(a)?, local(b)?);
            let (h_at, t) = halved(before, h)?;
            let (t_at, (hi, lo2)) = defined(&before[..h_at], t, BinOp::Sub)?;
            let unchanged = !assigns(&before[t_at..], &[lo, hi]);
            (lo2 == lo && unchanged).then_some(Midpoint { lo, hi, form: Form::Halved })
        }
        // `mid = s / 2`, `s = lo + hi`
        BinOp::Div if is_two(b) => {
            let (s_at, (lo, hi)) = defined(before, local(a)?, BinOp::Add)?;
            (!assigns(&before[s_at..], &[lo, hi])).then_some(Midpoint { lo, hi, form: Form::Averaged })
        }
        _ => None,
    }
}

/// The statement that defines `h = t / 2` in `before` (its index) and `t`.
fn halved(before: &[Statement], h: Local) -> Option<(usize, Local)> {
    let (at, st) = last_assignment(before, h)?;
    match st {
        Rvalue::Binary(BinOp::Div, t, two) | Rvalue::UncheckedBinary(BinOp::Div, t, two) if is_two(two) => {
            Some((at, local(t)?))
        }
        _ => None,
    }
}

/// The statement that defines `t = x op y` in `before` (its index), with `x` and `y`.
fn defined(before: &[Statement], t: Local, op: BinOp) -> Option<(usize, (Local, Local))> {
    let (at, rv) = last_assignment(before, t)?;
    match rv {
        Rvalue::Binary(o, x, y) | Rvalue::UncheckedBinary(o, x, y) if *o == op => Some((at, (local(x)?, local(y)?))),
        _ => None,
    }
}

/// The last assignment to the whole local `l` among `before`, if `l` keeps its value from there on ([`assigns`]).
fn last_assignment(before: &[Statement], l: Local) -> Option<(usize, &Rvalue)> {
    let (at, rv) = before.iter().enumerate().rev().find_map(|(i, st)| match &st.kind {
        StatementKind::Assign(dest, rv) if dest.whole_local() == Some(l) => Some((i, rv)),
        _ => None,
    })?;
    (!assigns(&before[at + 1..], &[l])).then_some((at, rv))
}

/// Whether one of the statements may change one of the locals (or ends or starts its storage). A local may also change
/// without being named, by a write through a link to it (`*p = 9`) or by a destructor, so only statements that change
/// nothing but the local they name are followed.
fn assigns(statements: &[Statement], locals: &[Local]) -> bool {
    statements.iter().any(|st| match &st.kind {
        StatementKind::Assign(dest, _) => match dest.whole_local() {
            Some(l) => locals.contains(&l),
            None => true,
        },
        StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => locals.contains(l),
        StatementKind::Nop | StatementKind::CondObligation(_) | StatementKind::EmptyObligation(_) => false,
        // a check changes nothing but the local its result is stored in; other threads may write while a lock is
        // waited for
        StatementKind::Rt(op) => {
            let locks = matches!(op.kind, RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. });
            locks || op.test.as_ref().is_some_and(|p| p.whole_local().is_none_or(|l| locals.contains(&l)))
        }
        _ => true,
    })
}

/// The whole local an operand reads.
fn local(o: &Operand) -> Option<Local> {
    o.place().and_then(|p| p.whole_local())
}

fn is_two(o: &Operand) -> bool {
    matches!(o, Operand::Const(Const::Int { value: 2, .. }))
}
