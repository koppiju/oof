//! Result facts of compiler-known functions of the standard library: what the value returned by `n.max(1)`,
//! `a.min(b)`, `x.clamp(lo, hi)` or `b.saturating_pow(k)` is known to satisfy, in terms of the arguments.
//!
//! The conditions pass ([`super::conditions`]) and the range analysis ([`super::ranges`]) read these facts at the
//! calls, so that `x / n.max(1)` needs no division check and `m - k.min(m)` no overflow check.
//!
//! *Why a table.* The facts would follow from the bodies, but not cheaply: in an instance of `max` for an integer
//! type, `other < *this` is a call of `Ord::lt`, which calls `Ord::cmp` and compares the `Ordering` it returns, so a
//! summary of the body would need summaries of functions returning booleans and enums. The table names few
//! functions, each with a fact that follows from its body in a line (see [`KnownResult`]).
//!
//! *Soundness.* An entry applies only to an instance of the named generic function of the embedded standard
//! library (`std.cmp`, `std.num`; user modules cannot have these names) for a primitive integer type, whose order is
//! the built-in one: the floating-point `max`, `min` and `clamp` of `std.math` (NaN-aware) are other functions, and
//! instances for other `Ord` types (whose `cmp` is user code) get no facts. The functions only read their
//! arguments: a call of them changes nothing the facts of the caller are about.

use super::types::TypeRel;
use crate::datastructures::cix::CixOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::Callee;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::TyKind;

/// A compiler-known function, with what is known about the value it returns (arguments by their positions; a
/// receiver `this`, passed as a link, is argument 0 and stands for the value it points to).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KnownResult {
    /// `a.max(b)`: `if b < a { a } else { b }`, one of the two arguments and at least each of them
    Max,
    /// `a.min(b)`: `if b < a { b } else { a }`, one of the two arguments and at most each of them
    Min,
    /// `x.clamp(lo, hi)`: `lo` if `x < lo`, else `hi` if `hi < x`, else `x` (then `lo <= x <= hi`): in each case a
    /// value between `lo` and `hi` (arguments 1 and 2), whichever of them is smaller
    Clamp,
    /// `saturating_pow(b, k)` (or `b.saturating_pow(k)`): the exact power `b^k`, or the bound of the type on its side
    /// if that is out of range. If `b` (argument 0) is not 0, neither is the result; if `b` is positive, so is the
    /// result (`b^k >= 1`, or the largest value)
    SaturatingPow,
}

/// The compiler-known function `callee` calls, if any.
pub(crate) fn known_result(rel: &TypeRel, callee: &Callee) -> Option<KnownResult> {
    let Callee::Fn(f) = callee else { return None };
    match known_std_fn(rel, *f)? {
        ("std.cmp", "max") => Some(KnownResult::Max),
        ("std.cmp", "min") => Some(KnownResult::Min),
        ("std.cmp", "clamp") => Some(KnownResult::Clamp),
        ("std.num", "saturating_pow") => Some(KnownResult::SaturatingPow),
        _ => None,
    }
}

/// Whether the call is an intrinsic that counts bits of its argument (`cix.bits`: `popcount`, `leading_zeros`,
/// `trailing_zeros`): the result, of the type of the argument, is at least 0 and at most the width of that type, which
/// both counts of zeros are for the argument 0. The width fits the type (8 in an `i8`). What the methods of integers
/// return that are made from them (`x.count_ones()`, `x.leading_ones()`) follows by the summaries of their bodies.
pub(crate) fn counts_bits(callee: &Callee) -> bool {
    let Callee::Intrinsic { kind: Intrinsic::Cix(call), .. } = callee else { return false };
    matches!(call.op, CixOp::Popcount | CixOp::LeadingZeros | CixOp::TrailingZeros)
}

/// The module and name of the generic standard-library function that `f` is an instance of, if it returns a
/// primitive integer.
fn known_std_fn<'a>(rel: &TypeRel<'a>, f: DefId) -> Option<(&'a str, &'a str)> {
    let typed = rel.tcx.typed;
    let generic = *typed.generic_of.get(&f)?;
    matches!(rel.kind(typed.fns.get(&f)?.ret), TyKind::Int(_)).then_some(())?;
    let program = rel.tcx.program;
    let def = program.def(generic);
    matches!(def.kind, DefKind::Fn | DefKind::AssocFn).then_some(())?;
    Some((program.module(def.module).name.as_str(), def.name.as_str()))
}
