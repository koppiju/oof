//! The suggestions of the search: for an entry whose check remains although the search shows it cannot fail, what
//! to write so that the normal build proves it and removes the check (check-fn itself removes nothing,
//! D-2026-12-21h).

use super::super::listing::Entry;
use super::{Proof, Verdict};

/// The suggestion for `e`, if its verdict is that it cannot fail by what the search found (not by the build).
pub(super) fn suggestion(e: &Entry) -> Option<String> {
    let Some(Verdict::CannotFail(proof)) = &e.verdict else { return None };
    if *proof == Proof::Compiler || e.kind == "precondition" {
        return None;
    }
    Some(match e.kind {
        "assume" => "write `ensure` instead of `assume`: where the compiler proves the condition, the normal build \
                     removes its check"
            .into(),
        "callee" => "the callee's checks cannot fail for the arguments of this call: give the callee the preconditions \
                     that state this (its hints say which), so that the normal build proves them at this call"
            .into(),
        // (with the advice of D242, the hint names the precondition)
        _ if e.why.is_some() => "state why it cannot fail, so that the normal build proves it and removes the check: \
                                 the hint says how"
            .into(),
        _ => "state why it cannot fail, so that the normal build proves it and removes the check: a precondition of \
              the function, a postcondition (`ensure`) of the function that computes its operands, or, in a loop, an \
              invariant that bounds the values (`while c ensure s <= i * 100`)"
            .into(),
    })
}
