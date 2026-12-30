//! Structs with values that no store of the program wrote.
//!
//! The range of a field is the hull of what the program stores there (`super::summaries_with_results`). A value of
//! the struct can also come from elsewhere ([`Unstored`]):
//!
//! - *from an operation without a body in the program*: an intrinsic can build the struct it returns, such as the
//!   `Overflowing[T]` of `add_overflow` and the `Exchange[T]` of `compare_exchange`. Its fields hold any value of
//!   their types;
//! - *from the storage of a global*, which is zero until the initializer has stored the value. A destructor or a
//!   constructor that runs during the initialization can read it. This applies to every global: also an initializer
//!   that looks like a constant can run code (`P LAST = 7u8` with an `@implicit` constructor), and a `@tls` global is
//!   initialized after the shared ones.

use std::collections::HashSet;

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The structs with values that no store of the program wrote.
#[derive(Debug, Default)]
pub(super) struct Unstored {
    /// those with values that an operation without a body made
    made: HashSet<DefId>,
    /// the type of such a value is not known: it may be any struct
    any_made: bool,
    /// those stored in global variables
    zeroed: HashSet<DefId>,
}

impl Unstored {
    pub fn of_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Unstored {
        let mut out = Unstored::default();
        for body in bodies.values() {
            for bb in &body.blocks {
                if let TerminatorKind::Call { callee, destination, .. } = &bb.terminator.kind
                    && makes_values(callee, bodies)
                {
                    match rel.place_ty(&body.locals, destination) {
                        Some(ty) => out.made.extend(stored_structs(rel, ty)),
                        None => out.any_made = true,
                    }
                }
            }
        }
        out.zeroed = rel.tcx.typed.statics.values().flat_map(|(ty, _)| stored_structs(rel, *ty)).collect();
        out
    }

    /// Whether a field of the struct `def` may hold any value of its type.
    pub fn is_made(&self, def: DefId) -> bool {
        self.any_made || self.made.contains(&def)
    }

    /// Whether the fields of the struct `def` may also be zero.
    pub fn is_zeroed(&self, def: DefId) -> bool {
        self.zeroed.contains(&def)
    }
}

/// Whether the result of a call can be a value that no body of the program built.
fn makes_values(callee: &Callee, bodies: &FxHashMap<DefId, Body>) -> bool {
    match callee {
        Callee::Fn(f) => !bodies.contains_key(f),
        Callee::Intrinsic { kind, .. } => match kind {
            Intrinsic::Cix(_) => true,
            // these hand over a value that exists: the old value of a place, an element, the result of a task
            Intrinsic::Replace | Intrinsic::Pop | Intrinsic::Join | Intrinsic::Cancel => false,
            // these return no struct
            Intrinsic::Println
            | Intrinsic::Print
            | Intrinsic::Ignore
            | Intrinsic::InPlace(_)
            | Intrinsic::Swap
            | Intrinsic::Len
            | Intrinsic::Push
            | Intrinsic::Reserve
            | Intrinsic::Cancelled
            | Intrinsic::Unlinked
            | Intrinsic::Owns
            | Intrinsic::Unviewed
            | Intrinsic::Unlocked => false,
        },
        // (a foreign function called through a pointer: its signature is part of what foreign code reaches, `fields`)
        Callee::Indirect(_) | Callee::Spawn(_) => false,
    }
}

/// The structs stored in a value of type `ty`, itself included.
fn stored_structs(rel: &TypeRel, ty: TyId) -> Vec<DefId> {
    let stored = rel.inline_types(ty).into_iter().filter_map(|t| match rel.kind(t) {
        TyKind::Struct { def, .. } => Some(*def),
        _ => None,
    });
    stored.collect()
}
