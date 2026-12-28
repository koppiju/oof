//! The lowering of the ownership checks (`O`) as a *descent* (book: `hbc/ownership-forest.md`, "Representations").
//!
//! The rule an `O` check enforces is "the root `Y` containing the destination is not the object `X` of a moved
//! owner and is not owned, directly or indirectly, by `X`". The parent walk answers it from `Y` upwards and needs
//! an ownership parent in every object on the way. The descent answers it from the moved value downwards: it
//! visits the heap roots the value owns, transitively, and compares the address range of each with the address of
//! the destination. It reads the owners stored in the visited roots and nothing else, so it needs no metadata in
//! any object and no bookkeeping when an owner moves.
//!
//! *Exactness.* The roots owned transitively by the moved value are exactly `X` and the roots `X` owns, and a
//! place lies in a root iff its address lies in the root's storage, so the descent fails iff the rule is
//! violated. The ownership forest is acyclic before the check (the invariant the checks maintain), so the
//! descent visits every root once and terminates. Moved-out owner slots hold null, as for destruction.
//!
//! *Pruning.* The descent only visits roots whose type can own a root the destination may lie in
//! ([`DescentScope::visits`], the same type relation that keeps the parent updates of a parent walk), and only
//! compares roots of a possible destination root type ([`DescentScope::compares`]). A root that is not visited
//! cannot be `Y` or own `Y`, by the type relations.
//!
//! *Shared-mutable storage.* The descent reads the owners stored in the roots it visits. Roots owned by the moved
//! value are reachable by other threads only as far as they are shared-mutable (`sync`): contexts receive
//! isolated values, whose links lead to shared-mutable storage only. The descent therefore never reads the
//! contents of shared-mutable storage. A check whose descent would have to (some `sync` storage below the moved
//! value holds owners of roots the descent has to visit) is not lowered as a descent: it keeps the parent walk,
//! and with it the parent updates it observes ([`OwnershipPlan::reads_forest_words`]).
//!
//! *Interleaving.* With [`OwnershipRepr::Interleaved`] the ownership parents are maintained as for the parent
//! walk, and code generation runs both walks in turn for the checks planned here; whichever finishes first
//! decides. Both are exact, so the combination is.

use std::collections::HashMap;

use super::super::sorted_defs;
use super::super::types::{TySet, TypeRel};
use super::{dest_roots, needed_parents};
use crate::datastructures::instrumentation::OwnershipRepr;
use crate::datastructures::ir::mir::{Body, Place, RtOpKind, StatementKind};
use crate::datastructures::layout::{DescentScope, OwnershipPlan};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashMap;

/// Decides for every ownership check in `bodies` whether it descends the moved value.
pub(crate) fn plan(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, repr: OwnershipRepr) -> OwnershipPlan {
    let mut descents = HashMap::new();
    if repr.descends() {
        for def in sorted_defs(bodies) {
            let body = &bodies[&def];
            let statements = body.blocks.iter().flat_map(|bb| bb.statements.iter());
            for st in statements {
                // the test of `owns` compares object identities and keeps its own lowering
                if let StatementKind::Rt(op) = &st.kind
                    && op.test.is_none()
                    && let RtOpKind::CheckNotAncestor { owner, destination } = &op.kind
                    && let Some(scope) = descent_scope(rel, body, owner, destination)
                {
                    descents.insert(op.id, scope);
                }
            }
        }
    }
    OwnershipPlan::new(repr, descents)
}

/// The scope of the descent of the check "the owners in `owner` are installed into `destination`", or `None` if
/// the check cannot be lowered as a descent.
fn descent_scope(rel: &TypeRel, body: &Body, owner: &Place, destination: &Place) -> Option<DescentScope> {
    let scope = scope_of(rel, body, destination);
    (!owns_through_shared_storage(rel, body, owner, &scope)).then_some(scope)
}

/// The roots a check with the destination `destination` compares and visits.
fn scope_of(rel: &TypeRel, body: &Body, destination: &Place) -> DescentScope {
    let destinations = dest_roots(rel, body, destination).unwrap_or_else(TySet::all);
    let ancestors = needed_parents(rel, &destinations);
    DescentScope { any: destinations.all || ancestors.all, destinations: destinations.set, ancestors: ancestors.set }
}

/// Whether the value in `owner` may own a root that the destination `destination` may lie in, or own, through
/// shared-mutable storage: other threads may then install owners below the value at any time (under the lock of
/// that storage). Such an ownership is invisible to a descent (it does not read shared-mutable storage) and to the
/// origin facts of a single thread (`origins`).
pub(super) fn may_own_destination_through_shared_storage(
    rel: &TypeRel,
    body: &Body,
    owner: &Place,
    destination: &Place,
) -> bool {
    owns_through_shared_storage(rel, body, owner, &scope_of(rel, body, destination))
}

/// See [`may_own_destination_through_shared_storage`], for the roots of `scope`; values of unknown type may.
fn owns_through_shared_storage(rel: &TypeRel, body: &Body, owner: &Place, scope: &DescentScope) -> bool {
    rel.place_ty(&body.locals, owner).is_none_or(|value| reads_shared_storage(rel, value, scope))
}

/// Whether the descent of a value of type `value` in `scope` would read owners stored in shared-mutable storage:
/// the value, or a root it owns that the descent visits, stores `sync` contents inline that own a visited root.
fn reads_shared_storage(rel: &TypeRel, value: TyId, scope: &DescentScope) -> bool {
    let owned = rel.heap_roots_of_value(value);
    if owned.all {
        return true;
    }
    let visited = owned.set.iter().copied().filter(|r| scope.visits(*r));
    std::iter::once(value).chain(visited).any(|root| {
        rel.inline_types(root).into_iter().any(|part| match rel.kind(part) {
            TyKind::Sync { inner: contents, .. } => {
                let children = rel.owned_children(*contents);
                children.all || children.set.iter().any(|c| scope.visits(*c))
            }
            _ => false,
        })
    })
}
