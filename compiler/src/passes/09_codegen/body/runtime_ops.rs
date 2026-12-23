//! Runtime operations of hybrid borrow checking and destruction groups.

use std::fmt::Write as _;

use super::{FnCx, PlaceC, PlaceTy, lent_expr, local_expr, uncounted_holder};
use crate::datastructures::instrumentation::OwnershipRepr;
use crate::datastructures::layout::Metadata;
use crate::datastructures::ir::mir::{
    FieldAvailability, InstrId, Lent, Origin, PartialMember, Place, Projection, RtOp, RtOpKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::Cx;
use crate::passes::codegen::destruction::{Phase, avail_bit};
use crate::passes::codegen::symbols::{AVAIL_PARAM, c_str};
use crate::passes::codegen::ownership::OwnerWalk;

impl Cx<'_> {
    /// The ownership check `check` (`O`) of the owners in `owner` that are about to be installed into
    /// `destination`, in the lowering the plan gives it: a descent of the moved value, the interleaved walk, or
    /// the walk over the ownership parents (or the label comparison).
    fn ownership_check(&mut self, f: &FnCx, check: InstrId, owner: &Place, destination: &Place, site: &str) -> String {
        let o = self.place(f, owner);
        let Some(ty) = self.place_ty(&o) else { return String::new() };
        let (value, site) = (format!("&{}", o.expr), format!("&{site}"));
        let dest = self.place(f, destination);
        let lowered = self.ownership.descent(check).and_then(|scope| {
            let address = place_address(&dest);
            match self.ownership.repr() {
                OwnershipRepr::Interleaved => {
                    self.interleaved_check(scope, ty, &value, (&dest.root, &address), &site)
                }
                _ => Some(self.descent_check(scope, ty, &value, &address, &site)),
            }
        });
        let walk = match lowered {
            Some(lowered) => lowered,
            None => match self.mirror_owner_check(
                f.body,
                ty,
                &value,
                destination,
                &mut |cx, start| cx.place(f, start).expr,
                (&dest.root, &site),
            ) {
                Some(walk) => walk,
                None => self.owner_walk(OwnerWalk::NoAncestor, ty, &value, &dest.root, &site),
            },
        };
        // the measurement hook of the runtime counts the executed checks
        if walk.is_empty() { walk } else { format!("OOFRT_OWNERSHIP_CHECK(); {walk}") }
    }

    /// A destruction group (book: `hbc/destruction.md`, "The protocol"): each phase of the protocol on all members
    /// before the next phase starts; the lifetime check only if the group has a site (hybrid borrow checking may
    /// have proven it); uncounted link holders release nothing. Of a shell only the target's storage is checked
    /// and freed; of a destructor member only the user destructor runs; of a storage member only its root is checked
    /// (see [`PartialMember`]).
    pub(super) fn destroy_group(
        &mut self,
        f: &mut FnCx,
        places: &[Place],
        partial: &[(usize, PartialMember)],
        check: Option<InstrId>,
        origin: Origin,
    ) -> String {
        let site = check.map(|id| self.site(id, f.module, origin.span.lo));
        let site_arg = site.as_ref().map(|s| format!("&{s}")).unwrap_or_else(|| "NULL".to_string());
        let pcs: Vec<(PlaceC, TyId, Member)> = places
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let pc = self.place(f, p);
                let member = match partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m) {
                    Some(PartialMember::Shell) => Member::Shell,
                    Some(PartialMember::Storage) => Member::Storage,
                    Some(PartialMember::Destructor(fields)) => Member::Destructor(moved_conditions(f, fields)),
                    None if uncounted_holder(f.body, p) => Member::UncountedHolder,
                    None => Member::Value,
                };
                self.place_ty(&pc).map(|t| (pc, t, member))
            })
            .collect();
        let tys: Vec<TyId> = pcs.iter().map(|(_, t, _)| *t).collect();
        let tally = site.is_some() && self.group_tallies(&tys);
        let mut out = String::new();
        for phase in Phase::ALL {
            if (phase.checks() && site.is_none()) || (phase == Phase::Tally && !tally) {
                continue;
            }
            if phase == Phase::Hooks && tally {
                out.push_str("    oofrt_tally_end();\n");
            }
            for (pc, ty, member) in &pcs {
                // a destructor member destroys no storage: the storage of its remaining parts is checked by their
                // own members; the root is checked before its parts (see `Phase::Check`)
                if phase == Phase::Check && pc.root != "NULL" && !matches!(member, Member::Destructor(_)) {
                    let sfx = self.atomic_suffix(*ty);
                    let _ = writeln!(out, "    oofrt_check_unlinked{sfx}({}, {site_arg});", pc.root);
                }
                match member {
                    Member::Shell => {
                        let target = match self.kind(*ty) {
                            TyKind::Owner { target: t, .. } => *t,
                            _ => *ty,
                        };
                        self.shell_phase(&mut out, phase, target, &pc.expr, &site_arg)
                    }
                    Member::Destructor(moved) => {
                        if phase == Phase::Hooks
                            && let TyKind::Struct { def, .. } = self.kind(*ty)
                        {
                            let def = *def;
                            // never one that unpacks its receiver: it uses the receiver as a whole, so no field of
                            // the type is moved out
                            self.destructor_call_on(&mut out, def, &pc.expr, moved, "&(bool){false}");
                        }
                    }
                    // the root of a storage member is checked below
                    Member::Storage => {}
                    Member::UncountedHolder if matches!(phase, Phase::Tally | Phase::Release) => {}
                    _ => {
                        if let Some(g) = self.phase_glue(phase, *ty) {
                            let _ = writeln!(out, "    {g}(&{}, {site_arg});", pc.expr);
                        }
                    }
                }
            }
        }
        out
    }

    /// The C statement of a runtime operation.
    pub(super) fn rt_op(&mut self, f: &mut FnCx, op: &RtOp, origin: Origin) -> String {
        let site = self.site(op.id, f.module, origin.span.lo);
        if let Some(result) = &op.test {
            return self.test_op(f, &op.kind, &site, result);
        }
        match &op.kind {
            RtOpKind::Retain { link } => {
                let pc = self.place(f, link);
                let Some(ty) = self.place_ty(&pc) else { return String::new() };
                let s = self.retain_links(ty, &format!("&{}", pc.expr));
                format!("{s} /* {site} */")
            }
            RtOpKind::Release { link } => {
                let pc = self.place(f, link);
                let Some(ty) = self.place_ty(&pc) else { return String::new() };
                match self.release_link(ty, &pc.expr) {
                    release if release.is_empty() => format!("/* {site}: uncounted link */"),
                    release => format!("{release} /* {site} */"),
                }
            }
            RtOpKind::Replace { new, old } => format!("{} /* {site} */", self.replace_link(f, new, old)),
            RtOpKind::Expose { link, .. } => self.expose(f, link, &site),
            RtOpKind::CheckUnlinked { place } => self.check_unlinked(f, place, &format!("&{site}"), 0),
            RtOpKind::CheckIsolated { place } => self.check_isolated(f, place, &site),
            RtOpKind::CheckBufferUnlinked { buffer } => {
                f.last_r_site = Some(site.clone());
                let pc = self.place(f, buffer);
                match self.buffer_lvalue(f, pc) {
                    Some((b, elem)) => {
                        let sfx = self.atomic_suffix(elem);
                        let storage = self.storage_root(elem, &format!("({b}).data"));
                        format!("oofrt_check_unlinked{sfx}({storage}, &{site});")
                    }
                    None => "/* relocation check on a non-buffer */".to_string(),
                }
            }
            RtOpKind::EnterView { place, mutable, .. } => {
                let (root, atomic) = self.root_and_atomic(f, place);
                format!("oofrt_enter_view({root}, {mutable}, {atomic}, &{site});")
            }
            RtOpKind::ExitView { place, mutable } => {
                let (root, atomic) = self.root_and_atomic(f, place);
                format!("oofrt_exit_view({root}, {mutable}, {atomic}); /* {site} */")
            }
            RtOpKind::CheckAccess { place, write, lent: Lent::No } => {
                let (root, atomic) = self.root_and_atomic(f, place);
                format!("oofrt_check_access({root}, {write}, {atomic}, &{site});")
            }
            RtOpKind::CheckAccess { place, write, lent } => {
                let (root, atomic) = self.root_and_atomic(f, place);
                format!("oofrt_check_access_lent({root}, {write}, {}, {atomic}, &{site});", lent_expr(lent))
            }
            RtOpKind::AcquireLocks { targets } => self.lock(f, op.id, targets, &site),
            RtOpKind::InnerMark { root, place, depth, write, .. } => {
                format!("{} /* {site} */", self.inner_mark(f, root, place, *depth, *write))
            }
            RtOpKind::InnerLock { root, targets, .. } => self.inner_lock(f, root, targets, &site),
            RtOpKind::CheckNoLocksHeld => format!("oofrt_check_no_locks(&{site});"),
            RtOpKind::CheckLockOrder { targets } => self.check_lock_order(f, targets, &site),
            RtOpKind::CheckDistinctLocks { pairs } => self.check_distinct_locks(f, pairs, &site),
            RtOpKind::FailAssumption { text, .. } => {
                let msg = c_str(format!("the assumed condition `{text}` does not hold").as_bytes());
                format!("oofrt_fail(&{site}, {msg});")
            }
            RtOpKind::FailPrecondition { text, callee, .. } => {
                let msg = c_str(RtOpKind::precondition_message(text, callee.as_deref()).as_bytes());
                format!("oofrt_fail(&{site}, {msg});")
            }
            RtOpKind::FailUnreachable { reason } => {
                let msg = c_str(RtOpKind::unreachable_message(reason.as_deref()).as_bytes());
                format!("oofrt_fail(&{site}, {msg});")
            }
            RtOpKind::SetParent { owner, parent_place } => {
                let o = self.place(f, owner);
                let parent = match parent_place {
                    Some(p) => self.root_of(f, p),
                    None => "NULL".to_string(),
                };
                let Some(ty) = self.place_ty(&o) else { return String::new() };
                let walk = self.owner_walk(OwnerWalk::Reparent, ty, &format!("&{}", o.expr), &parent, "NULL");
                match self.receiver_field_bit(f, owner) {
                    Some(bit) => format!("if (({AVAIL_PARAM} >> {bit}) & 1) {{ {walk} }} /* {site} */"),
                    None => format!("{walk} /* {site} */"),
                }
            }
            RtOpKind::CheckNotAncestor { owner, destination } => {
                self.ownership_check(f, op.id, owner, destination, &site)
            }
            RtOpKind::CheckBounds { index, len } => {
                let i = self.operand(f, index, None);
                let l = self.operand(f, len, None);
                format!("oofrt_check_bounds((uint64_t)({i}), (uint64_t)({l}), &{site});")
            }
            RtOpKind::CheckMeasure { new, old } => {
                let (n, o) = (self.operand(f, new, None), self.operand(f, old, None));
                format!("oofrt_check_measure((uint64_t)({n}), (uint64_t)({o}), &{site});")
            }
        }
    }

    /// The C statement of a store of the counted link in `new` over the counted link in `old`
    /// (`RtOpKind::Replace`): the new link is retained and the old one released, unless both lie in the same root
    /// (with the metadata in a table: unless they are the same address, which is cheaper to see).
    fn replace_link(&mut self, f: &FnCx, new: &Place, old: &Place) -> String {
        let (new, old) = (self.place(f, new), self.place(f, old));
        let (Some(new_ty), Some(old_ty)) = (self.place_ty(&new), self.place_ty(&old)) else { return String::new() };
        let retain = self.count_link("oofrt_retain", new_ty, &new.expr);
        let release = self.count_link("oofrt_release", old_ty, &old.expr);
        if retain.is_empty() || release.is_empty() {
            return format!("{retain} {release}");
        }
        let same = match self.headers.metadata() {
            Metadata::Table => format!("(const void *)({}) == (const void *)({})", new.expr, old.expr),
            Metadata::Header => format!("{} == {}", self.link_root(new_ty, &new.expr), self.link_root(old_ty, &old.expr)),
        };
        format!("if (!({same})) {{ {retain} {release} }}")
    }

    /// The C statement that records the target of the link or slice in `link` with its root among the exposed
    /// objects (`RtOpKind::Expose`); none for a link without root, and none with the metadata in a table, which
    /// knows the root of every address (hybrid borrow checking has removed the operation then).
    fn expose(&mut self, f: &FnCx, link: &Place, site: &str) -> String {
        let pc = self.place(f, link);
        let Some(ty) = self.place_ty(&pc) else { return String::new() };
        let e = &pc.expr;
        let root = self.link_root(ty, e);
        if root == "NULL" || self.headers.metadata() == Metadata::Table {
            return format!("/* {site}: nothing to record */");
        }
        let size =
            |cx: &mut Self, t: TyId| if cx.is_zst(t) { "0".to_string() } else { format!("sizeof({})", cx.cty_ref(t)) };
        match self.kind(ty).clone() {
            TyKind::Slice { elem, .. } => {
                let size = size(self, elem);
                format!("oofrt_expose(({e}).ptr, ({e}).len * {size}, {root}); /* {site} */")
            }
            _ => {
                let size = size(self, self.link_target(ty));
                format!("oofrt_expose({}, {size}, {root}); /* {site} */", self.link_address(ty, e))
            }
        }
    }

    /// The C statement of the test of a memory predicate (D104): the check `op` with a copy of its site whose result
    /// it clears instead of failing, then the result stored into `result`.
    fn test_op(&mut self, f: &mut FnCx, op: &RtOpKind, site: &str, result: &Place) -> String {
        let q = "&oof_q";
        let check = match op {
            RtOpKind::CheckUnlinked { place } => {
                let path = u64::from(self.through_counted_link(f, place));
                self.check_unlinked(f, place, q, path)
            }
            RtOpKind::CheckAccess { place, write, .. } => {
                let (root, atomic) = self.root_and_atomic(f, place);
                format!("oofrt_check_access({root}, {write}, {atomic}, {q});")
            }
            RtOpKind::CheckNoLocksHeld => format!("oofrt_check_no_locks({q});"),
            RtOpKind::CheckNotAncestor { owner, destination } => {
                let o = self.place(f, owner);
                let dest = self.root_of(f, destination);
                let Some(ty) = self.place_ty(&o) else { return String::new() };
                self.owner_walk(OwnerWalk::Owns, ty, &format!("&{}", o.expr), &dest, q)
            }
            _ => "/* not a test */".to_string(),
        };
        let r = self.place(f, result);
        format!(
            "{{ bool oof_ok = true; oofrt_site oof_q = {site}; oof_q.result = &oof_ok; {check} {} = oof_ok; }}",
            r.expr
        )
    }

    /// The lifetime check of destroying the value at `place`, without destroying it (the test of `unlinked`): the
    /// check phase of the destruction-group protocol on the group of `place` alone — the heap roots its value owns
    /// and, if `place` is a whole root, the root containing it (see [`Self::destroy_group`]); for a part of a root
    /// (a field), only what it owns, like the check of an overwrite of that part (D159). `path`: the number of links
    /// into the root containing `place` that are the access path itself and do not count (D130).
    fn check_unlinked(&mut self, f: &FnCx, place: &Place, site: &str, path: u64) -> String {
        let pc = self.place(f, place);
        let Some(ty) = self.place_ty(&pc) else { return String::new() };
        let mut checks = Vec::new();
        // the root before its parts (see `Phase::Check`)
        if pc.root != "NULL" && place.is_whole_root() {
            let sfx = self.atomic_suffix(ty);
            checks.push(match path {
                0 => format!("oofrt_check_unlinked{sfx}({}, {site});", pc.root),
                n => format!("oofrt_check_linked_at_most{sfx}({}, {n}, {site});", pc.root),
            });
        }
        if let Some(g) = self.phase_glue(Phase::Check, ty) {
            checks.push(format!("{g}(&{}, {site});", pc.expr));
        }
        checks.join(" ")
    }

    /// The isolation check `T` of the value at `place`, which moves into shared-mutable storage: the isolation walk
    /// of a value given to a context, without a frame root of its own. No counted link points into the heap roots
    /// the value owns; shared-mutable objects it owns are not entered, since links to them need their lock.
    fn check_isolated(&mut self, f: &FnCx, place: &Place, site: &str) -> String {
        let pc = self.place(f, place);
        let Some(ty) = self.place_ty(&pc) else { return String::new() };
        let walk = self.isolation_walk(ty, &format!("&{}", pc.expr), "&iso");
        if walk.is_empty() {
            return String::new();
        }
        format!("{{ oofrt_iso iso = {{.self = NULL}}; {walk} oofrt_iso_finish(&iso, &{site}); }}")
    }

    /// Whether `place` is reached through a counted link: its last dereference is of a link (in a place other than
    /// an uncounted holder), whose contribution is part of the count of the root containing `place`.
    fn through_counted_link(&mut self, f: &FnCx, place: &Place) -> bool {
        let Some(k) = place.projection.iter().rposition(|p| *p == Projection::Deref) else { return false };
        let link = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
        let lc = self.place(f, &link);
        let is_link = self
            .place_ty(&lc)
            .is_some_and(|t| matches!(self.kind(t), TyKind::Link { .. }) && self.link_root(t, &lc.expr) != "NULL");
        is_link && !uncounted_holder(f.body, &link)
    }

    /// The header of the root containing `place` and whether its bookkeeping is atomic (the place's type is shared,
    /// see `concurrency.rs`).
    fn root_and_atomic(&mut self, f: &FnCx, place: &Place) -> (String, bool) {
        let pc = self.place(f, place);
        let atomic = match &pc.ty {
            PlaceTy::Ty(t) => self.atomic(*t),
            PlaceTy::SliceTarget { elem, .. } | PlaceTy::BufferTarget { elem, .. } => self.atomic(*elem),
            // the variant of an enum: decided by the enum
            PlaceTy::Variant { .. } => {
                let mut whole = place.clone();
                whole.projection.pop();
                return (pc.root, self.root_and_atomic(f, &whole).1);
            }
        };
        (pc.root, atomic)
    }

    /// The code of `phase` for a shell (the owner lvalue `owner` of an object of type `target`): the lifetime check
    /// of the target's storage (if it has a header), and freeing it; the remaining parts of the target are members
    /// of their own, so the other phases do nothing.
    fn shell_phase(&self, out: &mut String, phase: Phase, target: TyId, owner: &str, site_arg: &str) {
        match phase {
            Phase::Check => {
                if let Some(header) = self.object_header(target, &format!("(void *){owner}")) {
                    let sfx = self.atomic_suffix(target);
                    let _ = writeln!(out, "    if ({owner}) oofrt_check_unlinked{sfx}({header}, {site_arg});");
                }
            }
            Phase::Free => {
                let free = self.free_call(target, &format!("(void *){owner}"));
                let _ = writeln!(out, "    if ({owner}) {{ {free} {owner} = NULL; }}");
            }
            Phase::Tally | Phase::Precheck | Phase::Hooks | Phase::Release => {}
        }
    }

    /// The availability bit of the receiver field `place` lies in, if `place` is a field (or a part of one) of the
    /// receiver of an implicit destructor: the destroyed object may have been partially moved out, so bookkeeping on
    /// the field applies only if the mask passed to the destructor ([`AVAIL_PARAM`]) marks it available.
    fn receiver_field_bit(&self, f: &FnCx, place: &Place) -> Option<u32> {
        self.typed.implicit_destructor_owner(f.body.owner)?;
        match place.projection.first() {
            Some(Projection::Field(i)) if f.body.args().next() == Some(place.local) => Some(avail_bit(*i)),
            _ => None,
        }
    }
}

/// How a member of a destruction group takes part in the protocol.
enum Member {
    /// a value: all its parts take part
    Value,
    /// a link holder whose link is not counted: it releases nothing
    UncountedHolder,
    /// an owner whose target has been (partially) moved out: only the target's storage takes part
    Shell,
    /// a local with a header that is not destroyed as a whole: only its frame storage takes part (the lifetime
    /// check of its root)
    Storage,
    /// a partially moved struct: only its user destructor runs, told which fields are unavailable (the C condition
    /// under which each field has been moved out, `None`: available)
    Destructor(Vec<Option<String>>),
}

/// The C conditions under which the fields of a destructor member have been moved out (`None`: available).
fn moved_conditions(f: &FnCx, fields: &[FieldAvailability]) -> Vec<Option<String>> {
    fields
        .iter()
        .map(|a| match a {
            FieldAvailability::Available => None,
            FieldAvailability::MovedOut => Some("1".to_string()),
            FieldAvailability::Flags(flags) => {
                let set: Vec<String> = flags.iter().map(|l| local_expr(f, *l)).collect();
                Some(format!("!({})", set.join(" && ")))
            }
        })
        .collect()
}

/// C expression (`uintptr_t`) of the address of a place: of its storage, or of the first element of an unsized
/// slice or array target.
fn place_address(pc: &PlaceC) -> String {
    match &pc.ty {
        PlaceTy::Ty(_) | PlaceTy::Variant { .. } => format!("(uintptr_t)&{}", pc.expr),
        PlaceTy::SliceTarget { fat, .. } => format!("(uintptr_t)({fat}).ptr"),
        PlaceTy::BufferTarget { buf, .. } => format!("(uintptr_t)({buf}).data"),
    }
}
