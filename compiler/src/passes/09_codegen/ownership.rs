//! Ownership glue: per-type C functions that visit every owner stored in a value — inline, or in the elements of
//! growable arrays stored inline — for the ownership checks (`O`) and their bookkeeping (`o`).
//!
//! All glue functions have the signature `oof_<walk>_N(T *p, oofrt_header *h, const oofrt_site *site)` (the glue of a
//! growable array also updates or checks its element storage, see `Cx::visit_storage`):
//!
//! - `oof_reparent_N`: `o` — the value has been stored into the root `h` (NULL: a frame or a global);
//! - `oof_noancestor_N`: `O` — the value is about to be stored into the root `h`; no object it owns may be `h` or an
//!   ownership ancestor of `h`;
//! - `oof_relabel_N` (label representation only): every object owned by the value, *transitively* (through owners),
//!   gets the ownership root `h`;
//! - `oof_owns_N`: the test of `owns` (D104), in every lowering — no object or element storage owned by the
//!   value, transitively, may be `h` (a descent through the owned objects: O(size of the value), and it changes
//!   nothing, unlike the `O` check of the label representation).
//!
//! What each walk does per owned object depends on what the header word of the ownership forest holds
//! ([`ForestWord`]; book: `hbc/ownership-forest.md`, "Representations"):
//!
//! | walk | parents | labels |
//! |---|---|---|
//! | `o` | set the parent: O(1) | set the root; if it changed, relabel the subtree: O(subtree) |
//! | `O` | walk the parents from `h`: O(depth of `h`) | detach the object (see below), compare `h`'s root with it: O(1) |
//!
//! The checks lowered as a descent of the moved value, alone or interleaved with the walk up the ownership parents,
//! do not come here (`descent.rs`); the checks these lowerings keep as walks over the ownership parents do.
//!
//! The label check relies on the object being an ownership root when it is installed. MIR construction moves the
//! value into a temporary first in most cases (whose `o` already made it a root), but `push`, `replace` and `swap`
//! may install an owner straight out of a heap place; the check then *detaches* the object first, i.e. relabels it as
//! the root it conceptually is after it has been moved out of its old place. The `o` that follows the store
//! relabels it again.
//!
//! Heap roots of types whose header has no ownership parent (`headers.rs`) are skipped: no ownership operation
//! concerns the ownership trees they can be part of (`passes::hbc::headers`).

use std::fmt::Write;

use super::Cx;
use super::types::OptRepr;
use super::work_list::StepOf;
use crate::datastructures::types::ty::{TyId, TyKind};

/// What the header word of the ownership forest holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ForestWord {
    /// the ownership parent of the root
    Parent,
    /// the root of the ownership tree of the root
    Label,
}

/// What an ownership glue function does with each owned object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum OwnerWalk {
    /// `o`: the owned objects are now owned by the root `h`
    Reparent,
    /// `O`: no owned object may be `h` or an ancestor of it
    NoAncestor,
    /// label representation: every transitively owned object gets the root `h`
    Relabel,
    /// the test of `owns`: no transitively owned object or element storage may be `h`
    Owns,
}

impl OwnerWalk {
    fn name(self) -> &'static str {
        match self {
            OwnerWalk::Reparent => "reparent",
            OwnerWalk::NoAncestor => "noancestor",
            OwnerWalk::Relabel => "relabel",
            OwnerWalk::Owns => "owns",
        }
    }
}

impl<'a> Cx<'a> {
    /// What the header word of the ownership forest holds in this program.
    fn forest_word(&self) -> ForestWord {
        if self.ownership.repr().labels() { ForestWord::Label } else { ForestWord::Parent }
    }

    /// C statement applying `walk` to the owners stored in the value `*ptr` of type `ty` (`h`: the parent /
    /// destination / root header expression, `site`: the site expression).
    pub(crate) fn owner_walk(&mut self, walk: OwnerWalk, ty: TyId, ptr: &str, h: &str, site: &str) -> String {
        self.owner_walk_at(walk, ty, ptr, h, site, 0)
    }

    /// [`Self::owner_walk`] inside `depth` blocks of directly nested owners (`**T`), which declare `o0`, `o1`, ...
    fn owner_walk_at(&mut self, walk: OwnerWalk, ty: TyId, ptr: &str, h: &str, site: &str, depth: usize) -> String {
        if let Some(target) = self.owner_target(ty) {
            let tcty = self.cty_ref(target);
            let o = format!("o{depth}");
            let stmt = self.visit_owned(walk, target, &o, h, site, depth);
            return match stmt.is_empty() {
                true => stmt,
                false => format!("{{ {tcty} *{o} = *({ptr}); if ({o}) {{ {stmt} }} }}"),
            };
        }
        let Some(g) = self.owner_walk_glue(walk, ty) else { return String::new() };
        if !self.defers(StepOf::Walk(walk), ty) {
            return format!("{g}({ptr}, {h}, {site});");
        }
        let step = Self::walk_step_name(walk, ty);
        let cty = self.cty_ref(ty);
        let item = self.work_trampoline(&step, &format!("{step}(({cty} *)p, (oofrt_header *)aux, site);"));
        Self::push_work(&item, ptr, h, site)
    }

    /// C statements of `walk` for one owned object `o` (its payload pointer, not null) of type `target`; nothing
    /// for an object whose header has no ownership parent.
    fn visit_owned(&mut self, walk: OwnerWalk, target: TyId, o: &str, h: &str, site: &str, depth: usize) -> String {
        let Some(obj) = self.object_parent_header(target, o) else { return String::new() };
        // relabels every object owned (transitively) by `o` with `root`
        let relabel_below =
            |cx: &mut Self, root: &str| cx.owner_walk_at(OwnerWalk::Relabel, target, o, root, "NULL", depth + 1);
        match (self.forest_word(), walk) {
            (ForestWord::Parent, OwnerWalk::Reparent) => format!("oofrt_set_parent({obj}, {h});"),
            (ForestWord::Parent, OwnerWalk::NoAncestor) => {
                format!("oofrt_check_not_ancestor({obj}, {h}, {site});")
            }
            (ForestWord::Label, OwnerWalk::Reparent) => {
                let r = format!("oof_r{depth}");
                let relabel = relabel_below(self, &r);
                format!("oofrt_header *{r} = oofrt_set_root({obj}, {h}); if ({r}) {{ {relabel} }}")
            }
            (ForestWord::Label, OwnerWalk::NoAncestor) => {
                let x = format!("oof_x{depth}");
                let relabel = relabel_below(self, &x);
                format!(
                    "oofrt_header *{x} = {obj}; if (oofrt_set_root({x}, NULL)) {{ {relabel} }} \
                     oofrt_check_not_root({x}, {h}, {site});"
                )
            }
            (_, OwnerWalk::Relabel) => {
                let relabel = relabel_below(self, h);
                format!("oofrt_set_owner({obj}, {h}); OOFRT_OWNERSHIP_STEP(); {relabel}")
            }
            (_, OwnerWalk::Owns) => {
                let below = self.owner_walk_at(OwnerWalk::Owns, target, o, h, site, depth + 1);
                format!("oofrt_check_not_same({obj}, {h}, {site}); {below}")
            }
        }
    }

    /// The element storage `storage` (a header expression, not null) of a growable array stored in the value: the
    /// storage is not a parent of any object, but records the root holding the handle so that an `O` check whose
    /// destination lies in the storage continues there (runtime: `OOFRT_STORAGE_TAG`). An `O` on the value also
    /// rejects the storage itself as destination (the array would be stored in its own elements).
    fn visit_storage(&self, walk: OwnerWalk, storage: &str, h: &str, site: &str) -> String {
        match (self.forest_word(), walk) {
            (ForestWord::Parent, OwnerWalk::Reparent) => format!("oofrt_set_storage_parent({storage}, {h});"),
            (ForestWord::Parent, OwnerWalk::NoAncestor) => {
                format!("oofrt_check_not_ancestor({storage}, {h}, {site});")
            }
            (ForestWord::Label, OwnerWalk::Reparent) => format!("oofrt_set_storage_root({storage}, {h});"),
            (ForestWord::Label, OwnerWalk::NoAncestor) => format!(
                "oofrt_set_storage_root({storage}, NULL); oofrt_check_not_root({storage}, {h}, {site});"
            ),
            (_, OwnerWalk::Relabel) => format!("oofrt_set_owner({storage}, oofrt_tag_storage({h}));"),
            (_, OwnerWalk::Owns) => format!("oofrt_check_not_same({storage}, {h}, {site});"),
        }
    }

    /// C expression of the parent or root label (`storage_owner` of `oofrt_buffer_reserve_one`) that new element
    /// storage of a growable array whose handle lies in the root `holder` gets.
    pub(crate) fn storage_owner(&self, holder: &str) -> String {
        match self.forest_word() {
            ForestWord::Parent => format!("oofrt_storage_parent_of({holder})"),
            ForestWord::Label => format!("oofrt_storage_root_of({holder})"),
        }
    }

    /// The pointee type if `ty` is an owner or an optional owner represented as a nullable pointer.
    pub(crate) fn owner_target(&self, ty: TyId) -> Option<TyId> {
        match self.kind(ty) {
            TyKind::Owner { target: t, .. } => Some(*t),
            TyKind::Optional(i) if matches!(self.opt_repr(*i), OptRepr::Ptr) => match self.kind(*i) {
                TyKind::Owner { target: t, .. } => Some(*t),
                _ => None,
            },
            _ => None,
        }
    }

    /// Name of the ownership glue of `walk` for `ty`, or `None` if values of the type store no owners.
    fn owner_walk_glue(&mut self, walk: OwnerWalk, ty: TyId) -> Option<String> {
        if self.is_zst(ty) || !self.tcx().holds_owners(ty) {
            return None;
        }
        if let Some(name) = self.owner_walk_names.get(&(walk, ty)) {
            return Some(name.clone());
        }
        let name = format!("oof_{}_{}", walk.name(), ty.0);
        let cty = self.cty_ref(ty);
        let _ = writeln!(self.glue_protos, "static void {name}({cty} *p, oofrt_header *h, const oofrt_site *site);");
        if self.is_recursive(ty) {
            let step = Self::walk_step_name(walk, ty);
            let params = format!("{cty} *p, oofrt_header *h, const oofrt_site *site");
            let _ = writeln!(self.glue_protos, "static void {step}({params});");
        }
        self.owner_walk_names.insert((walk, ty), name.clone());
        self.owner_walk_queue.push((walk, ty));
        Some(name)
    }

    /// Name of the step of the ownership glue of `walk` for the recursive type `ty` (`work_list.rs`).
    fn walk_step_name(walk: OwnerWalk, ty: TyId) -> String {
        format!("oof_{}_{}_step", walk.name(), ty.0)
    }

    /// Emits the ownership glue of `walk` for `ty`; for a recursive type, an entry and a step that defers the walk
    /// of nested recursive values to the work list (`work_list.rs`): the walks only write headers of distinct objects
    /// or check them, so their order does not matter (the relabeling an `O` check of the label representation does
    /// before comparing roots is a different walk, which completes before the comparison).
    pub(crate) fn gen_owner_walk_glue(&mut self, walk: OwnerWalk, ty: TyId) {
        let name = self.owner_walk_names[&(walk, ty)].clone();
        let cty = self.cty(ty);
        let body = match self.is_recursive(ty) {
            true => self.generating_step(StepOf::Walk(walk), |cx| cx.owner_walk_body(walk, ty)),
            false => self.owner_walk_body(walk, ty),
        };
        let params = format!("{cty} *p, oofrt_header *h, const oofrt_site *site");
        let body = format!("    (void)h; (void)site;\n{body}");
        if self.is_recursive(ty) {
            let step = Self::walk_step_name(walk, ty);
            self.emit_split_glue(&name, &step, &params, "p, h, site", &body);
        } else {
            let _ = writeln!(self.glue_bodies, "static void {name}({params}) {{\n{body}}}\n");
        }
    }

    /// The statements of the ownership glue of `walk` for `ty` (on the value `*p`).
    fn owner_walk_body(&mut self, walk: OwnerWalk, ty: TyId) -> String {
        let mut b = String::new();
        if let TyKind::Buffer(elem) = self.kind(ty)
            && let Some(header) = self.storage_parent_header(*elem, "p->data")
        {
            let storage = self.visit_storage(walk, &header, "h", "site");
            let _ = writeln!(b, "    if (p->data) {{ {storage} }}");
        }
        self.visit_parts(ty, &mut b, &mut |cx, b, part| {
            let s = cx.owner_walk(walk, part.ty, part.ptr, "h", "site");
            if !s.is_empty() {
                let _ = writeln!(b, "{}{s}", part.indent);
            }
        });
        b
    }
}
