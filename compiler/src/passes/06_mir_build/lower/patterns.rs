//! Pattern tests and bindings.

use super::Builder;
use crate::datastructures::instrumentation::ViewHolder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{BindingMode, ExprId, LocalId, PatId, PatKind};
use crate::datastructures::ir::mir::{
    BlockId, Const, InstrId, Local, Operand, Origin, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::PTy;
use crate::utils::diag::Diag;
use super::scopes::HeldView;

/// A variable bound by a pattern: bound after all tests of the pattern (and its guard, see `guards`) succeeded.
pub(super) struct Bind {
    pub(super) local: LocalId,
    /// the matched part the variable is bound from
    pub(super) place: Place,
    pub(super) mode: BindingMode,
}

/// Maximum number of links and owners dereferenced to reach the type of a pattern.
const MAX_PATTERN_DEREFS: usize = 4;

impl Builder<'_, '_> {
    /// Continues in a new block if `cond` is `!fail_if`, jumps to `fail` otherwise.
    fn branch_on(&mut self, cond: Operand, fail_if: bool, fail: BlockId) {
        let ok = self.new_block();
        let (then, else_) = if fail_if { (fail, ok) } else { (ok, fail) };
        self.branch(cond, then, else_);
        self.cur = ok;
    }

    /// Continues if `a op b` holds, jumps to `fail` otherwise.
    fn test_cmp(&mut self, op: BinOp, a: Operand, b: Const, fail: BlockId) {
        let t = Place::local(self.temp(self.tcx.typed.common.bool));
        self.push(StatementKind::Assign(t.clone(), Rvalue::Binary(op, a, Operand::Const(b))));
        self.branch_on(Operand::Copy(t), false, fail);
    }

    /// Continues if the enum place holds the variant with discriminant `disc`, jumps to `fail` otherwise.
    fn test_discriminant(&mut self, place: Place, disc: i128, repr: TyId, fail: BlockId) {
        let t = self.temp(repr);
        self.push(StatementKind::Assign(Place::local(t), Rvalue::Discriminant(place)));
        self.test_cmp(BinOp::Eq, Operand::Copy(Place::local(t)), Const::Int { value: disc as u128, ty: repr }, fail);
    }

    /// The constant of a literal pattern value of type `ty`.
    fn pat_const(&self, value: i128, ty: TyId) -> Const {
        match self.kind(ty) {
            TyKind::Char => Const::Char(value as u8),
            TyKind::Bool => Const::Bool(value != 0),
            _ => Const::Int { value: value as u128, ty },
        }
    }

    /// Derefs links and owners until the place has the pattern's type.
    fn adjust(&self, mut p: Place, want: TyId) -> Place {
        for _ in 0..MAX_PATTERN_DEREFS {
            match self.place_ty(&p) {
                // a pattern on a part of a frozen value has its frozen type
                PTy::Ty(t) if self.tcx.same_but_frozen(t, want) => break,
                PTy::Ty(t) if matches!(self.kind(t), TyKind::Link { .. } | TyKind::Owner { .. }) => {
                    p = p.project(Projection::Deref)
                }
                _ => break,
            }
        }
        p
    }

    /// Emits the tests of a pattern against `place`; control continues in `self.cur` on success and jumps to
    /// `fail` otherwise. Returns the bindings to perform on success.
    pub(super) fn test_pat(&mut self, pat: PatId, place: Place, fail: BlockId) -> Vec<Bind> {
        let hir = self.hir;
        let pt = hir.pat(pat);
        let saved = std::mem::replace(&mut self.origin, Origin { span: pt.span, node: pt.origin });
        let place = self.adjust(place, pt.ty);
        let mut binds = Vec::new();
        match &pt.kind {
            PatKind::Wild => {}
            PatKind::Binding { local, mode } => binds.push(Bind { local: *local, place, mode: *mode }),
            PatKind::Lit { value } => {
                let c = self.pat_const(*value, pt.ty);
                self.test_cmp(BinOp::Eq, Operand::Copy(place), c, fail);
            }
            PatKind::Range { lo, hi, inclusive } => {
                let lo = self.pat_const(*lo, pt.ty);
                let hi = self.pat_const(*hi, pt.ty);
                self.test_cmp(BinOp::Ge, Operand::Copy(place.clone()), lo, fail);
                self.test_cmp(if *inclusive { BinOp::Le } else { BinOp::Lt }, Operand::Copy(place), hi, fail);
            }
            PatKind::Bool(b) => self.branch_on(Operand::Copy(place), !*b, fail),
            PatKind::None | PatKind::Some(_) => {
                let is_some = self.is_some(&place);
                self.branch_on(is_some, matches!(pt.kind, PatKind::None), fail);
                if let PatKind::Some(sub) = &pt.kind {
                    binds = self.test_pat(*sub, place.project(Projection::Payload), fail);
                }
            }
            // a variant matching a value of an enum set type: its variant id (D228)
            PatKind::Const(def) if matches!(self.kind(pt.ty), TyKind::EnumSet(_)) => {
                self.test_cmp(BinOp::Eq, Operand::Copy(place), Const::VariantId(*def), fail)
            }
            PatKind::Const(def) => match self.variant_info(*def) {
                Some((_, _, disc, repr)) => self.test_discriminant(place, disc, repr, fail),
                None => self.test_cmp(BinOp::Eq, Operand::Copy(place), Const::Def(*def), fail),
            },
            PatKind::Variant { def, fields } => {
                if let Some((_, vi, disc, repr)) = self.variant_info(*def) {
                    self.test_discriminant(place.clone(), disc, repr, fail);
                    for (i, f) in fields.iter().enumerate() {
                        let fp = place.project(Projection::Downcast(vi)).project(Projection::Field(i as u32));
                        binds.extend(self.test_pat(*f, fp, fail));
                    }
                }
            }
            // a tuple (the struct of its type, D153) has one shape: only its elements are tested
            PatKind::Tuple(elems) => {
                for (i, e) in elems.iter().enumerate() {
                    binds.extend(self.test_pat(*e, place.project(Projection::Field(i as u32)), fail));
                }
            }
            PatKind::Or(alts) => {
                let ok = self.new_block();
                for (k, alt) in alts.iter().enumerate() {
                    let last = k + 1 == alts.len();
                    let alt_fail = if last { fail } else { self.new_block() };
                    let b = self.test_pat(*alt, place.clone(), alt_fail);
                    if k == 0 {
                        binds = b;
                    }
                    self.goto(ok);
                    if !last {
                        self.cur = alt_fail;
                    }
                }
                self.cur = ok;
            }
        }
        self.origin = saved;
        binds
    }

    /// Declares and initializes the variables bound by a matched pattern.
    ///
    /// Moving a payload field out of an enum place consumes the whole enum (book: `expr/match.md`, "Bindings"):
    /// the enum is moved into a temporary first (so that drop elaboration sees the place moved out), the bindings
    /// take their fields from there, and the fields that no binding moves out are destroyed right away. The enums
    /// of `unpacked` are consumed in the same way although no binding moves out of them (see
    /// [`Self::unpacked_variants`]).
    /// `matched`: the matched expression (the scrutinee), where the views of in-place bindings are explained.
    pub(super) fn bind(&mut self, mut binds: Vec<Bind>, matched: ExprId, unpacked: Vec<(Place, u32)>) {
        let consumed = self.consume_enums(&mut binds, unpacked);
        // payload fields moved into bindings (copied fields stay in the enum and are destroyed with the rest)
        let taken: Vec<Place> = binds
            .iter()
            .filter(|b| b.mode == BindingMode::Value && !self.tcx.is_copy(self.place_ty_id(&b.place)))
            .map(|b| b.place.clone())
            .collect();
        // parts bound by value are copied or moved before the arm's views are held: the copies read the matched
        // value, which an exclusive view of the arm would forbid
        let (values, mut links): (Vec<Bind>, Vec<Bind>) = binds.into_iter().partition(|b| b.mode == BindingMode::Value);
        for b in values {
            let l = self.declare(b.local);
            let ty = self.body.locals[l.0 as usize].ty;
            let op = self.move_or_copy(b.place, ty);
            self.assign(Place::local(l), Rvalue::Use(op));
        }
        let registrations = self.hold_in_place_views(&mut links, matched);
        for b in links {
            let BindingMode::Link { mutable, in_place } = b.mode else { continue };
            let l = self.declare(b.local);
            let mut p = b.place;
            if in_place {
                // accesses through the binding are made through the arm's view
                self.lock_bindings.insert(l);
                self.body.in_place.insert(l);
                if let Some((_, id)) = registrations.iter().find(|(local, _)| *local == b.local) {
                    self.body.lenders.insert(l, *id);
                }
            } else if matches!(self.place_kind(&p), Some(TyKind::Owner { .. })) {
                p = p.project(Projection::Deref);
            }
            self.assign(Place::local(l), Rvalue::Link { mutable, place: p });
        }
        for (variant, t) in consumed {
            self.destroy_rest(&variant, &taken);
            self.push(StatementKind::StorageDead(t));
        }
    }

    /// The held views of the arm whose bindings are `binds` (D121): one per storage root of its in-place bindings,
    /// shared or (if one of them is mutable) exclusive, released when the arm's scope ends. While the arm runs, the
    /// matched value keeps its variant. Each registration relates the matched expression `matched` and its bindings,
    /// which the report labels at the accesses that conflict with the view. Returns the registration of the view of
    /// every in-place binding.
    ///
    /// The view is released on the storage it was registered on, also if the arm changes a link or an owner on the
    /// way to it: a root that may be other storage when it is evaluated again is reached through a link of the arm
    /// from here on, by the view and by the bindings (whose places are changed accordingly).
    fn hold_in_place_views(&mut self, binds: &mut [Bind], matched: ExprId) -> Vec<(LocalId, InstrId)> {
        let mut roots: Vec<(Place, bool, Vec<LocalId>)> = Vec::new();
        for b in binds.iter() {
            let BindingMode::Link { mutable, in_place: true } = b.mode else { continue };
            // the storage root lies behind the last link the place crosses, also if it is crossed implicitly (the
            // type checker reaches an element of an array through a link to it, so a root has a type of its own)
            let explicit = self.tcx.explicit_derefs(&self.body.locals, &b.place);
            let last_deref = explicit.projection.iter().rposition(|p| matches!(p, Projection::Deref)).map_or(0, |i| i + 1);
            let root = Place { projection: explicit.projection[..last_deref].to_vec(), ..explicit };
            debug_assert!(matches!(self.place_ty(&root), PTy::Ty(_)), "a view on elements of an array");
            match roots.iter_mut().find(|(r, _, _)| *r == root) {
                Some((_, m, locals)) => {
                    *m |= mutable;
                    locals.push(b.local);
                }
                None => roots.push((root, mutable, vec![b.local])),
            }
        }
        let depth = self.scopes.len() - 1;
        let mut registrations = Vec::new();
        for (evaluated, mutable, locals) in roots {
            let root = self.matched_desc(&evaluated, matched);
            let place = self.saved_root(&evaluated, mutable);
            if place != evaluated {
                for b in binds.iter_mut().filter(|b| locals.contains(&b.local)) {
                    let bound = self.tcx.explicit_derefs(&self.body.locals, &b.place);
                    b.place = place.project_all(&bound.projection[evaluated.projection.len()..]);
                }
            }
            let span = self.hir.local(locals[0]).span;
            let desc = format!("held view: register the view of a match arm on `{root}`");
            let enter = RtOpKind::EnterView { place: place.clone(), mutable, holder: ViewHolder::Arm };
            let id = self.explicit_rt(RtKind::ViewRegistration, enter, desc, span);
            let held = format!("matched in place: the arm holds a view of `{root}` until it ends");
            self.sites.add_related(id, self.hir.expr(matched).span, held);
            for l in locals {
                let decl = self.hir.local(l);
                let points = format!("`{}` points into `{root}` while the arm runs", decl.name);
                self.sites.add_related(id, decl.span, points);
                self.sites.add_subject(id, decl.name.clone());
                registrations.push((l, id));
            }
            self.scopes[depth].views.push(HeldView { place, written: evaluated, of: root, mutable, span, arm: true });
        }
        registrations
    }

    /// The storage root `root` as a place that stays the same storage until the end of the innermost scope: `root`, or
    /// the target of a new link to it.
    pub(super) fn saved_root(&mut self, root: &Place, mutable: bool) -> Place {
        if !self.may_be_relinked(root) {
            return root.clone();
        }
        let target = self.place_ty_id(root);
        let link = self.tcx.typed.types.find(&TyKind::Link { mutable, target });
        let link = self.temp(link.expect("the link type of a root that a block keeps (`view_links`)"));
        self.assign(Place::local(link), Rvalue::Link { mutable, place: root.clone() });
        Place::local(link).project(Projection::Deref)
    }

    /// The matched value at `root`, a part of the scrutinee `matched`: the place, or for the target of the
    /// temporary link a scrutinee `&x` evaluates to, `x` by its source text.
    fn matched_desc(&self, root: &Place, matched: ExprId) -> String {
        let whole_target = root.projection == [Projection::Deref] && self.in_temporary(&Place::local(root.local));
        let text = self.source_text(matched);
        match text.strip_prefix("&mut ").or_else(|| text.strip_prefix('&')) {
            Some(target) if whole_target => target.trim().to_string(),
            _ => self.desc(root),
        }
    }

    /// The enums that the pattern `pat` of an arm of a by-value `match` on `scrutinee` unpacks although no binding
    /// moves a payload field out of them, with the matched variant (D117, D111): an enum matched by a variant
    /// without payload (`None =>`), and a linear enum matched by a variant with payload (`A(id, _) =>`, whatever the
    /// types of its fields). Both are consumed on that path like an enum a binding moves out of; the payload fields
    /// no binding moves are destroyed. An affine enum whose payload is only copied stays unchanged (it is destroyed
    /// later, which is not observable), and so does an enum reached through a link. Elements of a matched tuple are
    /// visited too.
    pub(super) fn unpacked_variants(&self, pat: PatId, scrutinee: &Place) -> Vec<(Place, u32)> {
        let mut found = Vec::new();
        self.collect_unpacked_variants(pat, scrutinee.clone(), &mut found);
        found
    }

    fn collect_unpacked_variants(&self, pat: PatId, place: Place, found: &mut Vec<(Place, u32)>) {
        let pt = self.hir.pat(pat);
        let place = self.adjust(place, pt.ty);
        match &pt.kind {
            PatKind::Const(def) | PatKind::Variant { def, .. } => {
                let Some((_, vi, _, _)) = self.variant_info(*def) else { return };
                let payload = matches!(pt.kind, PatKind::Variant { .. });
                if self.unpackable_without_moves(&place, payload) {
                    found.push((place, vi));
                }
            }
            PatKind::Tuple(elems) => {
                for (i, e) in elems.iter().enumerate() {
                    self.collect_unpacked_variants(*e, place.project(Projection::Field(i as u32)), found);
                }
            }
            _ => {}
        }
    }

    /// Whether matching a variant of the enum at `e` (one with payload if `payload`) unpacks it although nothing
    /// is moved out: only an enum whose destructor the compiler provides is unpacked, since unpacking skips it (not
    /// observable for an empty payload, whose destructor does nothing; the payload fields of a linear enum are
    /// destroyed one by one instead), and an enum without destructor that may hold a linear value (a result whose
    /// error is linear: an arm that only copies the value must still consume it). Like binding a payload, this skips a private destructor, so a linear enum is
    /// unpacked only in the module that declares it (elsewhere its values are consumed by its functions). The enum
    /// must be stored where drop elaboration tracks its state.
    fn unpackable_without_moves(&self, e: &Place, payload: bool) -> bool {
        let Some(TyKind::Enum { def, .. }) = self.place_kind(e) else { return false };
        if self.tcx.is_copy(self.place_ty_id(e)) {
            return false;
        }
        let here = self.tcx.def_module(*def) == self.tcx.def_module(self.owner);
        let unpackable = match self.tcx.typed.destructor(*def) {
            // an enum without destructor that holds a linear value in another variant (`Result[u32, Conn]`, D228)
            // is consumed by every arm: the arm's variant holds nothing linear, its fields are destroyed one by one
            None => !payload || self.tcx.may_hold_linear(self.place_ty_id(e)),
            Some(d) if d.implicit => d.provided && !payload,
            // linear
            Some(d) => d.provided && here,
        };
        unpackable
            && e.global.is_none()
            && self.tcx.tracked_prefix_len(&self.body.locals, e) == e.projection.len()
    }

    /// Moves every enum that a binding moves a payload field out of, and every enum of `unpacked` (see
    /// [`Self::unpacked_variants`]), into a temporary of its own and redirects the bindings of its payload there.
    /// Returns the variant place in each temporary and the temporary.
    fn consume_enums(&mut self, binds: &mut [Bind], unpacked: Vec<(Place, u32)>) -> Vec<(Place, Local)> {
        let mut consumed: Vec<(Place, u32, Local)> = Vec::new();
        for b in binds.iter() {
            if let Some((e, vi)) = self.moved_payload(b)
                && !consumed.iter().any(|(c, _, _)| *c == e)
                && let Some(whole) = self.consumable_enum(&e)
            {
                self.check_unpackable_here(&whole, b.local);
                let t = self.unpacked_temp(whole.clone(), self.place_ty_id(&whole));
                consumed.push((e, vi, t));
            }
        }
        for (e, vi) in unpacked {
            // a link bound into the payload must keep pointing into the enum
            let linked = binds.iter().any(|b| b.mode != BindingMode::Value && b.place.starts_with(&e));
            if !linked && !consumed.iter().any(|(c, _, _)| *c == e) {
                let t = self.unpacked_temp(e.clone(), self.place_ty_id(&e));
                consumed.push((e, vi, t));
            }
        }
        for b in binds.iter_mut() {
            if let Some((e, _, t)) = consumed.iter().find(|(e, _, _)| b.place.starts_with(e)) {
                b.place = Place::local(*t).project_all(&b.place.projection[e.projection.len()..]);
            }
        }
        consumed.into_iter().map(|(_, vi, t)| (Place::local(t).project(Projection::Downcast(vi)), t)).collect()
    }

    /// Reports the by-value binding `binding` of a payload field of the enum at `e` if the enum is declared in another
    /// module and has a destructor of its own (written, or the private one of a linear type): binding its payload by
    /// value unpacks the enum and skips the destructor, which only the declaring module may do (an `ext` of the
    /// type elsewhere does not count).
    fn check_unpackable_here(&mut self, e: &Place, binding: LocalId) {
        let Some(TyKind::Enum { def, .. }) = self.place_kind(e) else { return };
        let def = *def;
        let Some(dtor) = self.tcx.typed.destructor(def).filter(|d| !(d.provided && d.implicit)) else { return };
        let decl = self.tcx.program.def(def);
        if decl.module == self.tcx.def_module(self.owner) {
            return;
        }
        let dtor_decl = self.tcx.program.def(dtor.def);
        let span = self.hir.local(binding).span;
        let d = Diag::error(
            self.tcx.def_module(self.owner),
            span,
            format!("the payload of a `{}` cannot be bound by value here: it is declared in another module", decl.name),
        )
        .label(decl.module, decl.span, format!("`{}` is declared here", decl.name))
        .label(dtor_decl.module, dtor_decl.span, format!("the destructor of `{}` is declared here", decl.name))
        .note(format!(
            "binding a payload by value unpacks the enum and skips its destructor, which only the module declaring \
             `{}` may do",
            decl.name
        ))
        .hint(format!("match a link to the value (`match &e {{ .. }}`), or use the functions of `{}`", decl.name));
        self.emit(d);
    }

    /// Destroys the payload fields of `variant` (a consumed enum viewed as its variant) that are not `taken`.
    fn destroy_rest(&mut self, variant: &Place, taken: &[Place]) {
        let PTy::Variant { def, vi } = self.place_ty(variant) else { return };
        let n = self.tcx.typed.enums.get(&def).map_or(0, |e| e.variants[vi as usize].fields.len());
        for j in 0..n {
            let field = variant.project(Projection::Field(j as u32));
            if !taken.contains(&field) && self.tcx.needs_destroy(self.place_ty_id(&field)) {
                self.push(StatementKind::Drop(field));
            }
        }
    }

    /// Whether `payload` (a place ending in `Payload`) is the payload of an optional (not the value of a result).
    fn in_optional(&self, payload: &Place) -> bool {
        let n = payload.projection.len();
        let optional = Place { projection: payload.projection[..n - 1].to_vec(), ..payload.clone() };
        matches!(self.place_kind(&optional), Some(TyKind::Optional(_)))
    }

    /// The enum place and variant whose payload field the binding moves out of: a move-type field bound by value
    /// (optional fields are taken instead, leaving `none` in the enum); see [`Self::consumable_enum`].
    fn moved_payload(&self, b: &Bind) -> Option<(Place, u32)> {
        let n = b.place.projection.len();
        if b.mode != BindingMode::Value || n < 2 || b.place.global.is_some() {
            return None;
        }
        let [Projection::Downcast(vi), Projection::Field(_)] = &b.place.projection[n - 2..] else { return None };
        let ty = self.place_ty_id(&b.place);
        if self.tcx.is_copy(ty) || matches!(self.kind(ty), TyKind::Optional(_)) {
            return None;
        }
        let e = Place { local: b.place.local, projection: b.place.projection[..n - 2].to_vec(), global: None };
        Some((e, *vi))
    }

    /// The place of the enum at `e` that a binding consumes: `e` itself if drop elaboration tracks it, otherwise the
    /// same enum after the optionals it lies in are taken (`some(W(x)) = o` for `?W o` or `?*W o` leaves `o` as
    /// `none`, see `moves::take_optional`). `None` if neither works: moving out of the enum is then reported by
    /// `move_or_copy`.
    fn consumable_enum(&mut self, e: &Place) -> Option<Place> {
        let mut e = e.clone();
        while self.tcx.tracked_prefix_len(&self.body.locals, &e) != e.projection.len() {
            e = match self.take_optional(&e) {
                Some(rebased) => rebased,
                // the enum is the payload itself (`some(W(x)) = o` for `?W o`): it is taken as a whole
                None if e.projection.last() == Some(&Projection::Payload) && self.in_optional(&e) => {
                    let ty = self.place_ty_id(&e);
                    match self.move_or_copy(e.clone(), ty) {
                        // (a move that is refused leaves the place as it is: the error is reported)
                        Operand::Move(taken) if taken != e => taken,
                        Operand::Move(_) | Operand::Copy(_) | Operand::Const(_) => return None,
                    }
                }
                None => return None,
            };
        }
        Some(e)
    }
}
