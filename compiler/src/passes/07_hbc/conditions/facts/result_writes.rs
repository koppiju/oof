//! What the write of a call's result to its destination may change in the facts of the postcondition
//! ([`Facts::about_result`]).
//!
//! In a postcondition, the destination stands for the result, also as an argument of a `@pure` call: after `o = made()`,
//! `value(&o) > 0` speaks of the new `o`. Such a fact held when the call returned, and writing the result changes it only
//! if evaluating it reads the destination again: through a link, slice or raw pointer in the result that leads back to
//! the destination, on the way to a value the fact names or inside an argument of the call. No link can lead to a private
//! destination ([`Facts::private`]). The memory the result owns contains no local, but it may contain a destination that
//! is itself reached through a pointer. (Results are written to fresh temporaries at present, which are private.)

use super::{Fact, Facts, Val, without};
use crate::datastructures::ir::mir::{Place, Projection};
use crate::datastructures::types::ty::TyKind;

/// Whether the type is a pointer to memory that its values do not own (or that cannot be told to be owned).
pub(super) fn is_foreign_pointer(k: &TyKind) -> bool {
    matches!(
        k,
        TyKind::Link { .. }
            | TyKind::Slice { .. }
            | TyKind::Raw { .. }
            | TyKind::Fn(_)
            | TyKind::Sync { .. }
            | TyKind::Future(_)
            | TyKind::Param { .. }
    )
}

/// Whether the type is a pointer to memory that its values own.
pub(super) fn is_owning_pointer(k: &TyKind) -> bool {
    matches!(k, TyKind::Owner { .. } | TyKind::Buffer(_))
}

impl Facts<'_> {
    /// The facts `postcondition` that held when a call returned, about its result and other values, without those that
    /// the write of the result to the (normalized) place `target` may change. In them, `target` stands for the result.
    /// (In the facts of [`Facts::about_new_value`], a `@pure` call on `target` reads the old value.)
    pub fn about_result(&self, target: &Place, postcondition: Vec<Fact>) -> Vec<Fact> {
        let changed = self.changed_by_write(target);
        without(postcondition, &|v| self.result_changed(v, target, &changed))
    }

    /// Whether writing the result of a call to `target` may change the value `v` of a fact about it; `changed`: what
    /// the write may change of the values that are not in the result.
    fn result_changed(&self, v: &Val, target: &Place, changed: &dyn Fn(&Val) -> bool) -> bool {
        match v {
            Val::At(p) | Val::Len(p) if p.starts_with(target) => self.path_reaches(p, target),
            Val::Call(g, args) => args.iter().any(|a| match a {
                Val::Ref(p) | Val::At(p) if p.starts_with(target) => {
                    self.path_reaches(p, target) || self.value_reaches(p, target)
                }
                Val::Call(..) | Val::Len(_) => self.result_changed(a, target, changed),
                a => changed(&Val::Call(*g, vec![a.clone()])),
            }),
            v => changed(v),
        }
    }

    /// Whether the way from `target` to `p`, a place in the result written to it, may lead back to `target`: over a
    /// pointer for which [`Facts::leads_to`] holds.
    fn path_reaches(&self, p: &Place, target: &Place) -> bool {
        (target.projection.len()..p.projection.len()).any(|k| {
            let follows = matches!(p.projection[k], Projection::Deref | Projection::Index(_) | Projection::ConstIndex(_));
            let holder = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
            follows && self.leads_to(&holder, target, false)
        })
    }

    /// Whether what a function reads through the value at `p`, a part of the result written to `target`, may be in
    /// `target`.
    fn value_reaches(&self, p: &Place, target: &Place) -> bool {
        self.leads_to(p, target, true)
    }

    /// Whether the value at `p` is (or with `inside` contains, also in the memory it owns) a pointer that may lead to
    /// `target`: one to memory it does not own, or an owner or growable array if `target` may lie in owned memory.
    fn leads_to(&self, p: &Place, target: &Place, inside: bool) -> bool {
        if self.private(target) {
            return false;
        }
        let in_local = target.global.is_none() && !self.lengths.through_pointer(target) && !self.sync(target);
        let leads = |k: &TyKind| is_foreign_pointer(k) || !in_local && is_owning_pointer(k);
        self.rel.place_ty(&self.body.locals, p).is_none_or(|t| match inside {
            true => self.rel.tcx.reaches(t, true, &leads),
            false => leads(self.rel.kind(t)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::mir::Local;
    use crate::datastructures::types::def::DefId;
    use crate::passes::hbc::tests::build_mir;
    use crate::passes::hbc::types::TypeRel;
    use crate::passes::mir_build::TyCx;

    /// `k` of `f`, to which `p` links, holds an integer (field 0), a link (1) and an owner (2).
    const LINKED: &str = "struct K(usize n, &usize q, *usize o)\n@pure usize val(&usize v) { *v }\n\
        u0 f() { x := 1 as usize\n k := K(1, &x, new 2)\n p := &k\n discard p.n }\nu8 main() { f()\n 0 }";

    /// A fact about the result ends if a link in the result leads to the value it names, since that value may be in
    /// the destination. Results are written to fresh temporaries, so no program shows it: the filter is asked directly.
    #[test]
    fn facts_behind_a_link_in_the_result_end() {
        let (program, typed, mir) = build_mir(LINKED, true);
        let tcx = TyCx::new(&program, &typed);
        let rel = TypeRel::new(&tcx);
        let def = |name: &str| {
            let named = |d: &&DefId| program.def(**d).name == name;
            *mir.bodies.keys().find(named).expect("a function")
        };
        let (body, val) = (&mir.bodies[&def("f")], def("val"));
        let local = |name: &str| {
            let named = body.locals.iter().position(|d| d.name.as_deref() == Some(name));
            Place::local(Local(named.expect("a local") as u32))
        };
        let cx = Facts::new(&rel, body);
        let (k, x, p) = (local("k"), local("x"), local("p"));
        let field = |i: u32| k.project(Projection::Field(i));
        let stays = |target: &Place, v: Val| {
            let fact = Fact::Le { a: Val::Int(1), b: v, k: 0, strict: false };
            !cx.about_result(target, vec![fact]).is_empty()
        };
        let call = |p: Place| Val::Call(val, vec![Val::Ref(p)]);
        assert!(!cx.private(&k) && cx.private(&p));
        let (behind_link, behind_owner) = (field(1).project(Projection::Deref), field(2).project(Projection::Deref));
        assert!(stays(&k, Val::At(field(0))) && stays(&k, call(field(0))));
        assert!(!stays(&k, Val::At(behind_link.clone())) && !stays(&k, call(behind_link)));
        // the memory the result owns does not contain the variable `k`
        assert!(stays(&k, Val::At(behind_owner.clone())) && stays(&k, call(behind_owner.clone())));
        // but it may contain a destination that a link leads to
        let through_link = p.project(Projection::Deref);
        let owned = through_link.project(Projection::Field(2)).project(Projection::Deref);
        assert!(!stays(&through_link, Val::At(owned.clone())) && !stays(&through_link, call(owned)));
        // a function that is passed the whole result may follow the link in it
        assert!(!stays(&k, call(k.clone())));
        // other values
        assert!(stays(&k, call(x)));
        // no link leads to `p`
        assert!(stays(&p, call(through_link)));
    }
}
