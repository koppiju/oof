//! Descent glue: the ownership checks (`O`) that are lowered as a descent of the moved value (book:
//! `hbc/ownership-forest.md`, "Representations"; the decision and its soundness: `passes::hbc::ownership::descent`).
//!
//! A descent visits the heap roots the moved value owns, transitively, and fails if the address of the destination
//! lies inside one of them. It reads no metadata. The per-type traversal is generated here, once per type and
//! [`DescentScope`] (the scope prunes the traversal by type):
//! `void oof_within_S_N(T *p, uintptr_t dest, const oofrt_site *site)` visits everything the value `*p` owns.
//!
//! Shared-mutable storage is never entered: a check whose descent would have to read it is not planned as a
//! descent. The last owner visited in a root is the last statement of its glue, so that the C compiler turns the
//! descent of a list into a loop.

use std::collections::HashSet;
use std::fmt::Write as _;

use super::Cx;
use crate::datastructures::layout::DescentScope;
use crate::datastructures::types::ty::{TyId, TyKind};

/// A descent glue function: the scope (an index into `Cx::descent_scopes`) and the type of the value.
pub(crate) type DescentGlue = (usize, TyId);

/// The C expressions a descent passes down: the destination address and the site of the check.
struct Args<'s> {
    dest: &'s str,
    site: &'s str,
}

impl Args<'_> {
    /// The arguments inside a glue function, which names its parameters like this.
    const GLUE: Args<'static> = Args { dest: "dest", site: "site" };

    /// C statement visiting the root with the storage `storage` of `size` bytes (0: the destination cannot lie in
    /// a root of this type, the root is only entered).
    fn visit(&self, storage: &str, size: &str) -> String {
        format!("oofrt_check_outside({storage}, {size}, {}, {});", self.dest, self.site)
    }

    /// C statement calling the descent glue `glue` on the value `ptr` points to.
    fn call(&self, glue: &str, ptr: &str) -> String {
        format!("{glue}({ptr}, {}, {});", self.dest, self.site)
    }
}

impl<'a> Cx<'a> {
    /// C statement of the ownership check "the destination at the address `dest` does not lie in a root owned by
    /// the value `*ptr` of type `ty`", as a descent in `scope` (empty if the value owns no root the scope visits).
    pub(crate) fn descent_check(
        &mut self,
        scope: &DescentScope,
        ty: TyId,
        ptr: &str,
        dest: &str,
        site: &str,
    ) -> String {
        let scope = self.descent_scope(scope);
        self.descend(scope, ty, ptr, &Args { dest, site })
    }

    /// The index of `scope` among the scopes descent glue has been requested for.
    fn descent_scope(&mut self, scope: &DescentScope) -> usize {
        match self.descent_scopes.iter().position(|s| s == scope) {
            Some(i) => i,
            None => {
                self.descent_scopes.push(scope.clone());
                self.descent_scopes.len() - 1
            }
        }
    }

    /// C statement descending the value `*ptr` of type `ty`: an owner is followed inline, any other value goes
    /// through its glue. Empty if the value owns no root the scope visits.
    fn descend(&mut self, scope: usize, ty: TyId, ptr: &str, args: &Args) -> String {
        let Some(target) = self.owner_target(ty) else {
            return match self.descent_glue((scope, ty)) {
                Some(glue) => args.call(&glue, ptr),
                None => String::new(),
            };
        };
        let (visits, compares) = {
            let s = &self.descent_scopes[scope];
            (s.visits(target) && !self.is_zst(target), s.compares(target))
        };
        if !visits {
            return String::new();
        }
        let tcty = self.cty(target);
        let visit = args.visit("o", if compares { "sizeof(*o)" } else { "0" });
        let below = match self.descent_glue((scope, target)) {
            Some(glue) => format!(" {}", args.call(&glue, "o")),
            None => String::new(),
        };
        format!("{{ {tcty} *o = *({ptr}); if (o) {{ {visit}{below} }} }}")
    }

    /// Whether the descent of a value of type `ty` in the scope visits anything: the value stores, inline and
    /// outside of shared-mutable storage, an owner of a root the scope visits or a growable array it visits.
    fn descends(&self, scope: &DescentScope, ty: TyId, seen: &mut HashSet<TyId>) -> bool {
        if self.is_zst(ty) || !seen.insert(ty) {
            return false;
        }
        match self.kind(ty) {
            TyKind::Owner(target) => scope.visits(*target) && !self.is_zst(*target),
            TyKind::Buffer(elem) => scope.visits(ty) && !self.is_zst(*elem),
            TyKind::Optional(inner) => self.descends(scope, *inner, seen),
            TyKind::Array { elem, len } => *len > 0 && self.descends(scope, *elem, seen),
            TyKind::Struct { def, .. } => self.typed.structs.get(def).is_some_and(|sig| {
                let fields: Vec<TyId> = sig.fields.iter().map(|f| f.ty).collect();
                fields.into_iter().any(|f| self.descends(scope, f, seen))
            }),
            TyKind::Enum { def, .. } => self.typed.enums.get(def).is_some_and(|sig| {
                let fields: Vec<TyId> = sig.variants.iter().flat_map(|v| v.fields.iter().copied()).collect();
                fields.into_iter().any(|f| self.descends(scope, f, seen))
            }),
            // shared-mutable storage is never read by a descent
            _ => false,
        }
    }

    /// Name of the descent glue `glue`, or `None` if the descent of a value of its type visits nothing.
    fn descent_glue(&mut self, glue: DescentGlue) -> Option<String> {
        if let Some(name) = self.descent_names.get(&glue) {
            return Some(name.clone());
        }
        let (scope, ty) = glue;
        if !self.descends(&self.descent_scopes[scope], ty, &mut HashSet::new()) {
            return None;
        }
        let name = format!("oof_within_{scope}_{}", ty.0);
        let proto = self.descent_prototype(&name, ty);
        let _ = writeln!(self.glue_protos, "{proto};");
        self.descent_names.insert(glue, name.clone());
        self.descent_queue.push(glue);
        Some(name)
    }

    /// The C prototype (without `;`) of the descent glue `name` for values of type `ty`.
    fn descent_prototype(&mut self, name: &str, ty: TyId) -> String {
        let cty = self.cty_ref(ty);
        format!("static void {name}({cty} *p, uintptr_t dest, const oofrt_site *site)")
    }

    /// Emits the body of the descent glue `glue`.
    pub(crate) fn gen_descent_glue(&mut self, glue: DescentGlue) {
        let (scope, ty) = glue;
        let name = self.descent_names[&glue].clone();
        let args = Args::GLUE;
        let mut b = String::new();
        if let TyKind::Buffer(elem) = self.kind(ty).clone() {
            // the element storage is a root of its own; an empty array has none
            let ecty = self.cty(elem);
            let size = match self.descent_scopes[scope].compares(ty) {
                true => format!("p->cap * sizeof({ecty})"),
                false => "0".to_string(),
            };
            let _ = writeln!(b, "    if (!p->data) return;\n    {}", args.visit("p->data", &size));
        }
        if self.owner_target(ty).is_some() {
            let s = self.descend(scope, ty, "p", &args);
            let _ = writeln!(b, "    {s}");
        } else {
            self.visit_parts(ty, &mut b, &mut |cx, b, part| {
                let s = cx.descend(scope, part.ty, part.ptr, &args);
                if !s.is_empty() {
                    let _ = writeln!(b, "{}{s}", part.indent);
                }
            });
        }
        let proto = self.descent_prototype(&name, ty);
        let _ = writeln!(self.glue_bodies, "{proto} {{\n{b}}}\n");
    }
}
