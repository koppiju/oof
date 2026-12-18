//! Descent glue: the ownership checks (`O`) that are lowered as a descent of the moved value (book:
//! `hbc/ownership-forest.md`, "Representations"; the decision and its soundness: `passes::hbc::ownership::descent`).
//!
//! A descent visits the heap roots the moved value owns, transitively, and fails if the address of the destination
//! lies inside one of them. It reads no metadata. The per-type traversal is generated here, once per type and
//! [`DescentScope`] (the scope prunes the traversal by type):
//!
//! - `void oof_within_S_N(T *p, uintptr_t dest, const oofrt_site *site)` visits everything the value `*p` owns;
//! - `bool oof_within_bounded_S_N(void *value, oofrt_descent *walk)` does the same with a budget of visits and
//!   returns `true` if the budget ran out before the descent was complete. The interleaved lowering
//!   ([`OwnershipRepr::Interleaved`]) runs it in turn with the walk up the ownership parents
//!   (`oofrt_check_interleaved`).
//!
//! Shared-mutable storage is never entered: a check whose descent would have to read it is not planned as a
//! descent. The descent glue of recursive types defers the nested values to the runtime work list, so that a descent
//! takes stack space independent of the depth of the value (`work_list.rs`).
//!
//! [`OwnershipRepr::Interleaved`]: crate::datastructures::instrumentation::OwnershipRepr::Interleaved

use std::collections::HashSet;
use std::fmt::Write as _;

use super::Cx;
use super::work_list::StepOf;
use crate::datastructures::layout::DescentScope;
use crate::datastructures::types::ty::{TyId, TyKind};

/// Whether a descent runs to the end or stops when its budget of visits is used up.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Budget {
    /// the descent visits everything (the descent lowering)
    Unlimited,
    /// the descent stops after the number of visits its `oofrt_descent` allows (the interleaved lowering)
    Bounded,
}

/// A descent glue function: the scope (an index into `Cx::descent_scopes`), the budget and the type of the value.
pub(crate) type DescentGlue = (usize, Budget, TyId);

/// The C expressions a descent passes down: the destination address and the site of an unlimited descent, the
/// `oofrt_descent` of a bounded one.
enum Args<'s> {
    Unlimited { dest: &'s str, site: &'s str },
    Bounded { walk: &'s str },
}

impl Args<'_> {
    /// The arguments inside a glue function, which names its parameters like this.
    fn of_glue(budget: Budget) -> Args<'static> {
        match budget {
            Budget::Unlimited => Args::Unlimited { dest: "dest", site: "site" },
            Budget::Bounded => Args::Bounded { walk: "walk" },
        }
    }

    fn budget(&self) -> Budget {
        match self {
            Args::Unlimited { .. } => Budget::Unlimited,
            Args::Bounded { .. } => Budget::Bounded,
        }
    }

    /// C statement visiting the root with the storage `storage` of `size` bytes (0: the destination cannot lie in
    /// a root of this type, the root is only entered).
    fn visit(&self, storage: &str, size: &str) -> String {
        match self {
            Args::Unlimited { dest, site } => format!("oofrt_check_outside({storage}, {size}, {dest}, {site});"),
            Args::Bounded { walk } => format!("if (oofrt_descent_visit({walk}, {storage}, {size})) return true;"),
        }
    }

    /// C statement calling the descent glue `glue` on the value `ptr` points to.
    fn call(&self, glue: &str, ptr: &str) -> String {
        match self {
            Args::Unlimited { dest, site } => format!("{glue}({ptr}, {dest}, {site});"),
            Args::Bounded { walk } => format!("if ({glue}({ptr}, {walk})) return true;"),
        }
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
        self.descend(scope, ty, ptr, &Args::Unlimited { dest, site })
    }

    /// C statement of the same check for the single owner `*ptr` of type `ty` (`*T` or `?*T`) as an interleaved
    /// walk: up the ownership parents from the root `dest_root` (a header expression) and down from the owned
    /// object. `None` if the lowering does not apply: the value is not a single owner, the descent would not
    /// visit its object, or the object's header has no ownership parent (then no ownership operation concerns it).
    pub(crate) fn interleaved_check(
        &mut self,
        scope: &DescentScope,
        ty: TyId,
        ptr: &str,
        (dest_root, dest): (&str, &str),
        site: &str,
    ) -> Option<String> {
        let target = self.owner_target(ty).filter(|t| scope.visits(*t) && !self.is_zst(*t))?;
        let header = self.object_parent_header(target, "o")?;
        let tcty = self.cty(target);
        let size = if scope.compares(target) { "sizeof(*o)" } else { "0" };
        let scope = self.descent_scope(scope);
        let below = self.descent_glue((scope, Budget::Bounded, target)).unwrap_or_else(|| "NULL".to_string());
        Some(format!(
            "{{ {tcty} *o = *({ptr}); if (o) oofrt_check_interleaved({header}, o, {size}, {below}, {dest_root}, \
             {dest}, {site}); }}"
        ))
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
            return match self.descent_glue((scope, args.budget(), ty)) {
                Some(glue) => self.descent_call(scope, ty, &glue, ptr, args),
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
        let below = match self.descent_glue((scope, args.budget(), target)) {
            Some(glue) => format!(" {}", self.descent_call(scope, target, &glue, "o", args)),
            None => String::new(),
        };
        format!("{{ {tcty} *o = *({ptr}); if (o) {{ {visit}{below} }} }}")
    }

    /// C statement calling the descent glue `glue` of `ty` on the value `ptr` points to, or, inside the step of a
    /// recursive descent glue, pushing the call of its step onto the work list (`work_list.rs`).
    fn descent_call(&mut self, scope: usize, ty: TyId, glue: &str, ptr: &str, args: &Args) -> String {
        if !self.defers(StepOf::Descent(scope, args.budget()), ty) {
            return args.call(glue, ptr);
        }
        if self.chain_step == Some(ty) {
            return format!("oof_next = {ptr};");
        }
        let step = format!("{glue}_step");
        match args {
            Args::Unlimited { dest, site } => {
                let cty = self.cty_ref(ty);
                let item = self.work_trampoline(&step, &format!("{step}(({cty} *)p, aux, site);"));
                Self::push_work(&item, ptr, dest, site)
            }
            Args::Bounded { walk } => {
                let call = format!(
                    "oofrt_descent *walk = (oofrt_descent *)aux; if (!walk->exhausted && {step}(p, walk)) \
                     walk->exhausted = true;"
                );
                let item = self.work_trampoline(&step, &call);
                Self::push_work(&item, ptr, walk, "NULL")
            }
        }
    }

    /// Whether the descent of a value of type `ty` in the scope visits anything: the value stores, inline and
    /// outside of shared-mutable storage, an owner of a root the scope visits or a growable array it visits.
    fn descends(&self, scope: &DescentScope, ty: TyId, seen: &mut HashSet<TyId>) -> bool {
        if self.is_zst(ty) || !seen.insert(ty) {
            return false;
        }
        match self.kind(ty) {
            TyKind::Owner { target, .. } => scope.visits(*target) && !self.is_zst(*target),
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
        let (scope, budget, ty) = glue;
        if !self.descends(&self.descent_scopes[scope], ty, &mut HashSet::new()) {
            return None;
        }
        let name = match budget {
            Budget::Unlimited => format!("oof_within_{scope}_{}", ty.0),
            Budget::Bounded => format!("oof_within_bounded_{scope}_{}", ty.0),
        };
        let proto = self.descent_prototype(&name, budget, ty);
        let _ = writeln!(self.glue_protos, "{proto};");
        if self.is_recursive(ty) {
            let step = self.descent_prototype(&format!("{name}_step"), budget, ty);
            let _ = writeln!(self.glue_protos, "{step};");
        }
        self.descent_names.insert(glue, name.clone());
        self.descent_queue.push(glue);
        Some(name)
    }

    /// The C prototype (without `;`) of the descent glue `name` for values of type `ty`.
    fn descent_prototype(&mut self, name: &str, budget: Budget, ty: TyId) -> String {
        match budget {
            Budget::Unlimited => {
                let cty = self.cty_ref(ty);
                format!("static void {name}({cty} *p, uintptr_t dest, const oofrt_site *site)")
            }
            Budget::Bounded => format!("static bool {name}(void *value, oofrt_descent *walk)"),
        }
    }

    /// Emits the descent glue `glue`; for a recursive type, an entry and a step that defers the descent of nested
    /// recursive values to the work list (`work_list.rs`): a descent only checks, in any order, and a bounded one
    /// that runs out of budget marks its `oofrt_descent` exhausted, which stops the deferred parts.
    pub(crate) fn gen_descent_glue(&mut self, glue: DescentGlue) {
        let (scope, budget, ty) = glue;
        let name = self.descent_names[&glue].clone();
        let chain = budget == Budget::Unlimited && self.is_recursive(ty) && self.chain_link(ty).is_some();
        let body = match self.is_recursive(ty) {
            true => self.generating_step(StepOf::Descent(scope, budget), |cx| {
                cx.chain_step = chain.then_some(ty);
                let body = cx.descent_body(glue);
                cx.chain_step = None;
                body
            }),
            false => self.descent_body(glue),
        };
        let body = if chain { Self::chain_loop(&self.cty(ty), &body) } else { body };
        if !self.is_recursive(ty) {
            let proto = self.descent_prototype(&name, budget, ty);
            let _ = writeln!(self.glue_bodies, "{proto} {{\n{body}}}\n");
            return;
        }
        let step = format!("{name}_step");
        match budget {
            Budget::Unlimited => {
                let cty = self.cty(ty);
                let params = format!("{cty} *p, uintptr_t dest, const oofrt_site *site");
                self.emit_split_glue(&name, &step, &params, "p, dest, site", &body);
            }
            Budget::Bounded => {
                let proto = self.descent_prototype(&name, budget, ty);
                let _ = writeln!(
                    self.glue_bodies,
                    "{proto} {{\n    size_t oof_mark = oofrt_work_mark();\n    \
                     if ({step}(value, walk)) walk->exhausted = true;\n    oofrt_work_drain(oof_mark);\n    \
                     return walk->exhausted;\n}}\n"
                );
                let proto = self.descent_prototype(&step, budget, ty);
                let _ = writeln!(self.glue_bodies, "{proto} {{\n{body}}}\n");
            }
        }
    }

    /// The body of the descent step of a chain type (`work_list.rs`, [`Self::chain_link`]) with the statements
    /// `body`, which store the next object of the chain in `oof_next` instead of deferring its descent: the step
    /// follows the chain in a loop, in constant stack space and without a round trip through the work list per
    /// object (a descent only checks, so the order of the visits does not matter).
    fn chain_loop(cty: &str, body: &str) -> String {
        let body: String = body.lines().map(|l| format!("    {l}\n")).collect();
        format!(
            "    for (;;) {{\n        {cty} *oof_next = NULL;\n{body}        if (!oof_next) return;\n        \
             p = oof_next;\n    }}\n"
        )
    }

    /// The statements of the descent glue `glue`.
    fn descent_body(&mut self, glue: DescentGlue) -> String {
        let (scope, budget, ty) = glue;
        let args = Args::of_glue(budget);
        let mut b = String::new();
        if budget == Budget::Bounded {
            let cty = self.cty(ty);
            let _ = writeln!(b, "    {cty} *p = value;");
        }
        if let TyKind::Buffer(elem) = self.kind(ty).clone() {
            // the element storage is a root of its own; an empty array has none
            let ecty = self.cty(elem);
            let size = match self.descent_scopes[scope].compares(ty) {
                true => format!("p->cap * sizeof({ecty})"),
                false => "0".to_string(),
            };
            let empty = if budget == Budget::Bounded { "return false" } else { "return" };
            let _ = writeln!(b, "    if (!p->data) {empty};\n    {}", args.visit("p->data", &size));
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
        if budget == Budget::Bounded {
            b.push_str("    return false;\n");
        }
        b
    }
}
