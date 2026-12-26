//! Destruction in stack space independent of the depth of the destroyed structure (book: `hbc/destruction.md`,
//! "Stack usage").
//!
//! The phase glue of a *recursive* type, one that can contain a value of itself through owners and growable arrays,
//! would call itself once per node of a list or level of a tree. Its glue is therefore split in two:
//!
//! - the **entry** `oof_<phase>_N`, which all other code calls: it takes a mark of the runtime work list
//!   (`oofrt_work_*`), runs the step and drains the work list down to the mark;
//! - the **step** `oof_<phase>_N_step`, which handles the value itself and pushes what it reaches through owners and
//!   growable arrays as *work items* instead of calling their glue.
//!
//! Every cycle of the type graph passes through an owner or a growable array, so the calls a step nests are bounded
//! by the inline parts of one value, and a destruction takes stack space independent of the data.
//!
//! **Order.** The `hooks` phase runs the destructors in the specified order: each object before the objects it owns,
//! parts in declaration order, elements in index order. A step runs the destructor of its value, then pushes *all*
//! its parts in reverse order (an owner, its only part, is followed directly), so that each part, with everything it
//! owns, is done before the next one starts; the elements of a growable array are pushed one at a time (the item of
//! element `i` first pushes the one of element `i + 1`). Nothing is freed in this phase, so items may point into the
//! values. The other phases (`release`, `check`, `free`) have no observable order: their steps call the glue of inline
//! parts directly and defer only what lies behind an owner (the object, then its check or free) or in a growable
//! array (the elements, then the check or free of their storage). These items hold the address of the heap block
//! itself, so the value holding the owner may be freed before them.
//!
//! **Chains.** A type whose only recursive part is a single owner of its own type (a list node,
//! [`Cx::chain_link`]) would push exactly one item per object, which `oofrt_work_run` runs right after the one that
//! pushed it. The items of the `release`, `check` and `free` phases of such an owner, and the unlimited descent step
//! of such a type (`descent.rs`), follow the chain in a loop instead: same order, constant stack space, no work list
//! traffic per object. The `hooks` phase keeps the work list (parts declared after the owner must run after the rest
//! of the chain).
//!
//! The other glue that walks everything a value owns is split the same way ([`StepOf`]): the ownership walks
//! (`ownership.rs`), the isolation check (`concurrency.rs`) and the descents (`descent.rs`). These walks change no
//! ownership and free nothing, so their steps push the nested recursive values themselves; they only check or update
//! headers of distinct objects, so their order does not matter.

use std::collections::HashSet;
use std::fmt::Write as _;

use super::Cx;
use super::descent::Budget;
use super::destruction::Phase;
use super::ownership::OwnerWalk;
use super::units::INTERNAL;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The end of the C name of every work item: the stack bounds of the generated code take the functions with such
/// names as the targets of the calls through a pointer in `oofrt_work_run` (`stack_usage.rs`).
pub(crate) const WORK_ITEM_SUFFIX: &str = "_item";

/// Whether the C function `name` is a work item, one of the functions `oofrt_work_run` calls.
pub(crate) fn is_work_item(name: &str) -> bool {
    name.ends_with(WORK_ITEM_SUFFIX)
}

/// A family of glue functions besides the destruction phases whose members for recursive types are split into an
/// entry and a step like the phase glue (the walks are read-only or order-independent, so deferring is invisible).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StepOf {
    /// the ownership glue of a walk (`ownership.rs`)
    Walk(OwnerWalk),
    /// the isolation glue (`concurrency.rs`)
    Isolation,
    /// the descent glue of a scope, with or without budget (`descent.rs`)
    Descent(usize, Budget),
}

impl<'a> Cx<'a> {
    /// Runs `generate` (which generates the body of the step of a recursive glue function of `family`) with the
    /// calls of recursive glue of the same family deferred (see [`Self::defers`]).
    pub(crate) fn generating_step<R>(&mut self, family: StepOf, generate: impl FnOnce(&mut Self) -> R) -> R {
        let outer = self.step_of.replace(family);
        let r = generate(self);
        self.step_of = outer;
        r
    }

    /// Whether a call of the glue of `family` for `ty` is pushed onto the work list instead: inside the step of
    /// a recursive glue function of the same family, for a recursive type.
    pub(crate) fn defers(&mut self, family: StepOf, ty: TyId) -> bool {
        self.step_of == Some(family) && self.is_recursive(ty)
    }

    /// The C statement pushing the work item `item` with the arguments `ptr`, `aux` (C expressions) and `site`.
    pub(crate) fn push_work(item: &str, ptr: &str, aux: &str, site: &str) -> String {
        format!("oofrt_work_push({item}, (void *)({ptr}), (uintptr_t)({aux}), {site});")
    }

    /// Whether a value of the type can contain a value of the same type (through owners and growable arrays): its
    /// phase glue is split into an entry and a step, and its destroy glue runs the phases.
    pub(crate) fn is_recursive(&mut self, ty: TyId) -> bool {
        if let Some(&r) = self.recursive.get(&ty) {
            return r;
        }
        let tcx = self.tcx();
        let mut seen = HashSet::new();
        let mut pending = tcx.children(ty, true);
        let mut found = false;
        while let Some(t) = pending.pop() {
            if t == ty {
                found = true;
                break;
            }
            if seen.insert(t) {
                pending.extend(tcx.children(t, true));
            }
        }
        self.recursive.insert(ty, found);
        found
    }

    /// Name of the step of the phase glue of a recursive type.
    pub(crate) fn step_name(phase: Phase, ty: TyId) -> String {
        format!("oof_{}_{}_step", phase.name(), ty.0)
    }

    /// The glue a step calls for one of its parts: the step of a recursive part (whose work goes onto the same work
    /// list), the entry of any other; `None` if the phase does nothing for the part.
    fn part_glue(&mut self, phase: Phase, ty: TyId) -> Option<String> {
        let entry = self.phase_glue(phase, ty)?;
        Some(if self.is_recursive(ty) { Self::step_name(phase, ty) } else { entry })
    }

    /// Emits the entry and the step of the phase glue of the recursive type `ty`.
    pub(crate) fn gen_recursive_phase_glue(&mut self, phase: Phase, ty: TyId) {
        let entry = self.phase_names[&(phase, ty)].clone();
        let step = Self::step_name(phase, ty);
        let cty = self.cty(ty);
        let body = match phase {
            Phase::Hooks => self.hooks_step(ty),
            _ => self.sweep_step(phase, ty),
        };
        let params = format!("{cty} *p, const oofrt_site *site");
        self.emit_split_glue(&entry, &step, &params, "p, site", &format!("    (void)site;\n{body}"));
    }

    /// Emits the entry `void entry(params)` of a recursive glue function, which runs `step` (with the arguments
    /// `args`) and then the work it deferred, and the step itself with the body `body`.
    pub(crate) fn emit_split_glue(&mut self, entry: &str, step: &str, params: &str, args: &str, body: &str) {
        self.define_glue(format!(
            "{INTERNAL} void {entry}({params}) {{\n    size_t oof_mark = oofrt_work_mark();\n    {step}({args});\n    \
             oofrt_work_drain(oof_mark);\n}}\n"
        ));
        self.define_glue(format!("{INTERNAL} void {step}({params}) {{\n{body}}}\n"));
    }

    /// Name of the work item `<callee>_item(p, aux, site)` that runs the C statement `call` (a call of `callee`
    /// with arguments made of `p`, `aux` and `site`), emitted on the first request.
    pub(crate) fn work_trampoline(&mut self, callee: &str, call: &str) -> String {
        let name = format!("{callee}{WORK_ITEM_SUFFIX}");
        if self.work_items.insert(name.clone()) {
            self.emit_work_item(&name, &format!("    {call}\n"));
        }
        name
    }

    /// The body of the `hooks` step of `ty`: the destructor of the value, then its parts (see the module comment).
    fn hooks_step(&mut self, ty: TyId) -> String {
        let mut b = String::new();
        if let Some(target) = self.owner_target(ty) {
            if let Some(g) = self.part_glue(Phase::Hooks, target) {
                let tcty = self.cty_ref(target);
                let freeze = self.freeze(target, "o").unwrap_or_default();
                let _ = writeln!(b, "    {tcty} *o = *p;\n    if (o) {{ {freeze} {g}(o, site); }}");
            }
            return b;
        }
        let push_part = &mut |cx: &mut Self, b: &mut String, part: super::glue::Part| {
            if let Some(item) = cx.hooks_item(part.ty) {
                let push = format!("{}oofrt_work_push({item}, (void *){}, 0, site);\n", part.indent, part.ptr);
                b.insert_str(0, &push);
            }
        };
        match self.kind(ty).clone() {
            TyKind::Buffer(elem) => {
                if let Some(next) = self.hooks_elements(ty, elem) {
                    let _ = writeln!(b, "    {next}(p, 0, site);");
                }
            }
            TyKind::Array { elem, len } => {
                let len = len.value();
                if let Some(item) = self.hooks_item(elem) {
                    let _ = writeln!(
                        b,
                        "    for (uint64_t i = {len}; i-- > 0;)\n        \
                         oofrt_work_push({item}, (void *)&p->a[i], 0, site);"
                    );
                }
            }
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                let mut parts = String::new();
                self.visit_parts(ty, &mut parts, push_part);
                self.destructor_then_parts(&mut b, def, &parts);
            }
            _ => self.visit_parts(ty, &mut b, push_part),
        }
        b
    }

    /// Name of the work item running the `hooks` glue of `ty` on the value `p`; `None` if the
    /// phase does nothing for the type.
    fn hooks_item(&mut self, ty: TyId) -> Option<String> {
        let g = self.part_glue(Phase::Hooks, ty)?;
        let cty = self.cty_ref(ty);
        Some(self.work_trampoline(&g, &format!("{g}(({cty} *)p, site);")))
    }

    /// Name of the work item `oof_hooks_N_elem_item(p, i, site)` running the `hooks` glue of element `i` of the growable
    /// array `p` of the recursive type `ty` (with element type `elem`), after pushing itself for element `i + 1`;
    /// `None` if the phase does nothing for the elements.
    fn hooks_elements(&mut self, ty: TyId, elem: TyId) -> Option<String> {
        let g = self.part_glue(Phase::Hooks, elem)?;
        let name = format!("oof_hooks_{}_elem{WORK_ITEM_SUFFIX}", ty.0);
        let ecty = self.cty(elem);
        let freeze = self.freeze(elem, "b->data").map(|f| format!("    if (aux == 0) {f}\n")).unwrap_or_default();
        let body = format!(
            "    oofrt_buffer *b = p;\n    if (aux >= b->len) return;\n{freeze}    \
             if (aux + 1 < b->len) oofrt_work_push({name}, p, aux + 1, site);\n    \
             {g}(&(({ecty} *)b->data)[aux], site);\n"
        );
        self.emit_work_item(&name, &body);
        Some(name)
    }

    /// The body of a `release`, `check` or `free` step of `ty`: the glue of the inline parts, the objects behind
    /// owners and the elements of growable arrays deferred (see the module comment).
    fn sweep_step(&mut self, phase: Phase, ty: TyId) -> String {
        let mut b = String::new();
        let clear = phase == Phase::Free;
        if let Some(target) = self.owner_target(ty) {
            let item = self.object_item(phase, ty, target);
            let tcty = self.cty_ref(target);
            let _ = write!(b, "    {tcty} *o = *p;\n    if (o) {{\n        oofrt_work_push({item}, o, 0, site);\n");
            if clear {
                b.push_str("        *p = NULL;\n");
            }
            b.push_str("    }\n");
            return b;
        }
        if let TyKind::Buffer(elem) = *self.kind(ty) {
            let item = self.storage_item(phase, ty, elem);
            let push = format!("oofrt_work_push({item}, p->data, (uintptr_t)p->len, site);");
            let _ = write!(b, "    if (p->data) {{\n        {push}\n");
            if clear {
                b.push_str("        *p = (oofrt_buffer){0};\n");
            }
            b.push_str("    }\n");
            return b;
        }
        self.visit_parts(ty, &mut b, &mut |cx, b, part| {
            if let Some(g) = cx.part_glue(phase, part.ty) {
                let _ = writeln!(b, "{}{g}({}, site);", part.indent, part.ptr);
            }
        });
        b
    }

    /// Name of the work item `oof_<phase>_N_item(o, _, site)` of the recursive owner type `ty` (with target `target`):
    /// the phase on the object `o` and its lifetime check (`check`, first) or its release (`free`, last). The item
    /// of a chain link follows the chain in a loop instead ([`Self::chain_item`]).
    fn object_item(&mut self, phase: Phase, ty: TyId, target: TyId) -> String {
        let name = format!("oof_{}_{}{WORK_ITEM_SUFFIX}", phase.name(), ty.0);
        if self.chain_link(target) == Some(ty) {
            self.chain_item(&name, phase, ty, target);
            return name;
        }
        let tcty = self.cty_ref(target);
        let mut body = format!("    {tcty} *o = p;\n");
        let done = self.object_done(phase, target, "o").map(|d| format!("    {d}\n")).unwrap_or_default();
        let parts = self.part_glue(phase, target).map(|g| format!("    {g}(o, site);\n")).unwrap_or_default();
        body.push_str(&Self::in_phase_order(phase, &done, &parts));
        self.emit_work_item(&name, &body);
        name
    }

    /// `done` (the statement of `object_done`) and `parts` (the phase on the parts) in the order of the phase: the
    /// lifetime check of an object precedes the checks of its parts (see `Phase::Check`), its release follows the
    /// release of its parts.
    fn in_phase_order(phase: Phase, done: &str, parts: &str) -> String {
        if phase.checks() { format!("{done}{parts}") } else { format!("{parts}{done}") }
    }

    /// The statement that ends the phase on the object `o` of type `target`: its lifetime check (`check`, before
    /// its parts) or its release (`free`, after its parts).
    fn object_done(&self, phase: Phase, target: TyId, o: &str) -> Option<String> {
        match phase {
            Phase::Check => Some(self.root_check(phase, target, &self.object_header(target, o)?)),
            Phase::Precheck if matches!(self.kind(target), TyKind::Sync { .. }) => {
                Some(self.root_check(phase, target, &self.object_header(target, o)?))
            }
            Phase::Free => Some(self.free_call(target, o)),
            _ => None,
        }
    }

    /// The owner type through which objects of type `target` form *chains*, like the nodes of a list: `target` is
    /// a struct or an enum whose only recursive part is a single owner of a `target`. An object then reaches at most
    /// one further object of its type, and nothing else that is recursive, so glue can follow the chain in a loop.
    pub(crate) fn chain_link(&mut self, target: TyId) -> Option<TyId> {
        if !matches!(self.kind(target), TyKind::Struct { .. } | TyKind::Enum { .. }) {
            return None;
        }
        let mut recursive = Vec::new();
        self.visit_parts(target, &mut String::new(), &mut |cx, _, part| {
            if cx.is_recursive(part.ty) {
                recursive.push(part.ty);
            }
        });
        match recursive[..] {
            [link] if self.owner_target(link) == Some(target) => Some(link),
            _ => None,
        }
    }

    /// Emits the work item `name` of `phase` for the chain link `ty` (see [`Self::chain_link`]) with target `target`.
    ///
    /// Without the loop, the item of an object would push the item of the next object as its only work item, and
    /// `oofrt_work_run` would run that one directly after it. The loop runs the objects in exactly that order, but
    /// without a round trip through the work list per object: the check of each object, its parts (none of them
    /// recursive) and its release, in the order of the phase, then the next object. It takes constant stack space
    /// like the work list does. The owner field is not cleared before a release: its object is freed in the same
    /// iteration.
    fn chain_item(&mut self, name: &str, phase: Phase, ty: TyId, target: TyId) {
        let tcty = self.cty_ref(target);
        let mut parts = String::new();
        self.visit_parts(target, &mut parts, &mut |cx, b, part| {
            if part.ty == ty {
                let _ = writeln!(b, "{}oof_next = *({});", part.indent, part.ptr);
            } else if let Some(g) = cx.part_glue(phase, part.ty) {
                let _ = writeln!(b, "{}{g}({}, site);", part.indent, part.ptr);
            }
        });
        let parts: String = parts.lines().map(|l| format!("    {l}\n")).collect();
        let done = self.object_done(phase, target, "p").map(|d| format!("        {d}\n")).unwrap_or_default();
        let object = Self::in_phase_order(phase, &done, &parts);
        let sig = format!("{INTERNAL} void {name}(void *oof_first, uintptr_t aux, const oofrt_site *site)");
        let _ = writeln!(self.glue_protos, "{sig};");
        self.define_glue(format!(
            "{sig} {{\n    (void)aux;\n    {tcty} *p = oof_first;\n    do {{\n        \
             {tcty} *oof_next = NULL;\n{object}        p = oof_next;\n    }} while (p);\n}}\n"
        ));
    }

    /// Name of the work item `oof_<phase>_N_item(data, len, site)` of the recursive growable array type `ty` (with
    /// element type `elem`): the phase on the `len` elements at `data` and the lifetime check (`check`, first) or the
    /// release (`free`, last) of their storage.
    fn storage_item(&mut self, phase: Phase, ty: TyId, elem: TyId) -> String {
        let name = format!("oof_{}_{}{WORK_ITEM_SUFFIX}", phase.name(), ty.0);
        let ecty = self.cty(elem);
        let storage = self.storage_root(elem, "d");
        let mut body = format!("    {ecty} *d = p;\n");
        let elems = match self.part_glue(phase, elem) {
            Some(g) if !self.is_zst(elem) => format!("    for (uint64_t i = 0; i < aux; i++) {g}(&d[i], site);\n"),
            _ => String::new(),
        };
        let done = match phase {
            Phase::Check => format!("    oofrt_check_unlinked{}({storage}, site);\n", self.atomic_suffix(elem)),
            Phase::Free => format!("    {}\n", self.storage_free_call(elem, "d")),
            _ => String::new(),
        };
        body.push_str(&Self::in_phase_order(phase, &done, &elems));
        self.emit_work_item(&name, &body);
        name
    }

    /// Emits the prototype and the definition of a work item.
    fn emit_work_item(&mut self, name: &str, body: &str) {
        debug_assert!(is_work_item(name), "the stack bounds find the work items by their names: {name}");
        let sig = format!("{INTERNAL} void {name}(void *p, uintptr_t aux, const oofrt_site *site)");
        let _ = writeln!(self.glue_protos, "{sig};");
        self.define_glue(format!("{sig} {{\n    (void)aux; (void)site;\n{body}}}\n"));
    }
}
