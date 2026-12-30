//! Linear type arguments (book: `types/generics.md`, "Linear type arguments"): a generic item that destroys a value of
//! its type parameter implicitly cannot be used with a linear type. The error is found in the body of the instance
//! (`elaborate::linearity`), but its cause is where the program chose the type argument: there it is reported
//! ([`at_instantiation`]), with the destruction in the body as a second location.
//!
//! A generic item that consumes or hands on all its values works with a linear type, so nothing is declared or asked
//! for: the body decides. The values in raw memory are the exception, as the compiler does not know them: the destructor of
//! a container is looked at as a whole ([`forgotten_in_blocks`]).

use std::collections::{BTreeSet, HashSet};

use super::TyCx;
use super::elaborate::linear_part;
use crate::datastructures::ir::hir::{Body, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// An item of the program that uses a generic item with a linear type.
struct Use {
    /// the function that uses it
    by: DefId,
    module: ModuleId,
    span: Span,
}

/// The error `found` of the function `owner`, which destroys a value of the type `linear` implicitly: if `owner`
/// belongs to an instance of a generic item with `linear` in a type argument, the error at the code that is
/// responsible for the instance; otherwise `found` itself. `mem::destroy` works for its caller: the error is about the
/// call.
pub(super) fn at_instantiation(tcx: &TyCx, owner: DefId, linear: TyId, mut found: Diag) -> Diag {
    let mut item = instance_of(tcx, owner);
    let mut seen = HashSet::new();
    if tcx.in_raw_memory_module(owner) {
        let Some(call) = first_use(tcx, item, linear, &seen) else { return found };
        (found.module, found.span) = (call.module, call.span);
        seen.insert(item);
        item = instance_of(tcx, call.by);
    }
    while linear_argument(tcx, item, linear).is_some() && seen.insert(item) {
        let Some(place) = first_use(tcx, item, linear, &seen) else { return found };
        if linear_argument(tcx, place.by, linear).is_none() {
            return error(tcx, item, linear, &place, &found);
        }
        item = instance_of(tcx, place.by);
    }
    found
}

/// The errors for the implicit destructors of generic types that free a block of `sal.heap` for values of a linear type
/// argument, but neither take such a value out of it nor destroy it (which is an error of its own): whatever is in the
/// block would be forgotten. The rule only asks whether the destructor or a function it calls does the one and the other,
/// not in which order or how often: the compiler does not know which places of a block hold values.
pub(super) fn forgotten_in_blocks(tcx: &TyCx) -> Vec<Diag> {
    let types: BTreeSet<DefId> = tcx.typed.type_arguments.keys().copied().collect();
    types.into_iter().filter_map(|t| forgotten_by(tcx, tcx.typed.implicit_destructor(t)?)).collect()
}

/// The error for the destructor `drop` ([`forgotten_in_blocks`]).
fn forgotten_by(tcx: &TyCx, drop: DefId) -> Option<Diag> {
    let (mut reached, mut work, mut freed) = (HashSet::from([drop]), vec![drop], None);
    while let Some(f) = work.pop() {
        let Some(body) = tcx.typed.bodies.get(&f) else { continue };
        for (callee, span) in calls(body) {
            let linear = || linear_value(tcx, callee, tcx.def_module(f));
            match raw_memory_function(tcx, callee) {
                Some("dealloc") => freed = freed.or_else(|| Some((linear()?, f, span))),
                Some("take" | "destroy" | "destroy_all") if linear().is_some() => return None,
                _ => {}
            }
            if reached.insert(callee) {
                work.push(callee);
            }
        }
    }
    let (linear, f, span) = freed?;
    let forgets = format!("the block is freed here, and no `{}` is taken out of it before", tcx.ty_str(linear));
    Some(at_instantiation(tcx, drop, linear, Diag::error(tcx.def_module(f), span, forgets)))
}

/// The functions `body` calls, each with the call.
fn calls(body: &Body) -> impl Iterator<Item = (DefId, Span)> + '_ {
    body.exprs.iter().filter_map(|e| match e.kind {
        ExprKind::Call { callee, .. } => Some((callee, e.span)),
        _ => None,
    })
}

/// The name of the function of `std.mem` or `sal.heap` that `f` is an instance of.
fn raw_memory_function<'t>(tcx: &'t TyCx, f: DefId) -> Option<&'t str> {
    let generic = tcx.typed.generic_of.get(&f)?;
    let module = &tcx.program.module(tcx.def_module(*generic)).name;
    (module == "std.mem" || module == "sal.heap").then(|| tcx.program.def(*generic).name.as_str())
}

/// The linear type that is stored in the values the instance `f` of a function on raw memory works with.
fn linear_value(tcx: &TyCx, f: DefId, module: ModuleId) -> Option<TyId> {
    let arguments = tcx.typed.type_arguments.get(&f)?;
    arguments.iter().find_map(|(_, value)| linear_part(tcx, *value, module))
}

/// The error `found` of the function `owner`, which destroys the array `array` although it may hold linear elements: as
/// [`at_instantiation`].
pub(crate) fn array_at_instantiation(tcx: &TyCx, owner: DefId, array: TyId, found: Diag) -> Diag {
    let elements = tcx.children(array, true);
    match elements.into_iter().find_map(|e| linear_part(tcx, e, tcx.def_module(owner))) {
        Some(linear) => at_instantiation(tcx, owner, linear, found),
        None => found,
    }
}

/// The generic instance that the function `f` belongs to: the struct or enum it is a method (or the destructor) of, if
/// that is an instance, or else `f`.
fn instance_of(tcx: &TyCx, f: DefId) -> DefId {
    let receiver = tcx.typed.fns.get(&f).and_then(|sig| sig.self_ty).map(|t| tcx.kind(t));
    match receiver {
        Some(TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) if tcx.typed.type_arguments.contains_key(def) => *def,
        _ => f,
    }
}

/// The type parameter of the instance `item` whose argument is or stores the type `linear`: its name and the argument.
fn linear_argument<'t>(tcx: &'t TyCx, item: DefId, linear: TyId) -> Option<&'t (String, TyId)> {
    let linear = tcx.kind(linear);
    let arguments = tcx.typed.type_arguments.get(&item)?;
    arguments.iter().find(|(_, argument)| tcx.reaches(*argument, true, &|k| k == linear))
}

/// Where the program uses the instance `item` first (in source order), in a function that is not a part of the
/// instance; in one without a linear type argument, if there is any. `seen` are the instances already followed.
fn first_use(tcx: &TyCx, item: DefId, linear: TyId, seen: &HashSet<DefId>) -> Option<Use> {
    let uses = tcx.typed.bodies.iter().filter(|(f, _)| !seen.contains(&instance_of(tcx, **f))).filter_map(|(f, body)| {
        let span = use_in(tcx, body, item)?;
        Some(Use { by: *f, module: tcx.def_module(*f), span })
    });
    uses.min_by_key(|u| (linear_argument(tcx, instance_of(tcx, u.by), linear).is_some(), u.module, u.span.lo, u.by))
}

/// The first expression of `body` that calls the instance `item` or has it as its type.
fn use_in(tcx: &TyCx, body: &Body, item: DefId) -> Option<Span> {
    let uses = body.exprs.iter().filter(|e| match (&e.kind, tcx.kind(e.ty)) {
        (ExprKind::Call { callee: f, .. } | ExprKind::FnRef { def: f, .. }, _) if *f == item => true,
        (_, TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) => *def == item,
        _ => false,
    });
    uses.map(|e| e.span).min_by_key(|s| (s.lo, s.hi))
}

/// The error at `place` for the instance `item`, whose body destroys a value of the type `linear` where `found` says.
fn error(tcx: &TyCx, item: DefId, linear: TyId, place: &Use, found: &Diag) -> Diag {
    let (parameter, _) = linear_argument(tcx, item, linear).expect("an instance with a linear argument");
    let generic = tcx.program.def(tcx.typed.generic_of.get(&item).copied().unwrap_or(item));
    let (instance, generic_name, ls) = (&tcx.program.def(item).name, &generic.name, tcx.ty_str(linear));
    let msg = format!("`{instance}` destroys values of the linear type `{ls}`, which must be consumed instead");
    let mut d = Diag::error(place.module, place.span, msg)
        .label(place.module, place.span, format!("the type parameter `{parameter}` of `{generic_name}` stands for `{ls}` here"))
        .label(found.module, found.span, found.msg.clone());
    if let TyKind::Struct { def, .. } | TyKind::Enum { def, .. } = tcx.kind(linear) {
        let decl = tcx.program.def(*def);
        d = d.label(decl.module, decl.span, format!("`{ls}` is declared here"));
    }
    d.note(format!(
        "a value of a linear type is never destroyed implicitly, so `{generic_name}` works with such a type only if it \
         hands on or consumes every `{parameter}` it gets"
    ))
    .hint(format!("keep the values in a growable array `[{ls}]`, which `drain` ends, or use a type that is not linear"))
}
