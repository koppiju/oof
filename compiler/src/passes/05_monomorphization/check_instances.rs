//! Check instances of generic items: the rules of linear types that do not depend on the type arguments are checked
//! on the generic definition itself, so that a generic item no code instantiates (typically in a library) is
//! checked too, and an error is reported once, for the generic item (`Vector[T]`), not per instance.
//!
//! Monomorphization only creates the instances that concrete code reaches, and the later passes check those only.
//! A check instance is the instance of a generic function, or of the `@implicit` destructor of a generic struct or
//! enum, whose type arguments are its own type parameters: its body is rewritten like any instance's, but the
//! parameters stay [`TyKind::Param`] types. MIR construction checks its linearity like that of a concrete body
//! (`mir_build::check_linearity`): a type parameter counts as affine there, so only the linear types that are linear
//! for every type argument are reported (`#own T`, `Future[T]`, structs with an explicit destructor); whether a
//! field or variable of type `T` must be consumed is still checked per instance.
//!
//! Check instances are built on a copy of the program: their types and functions never reach the later passes.
//! Calls of other generic functions name instances that get signatures but no bodies, and calls of trait members on
//! types that contain type parameters stay abstract (`Mono::abstract_member`).

use std::collections::{HashMap, HashSet};

use super::Mono;
use crate::datastructures::library::LibraryFns;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{Destructor, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;

/// The check instances of the generic items of `program` that may hold values of linear types: a copy of `program`
/// extended by their definitions and a copy of `typed` (the output of the type checker) reduced to their bodies.
/// `None` if no generic item needs one. The generic items of the library are checked only if `library` asks for all
/// of it.
pub fn check_instances(program: &Program, typed: &Typed, library: LibraryFns) -> Option<(Program, Typed)> {
    let roots = roots(program, typed, library);
    if roots.is_empty() {
        return None;
    }
    let mut program = program.clone();
    let mut typed = typed.clone();
    typed.bodies.clear();
    typed.statics.clear();
    let mut m = Mono::new(&mut program, typed);
    // without bodies, only the signatures of the concrete items are rewritten (callees of the check instances), and
    // no instance gets a body yet
    m.check_only = Some(HashSet::new());
    m.rewrite_concrete_items();
    let mut instances = HashSet::new();
    for Root { def, destructor_of } in roots {
        let args = m.identity_args(def);
        // the instance of a destructor is the one its struct or enum instance names
        if let Some(adt) = destructor_of {
            m.adt_instance(adt, args.clone());
        }
        instances.insert(m.fn_instance(def, &args));
    }
    m.check_only = Some(instances.clone());
    m.drain();
    let (mut typed, _) = m.finish();
    typed.bodies.retain(|d, _| instances.contains(d));
    Some((program, typed))
}

impl Mono<'_> {
    /// The identity type arguments of the generic item `def`: its own type parameters.
    fn identity_args(&mut self, def: DefId) -> Vec<TyId> {
        let generics = self.generic.generics.get(&def).cloned().unwrap_or_default();
        self.typed.types.identity_args(&generics)
    }
}

/// A generic function that gets a check instance.
struct Root {
    def: DefId,
    /// the generic struct or enum whose destructor `def` is
    destructor_of: Option<DefId>,
}

/// The generic functions that get a check instance, in definition order: the `@implicit` destructors of generic
/// structs and enums with a member that may be linear, and the generic functions with a variable that may be linear.
fn roots(program: &Program, typed: &Typed, library: LibraryFns) -> Vec<Root> {
    let checked = |d: DefId| library == LibraryFns::All || !program.module(program.def(d).module).is_library();
    let generic = &typed.generic;
    let destructors: HashMap<DefId, (DefId, bool)> = typed
        .destructors()
        .filter(|(adt, _)| generic.generics.contains_key(adt))
        .map(|(adt, d)| (d.def, (adt, d.implicit)))
        .collect();
    let mut defs: Vec<DefId> = generic.bodies.keys().copied().filter(|d| checked(*d)).collect();
    defs.sort();
    let mut select = Selector { program, typed, affine: HashSet::new(), visiting: HashSet::new() };
    let mut needs_check = |def: DefId| match destructors.get(&def) {
        // the fields left at the end of an `@implicit` destructor are destroyed implicitly
        Some((adt, true)) => member_types(typed, *adt).collect::<Vec<_>>().into_iter().any(|t| select.may_be_linear(t)),
        _ => generic.bodies[&def].locals.iter().any(|l| select.may_be_linear(l.ty)),
    };
    defs.into_iter()
        .filter(|d| needs_check(*d))
        .map(|def| Root { def, destructor_of: destructors.get(&def).map(|(adt, _)| *adt) })
        .collect()
}

/// The types of the fields (or payloads) of the struct or enum `adt`.
fn member_types(typed: &Typed, adt: DefId) -> Box<dyn Iterator<Item = TyId> + '_> {
    match typed.structs.get(&adt) {
        Some(s) => Box::new(s.fields.iter().map(|f| f.ty)),
        None => Box::new(typed.enums[&adt].variants.iter().flat_map(|v| v.fields.iter().copied())),
    }
}

/// Selects the generic items worth a check instance.
struct Selector<'p> {
    program: &'p Program,
    typed: &'p Typed,
    /// the types known not to hold linear values
    affine: HashSet<TyId>,
    /// the structs and enums whose members are being visited (recursive types)
    visiting: HashSet<TyId>,
}

impl Selector<'_> {
    /// Whether a value of the (generic) type `ty` may hold a value of a type that is linear for every type argument:
    /// an over-approximation.
    fn may_be_linear(&mut self, ty: TyId) -> bool {
        if self.affine.contains(&ty) || self.visiting.contains(&ty) {
            return false;
        }
        let typed = self.typed;
        let linear = match typed.types.kind(ty) {
            TyKind::Future(_) | TyKind::Raw { own: true, .. } | TyKind::Ext { .. } => true,
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => match typed.destructor(*def) {
                // explicit, or private (and so linear in other modules)
                Some(Destructor { implicit, def: dtor, .. }) => !implicit || !self.program.def(dtor).is_pub,
                None => {
                    self.visiting.insert(ty);
                    let members: Vec<TyId> = member_types(typed, *def).chain(args.iter().copied()).collect();
                    let linear = members.into_iter().any(|t| self.may_be_linear(t));
                    self.visiting.remove(&ty);
                    linear
                }
            },
            TyKind::Tuple(elems) => elems.iter().any(|t| self.may_be_linear(*t)),
            TyKind::Array { elem: t, .. }
            | TyKind::Optional(t)
            | TyKind::Buffer(t)
            | TyKind::Owner { target: t, .. } => self.may_be_linear(*t),
            TyKind::Result { ok, err } => self.may_be_linear(*ok) || self.may_be_linear(*err),
            _ => false,
        };
        if !linear {
            self.affine.insert(ty);
        }
        linear
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use crate::driver::{Options, check};
    use crate::passes::resolver::Overlay;
    use crate::utils::diag::{Diag, Severity};

    /// The errors of checking the single-module program `src`, with the program's source.
    fn errors(src: &str) -> Vec<Diag> {
        let mut sources = Overlay::default();
        let path = PathBuf::from("/virtual/main.oof");
        sources.set(path.clone(), src.to_string());
        match check(&path, &Default::default(), &sources, Options::default()) {
            Ok(_) => Vec::new(),
            Err(rejected) => rejected.diags.into_iter().filter(|d| d.severity == Severity::Error).collect(),
        }
    }

    /// The source text at the location of `span` in `src`.
    fn text(src: &str, span: crate::datastructures::span::Span) -> &str {
        &src[span.lo..span.hi]
    }

    const VECTOR: &str = "use sal.heap\n\
        pub struct Vector[T](#own T data, usize cap, usize len)\n\
        impl Vector[T] {\n\
        \x20   pub Vector[T] empty() { unsafe Vector(0usize as #own T, 0, 0) }\n\
        \x20   @implicit\n\
        \x20   pub u0 drop(Self self) { DROP }\n\
        }\n";

    fn vector(drop: &str, main: &str) -> String {
        format!("{}{main}\n", VECTOR.replace("DROP", drop))
    }

    #[test]
    fn destructor_of_an_uninstantiated_generic_struct_must_consume_its_owning_pointer() {
        let src = vector("", "");
        let errs = errors(&src);
        assert_eq!(errs.len(), 1, "{errs:#?}");
        let d = &errs[0];
        let msg = "the destructor of `Vector[T]` must consume field `data`, which has the linear type `#own T`";
        assert_eq!(d.msg, msg);
        assert_eq!(text(&src, d.span), "drop");
        assert_eq!(text(&src, d.labels[0].span), "data");
        assert_eq!(d.labels[0].msg, "field `data` has the linear type `#own T`");
        let hint = d.notes.iter().find(|n| n.starts_with("hint:")).expect("a hint");
        assert!(hint.contains("`data, _, _ := self`") && hint.contains("`unsafe heap::dealloc(data)`"), "{hint}");
    }

    #[test]
    fn an_instantiated_generic_destructor_is_reported_once_for_the_generic_struct() {
        let src = vector("", "u8 main() {\n    _v := Vector[u32]::empty()\n    _w := Vector[u8]::empty()\n    0\n}");
        let msgs: Vec<String> = errors(&src).into_iter().map(|d| d.msg).collect();
        let msg = "the destructor of `Vector[T]` must consume field `data`, which has the linear type `#own T`";
        assert_eq!(msgs, vec![msg.to_string()]);
    }

    #[test]
    fn a_generic_destructor_that_frees_its_owning_pointer_is_accepted() {
        let drop = "data, _, _ := self\n        unsafe heap::dealloc(data)";
        assert!(errors(&vector(drop, "")).is_empty());
        assert!(errors(&vector(drop, "u8 main() {\n    _v := Vector[u32]::empty()\n    0\n}")).is_empty());
    }

    #[test]
    fn linear_variables_of_uninstantiated_generic_functions_must_be_consumed() {
        let src = "u0 leak[T](T value) {\n    p := unsafe 0usize as #own u8\n}\n";
        let errs = errors(src);
        assert_eq!(errs.len(), 1, "{errs:#?}");
        assert!(errs[0].msg.starts_with("value of linear type `#own u8` must be consumed"), "{}", errs[0].msg);
        assert_eq!(text(src, errs[0].span), "p");
        let consumed = "u0 keep[T](T value) {\n    p := unsafe 0usize as #own u8\n    ignore(p)\n}\n";
        assert!(errors(consumed).is_empty());
    }

    /// Whether a value of type `T` must be consumed depends on the type argument: it is checked per instance.
    #[test]
    fn fields_of_a_type_parameter_are_checked_per_instance() {
        let src = "pub struct Box[T](T value, #own u8 raw)\n\
            impl Box[T] {\n\
            \x20   @implicit\n\
            \x20   pub u0 drop(Self self) {\n\
            \x20       _, raw := self\n\
            \x20       ignore(raw)\n\
            \x20   }\n\
            }\n";
        assert!(errors(src).is_empty());
    }
}
