//! Check instances of generic items: the rules that do not depend on the type arguments are checked on the generic
//! definition itself, so that a generic item no code instantiates (typically in a library) is checked too, and an
//! error is reported once, for the generic item (`Vector[T]`), not per instance.
//!
//! Monomorphization only creates the instances that concrete code reaches, and the later passes check those only.
//! A check instance is the instance of a generic function, or of the destructor of a generic struct or enum, whose
//! type arguments are its own type parameters: its body is rewritten like any instance's, but the parameters stay
//! [`TyKind::Param`](crate::datastructures::types::ty::TyKind::Param) types. MIR construction checks it like a
//! concrete body (`mir_build::check_generic`) and keeps the errors that hold for every type argument.
//!
//! Check instances are built on a copy of the program: their types and functions never reach the later passes.
//! Calls of other generic functions name instances that get signatures but no bodies, and calls of trait members on
//! types that contain type parameters stay abstract (`Mono::abstract_member`).

use std::collections::{HashMap, HashSet};

use super::Mono;
use crate::datastructures::library::LibraryFns;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::Program;

/// The check instances of the generic items of `program`: a copy of `program` extended by their definitions and a
/// copy of `typed` (the output of the type checker) reduced to their bodies. `None` if there are no generic items
/// to check. The generic items of the library are checked only if `library` asks for all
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
    /// the generic struct or enum whose destructor or error-path destructor `def` is
    destructor_of: Option<DefId>,
}

/// The generic functions that get a check instance, in definition order: every generic function with a body (the
/// destructors of generic structs and enums included), those of the library only if `library` asks for all of it.
/// Functions with const parameters (D164) get none: the later passes need the lengths of arrays, which depend on
/// the values, so their errors are found on the instances.
fn roots(program: &Program, typed: &Typed, library: LibraryFns) -> Vec<Root> {
    let generic = &typed.generic;
    let has_const_params = |d: DefId| generic.generics.get(&d).is_some_and(|g| g.has_const_params());
    let checked = |d: DefId| {
        (library == LibraryFns::All || !program.module(program.def(d).module).is_library()) && !has_const_params(d)
    };
    let destructors: HashMap<DefId, DefId> = typed
        .destructors()
        .filter(|(adt, _)| generic.generics.contains_key(adt))
        // an error-path destructor with another name than `drop` acts on the type's fields like the destructor
        .flat_map(|(adt, d)| [Some(d.def), d.on_error].into_iter().flatten().map(move |f| (f, adt)))
        .collect();
    let mut defs: Vec<DefId> = generic.bodies.keys().copied().filter(|d| checked(*d)).collect();
    defs.sort();
    defs.into_iter().map(|def| Root { def, destructor_of: destructors.get(&def).copied() }).collect()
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

    /// The warnings of checking `src` about moves that depend on type arguments.
    fn warnings(src: &str) -> Vec<Diag> {
        let mut sources = Overlay::default();
        let path = PathBuf::from("/virtual/main.oof");
        sources.set(path.clone(), src.to_string());
        let checked = check(&path, &Default::default(), &sources, Options::default());
        checked.unwrap_or_else(|r| panic!("{src}: {:?}", r.diags)).warnings.into_iter().filter(|d| d.msg.starts_with("whether")).collect()
    }

    /// Whether `x := this.v` empties the optional depends on the type argument, which only `replace` and an assignment to
    /// the place make irrelevant.
    #[test]
    fn moves_that_empty_a_place_for_some_type_arguments() {
        let src = |bounds: &str, field: &str, body: &str| {
            format!(
                "struct Box[T](T v)\nstruct Slot[T{bounds}](?{field} v, [?{field}] all)\nimpl Slot[T{bounds}] {{\n\
                 \x20   ?{field} mut.pull() {{\n        {}\n    }}\n}}\nu8 main() {{ 0 }}",
                body.replace('\n', "\n        ")
            )
        };
        for field in ["T", "Box[T]", "(u8, T)"] {
            for body in ["x := this.v\nx", "this.v", "if some(x) = this.v { return some(x) }\nnone", "this.all[0]", "l := &mut this.v\n*l", "match this.v { some(x) => some(x), none => none }"] {
                let src = src("", field, body);
                let found = warnings(&src);
                let [d] = &found[..] else { panic!("{src}: {found:?}") };
                let place = if body.contains("all") { "this.all[0]" } else if body.contains("*l") { "*l" } else { "this.v" };
                assert!(d.msg.starts_with(&format!("whether this empties `{place}`")), "{}", d.msg);
                assert!(d.hints()[0].starts_with(&format!("write `replace(&mut {place}, none)`")), "{:?}", d.hints());
                assert!(d.msg.ends_with("depends on the type argument for `T`"), "{}", d.msg);
                assert!(text(&src, d.span).contains(place), "{}", text(&src, d.span));
            }
            for body in [
                "replace(&mut this.v, none)",
                "x := this.v\nthis.v = none\nx",
                "i := 0usize\nx := this.all[i]\nthis.all[i] = none\nx",
                "mut l := this.pull()\nx := l\nl = none\nx",
            ] {
                assert!(warnings(&src("", field, body)).is_empty(), "{field}: {body}");
            }
        }
        assert!(warnings(&src(": Copy", "T", "this.v")).is_empty());
        assert!(warnings(&format!("use std.num::{{ int }}\n{}", src(": int", "T", "this.v"))).is_empty());
        assert!(warnings(&src("", "[T]", "this.v")).is_empty(), "always moved");
        assert!(warnings(&src("", "&T", "this.v")).is_empty(), "always copied");
        let allowed = src("", "T", "this.v").replace("?T mut.pull", "@allow(type_dependent_move)\n?T mut.pull");
        assert!(warnings(&allowed).is_empty());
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

    /// The owner's example: a destructor that unpacks `self` and then moves a field out of it.
    const MOVING_VECTOR: &str = "use sal.heap\n\
        pub struct Vector[T](#own T buf, usize cap, usize len)\n\
        impl Vector[T] {\n\
        \x20   pub Self empty() { Self(unsafe 0usize as #own T, 0, 0) }\n\
        \x20   @implicit\n\
        \x20   pub u0 drop(Self self) {\n\
        \x20       buf, .. := self\n\
        \x20       unsafe heap::dealloc(self.buf)\n\
        \x20       unsafe heap::dealloc(buf)\n\
        \x20   }\n\
        }\n";

    const MOVE_OUT_OF_RECEIVER: &str = "cannot move the value of the move type `#own T` out of `self.buf`";

    /// The messages of the errors of `src`, checking that the second one is the use of `self` after the unpacking.
    fn moving_vector_errors(src: &str) {
        let errs = errors(src);
        assert_eq!(errs.len(), 2, "{errs:#?}");
        assert!(errs[0].msg.starts_with(MOVE_OUT_OF_RECEIVER), "{}", errs[0].msg);
        assert_eq!(text(src, errs[0].span), "heap::dealloc(self.buf)");
        assert_eq!(errs[1].msg, "use of moved value `self`");
        let declared = errs[0].labels.iter().find(|l| l.msg.contains("declared here")).expect("a declaration label");
        assert!(declared.msg.contains("`Vector[T]`"), "{}", declared.msg);
    }

    #[test]
    fn moves_in_an_uninstantiated_generic_destructor_are_reported_at_its_definition() {
        moving_vector_errors(MOVING_VECTOR);
    }

    #[test]
    fn moves_in_an_instantiated_generic_destructor_are_reported_once() {
        let main = "u8 main() {\n    _v := Vector[u32]::empty()\n    _w := Vector[i64]::empty()\n    0\n}\n";
        moving_vector_errors(&format!("{MOVING_VECTOR}{main}"));
    }

    /// Whether using a value of type `T` twice is an error depends on the type argument: the generic function itself
    /// is accepted, an instance for a move type is rejected (once), an instance for a copy type is accepted.
    #[test]
    fn transfers_of_type_parameters_are_checked_per_instance() {
        let dup = "T dup[T](T value) {\n    _copy := value\n    value\n}\nstruct Name(*Item text)\nstruct Item(u8 v)\n";
        assert!(errors(dup).is_empty());
        assert!(errors(&format!("{dup}u8 main() {{\n    _p := dup(3u32)\n    0\n}}\n")).is_empty());
        let moved = errors(&format!("{dup}u8 main() {{\n    _p := dup(Name(new Item(1)))\n    0\n}}\n"));
        assert_eq!(moved.len(), 1, "{moved:#?}");
        assert_eq!(moved[0].msg, "use of moved value `value`");
    }

    #[test]
    fn transfers_allowed_by_a_copy_bound_are_accepted() {
        assert!(errors("[T; 2] dup[T: Copy](T value) { [value, value] }\n").is_empty());
    }
}
