//! Tests of monomorphization: the instances created for small programs.

use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::{Program, load_source};
use crate::passes::type_checker::check_program;
use crate::utils::diag::Diags;

/// Type-checks and monomorphizes `src`; panics on errors.
fn mono(src: &str) -> (Program, crate::datastructures::types::sigs::Typed) {
    let mut diags = Diags::default();
    let mut program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:#?}", diags.list);
    let (typed, errs) = super::run(&mut program, typed, crate::datastructures::library::LibraryFns::Reached);
    assert!(errs.is_empty(), "{:#?}", errs);
    (program, typed)
}

/// The names of the functions with bodies.
fn body_names(program: &Program, typed: &crate::datastructures::types::sigs::Typed) -> Vec<String> {
    let mut names: Vec<String> = typed.bodies.keys().map(|d| program.def(*d).name.clone()).collect();
    names.sort();
    names
}

#[test]
fn one_instance_per_type_argument_list() {
    let (p, t) = mono(
        "T id[T](T x) { x }\n\
         u8 main() { a := id(1); b := id(true); c := id(2); d := id[u8](3); 0 }",
    );
    let names = body_names(&p, &t);
    assert_eq!(names, vec!["id[i32]", "id[u1]", "id[u8]", "main"]);
    assert!(t.generic.generics.is_empty() && t.generic.bodies.is_empty());
}

#[test]
fn generic_structs_become_concrete_structs() {
    let (p, t) = mono(
        "@copy struct Pair[A, B](A first, B second)\n\
         u8 main() { p := Pair(1u8, true); q := Pair(p, 2); 0 }",
    );
    // the structs of the program (those of the library that every program loads, and the tuples of its signatures,
    // aside)
    let own = |d: &&DefId| !p.module(p.def(**d).module).is_library() && !t.structs[*d].is_tuple;
    let mut structs: Vec<&str> = t.structs.keys().filter(own).map(|d| p.def(*d).name.as_str()).collect();
    structs.sort();
    assert_eq!(structs, vec!["Pair[Pair[u8, u1], i32]", "Pair[u8, u1]"]);
    for (d, s) in &t.structs {
        assert_eq!(p.def(*d).kind, DefKind::Struct);
        for f in &s.fields {
            assert!(!t.types.has_params(f.ty));
            assert_eq!(p.def(f.def).parent, Some(*d));
        }
    }
    // no type in a body mentions a generic struct
    for b in t.bodies.values() {
        for e in &b.exprs {
            if let TyKind::Struct { args, .. } = t.types.kind(e.ty) {
                assert!(args.is_empty());
            }
        }
    }
}

#[test]
fn shared_mutable_types_name_instances() {
    // `&mut sync Box[i64]` names the instance `Box[i64]` like the `sync` local it links to: the analyses that find the
    // storage a lock or a link may concern by its type see one type, not a generic one beside its instance
    let (p, t) = mono(
        "struct Box[T](T v)\nu0 bump(&mut sync Box[i64] d) {}\n\
         u8 main() { sync Box[i64] d = Box(0i64)\n bump(&mut d)\n 0 }",
    );
    let bump = t.fns.iter().find(|(d, _)| p.def(**d).name == "bump").map(|(_, s)| s).expect("bump");
    let TyKind::Link { target, .. } = t.types.kind(bump.params[0].ty) else { panic!("a link parameter") };
    let TyKind::Sync { inner, .. } = t.types.kind(*target) else { panic!("a link to `sync` storage") };
    let TyKind::Struct { def, args } = t.types.kind(*inner) else { panic!("a struct") };
    assert!(args.is_empty(), "the generic struct is replaced by its instance");
    assert_eq!(p.def(*def).name, "Box[i64]");
}

#[test]
fn trait_calls_resolve_to_impls_and_provided_functions() {
    let (p, t) = mono(
        "@copy struct P(i32 v)\n\
         impl Ord for P { Ordering .cmp(&P o) { if this.v < o.v { Ordering::Less } else if this.v == o.v { Ordering::Equal } else { Ordering::Greater } } }\n\
         u1 f(P a, P b) { a < b }\n\
         u8 main() { x := 3 < 4; 0 }",
    );
    let names = body_names(&p, &t);
    // `a < b` calls the provided `lt` instantiated for `P`, which calls the impl's `cmp`
    assert!(names.contains(&"P::lt".to_string()), "{names:?}");
    assert!(names.contains(&"cmp".to_string()), "{names:?}");
}

#[test]
fn intrinsic_impls_are_synthesized() {
    let (p, t) = mono(
        "T max[T: Ord](T a, T b) { if a > b { a } else { b } }\n\
         @impl(Clone) struct S(*i32 v)\n\
         u8 main() { m := max(1, 2); s := S(new 1); c := s.clone(); 0 }",
    );
    let names = body_names(&p, &t);
    for n in ["max[i32]", "i32::gt", "i32::cmp", "S::clone", "*i32::clone", "i32::clone"] {
        assert!(names.iter().any(|x| x == n), "missing {n} in {names:?}");
    }
}

#[test]
fn runaway_instantiation_is_reported() {
    let mut diags = Diags::default();
    let mut program = load_source("u0 f[T](T x) { f(new x) }\nu8 main() { f(1); 0 }", &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:#?}", diags.list);
    let (_, errs) = super::run(&mut program, typed, crate::datastructures::library::LibraryFns::Reached);
    let e = errs.iter().find(|e| e.msg.contains("does not terminate")).expect("the error");
    assert_eq!(e.hints().len(), 1, "{e:#?}");
}

/// Error types for the conversions of functions: a variant set, sets that hold values, and what they are made of.
const ERROR_TYPES: [&str; 9] = ["P", "Q", "V", "W", "P | Q", "P | V", "V | W", "P | V | W", "U"];

/// A program with the error types [`ERROR_TYPES`].
fn with_error_types(rest: &str) -> String {
    format!("@copy enum P(A)\n@copy enum Q(B, C)\n@copy enum V(D(u32 n))\n@copy enum W(E(u8 a, u64 b), F)\nenum U = P | V\n{rest}")
}

#[test]
fn a_function_has_one_adapter_per_error_type() {
    let (p, t) = mono(&with_error_types(
        "u32 f(u32 n) !P { n }\nu0 take(fn u32 (u32) !P | V g) { }\nu0 take_ids(fn u32 (u32) !P | Q g) { }\n\
         u8 main() {\n take(f)\n take(f)\n take_ids(f)\n fn u32 (u32) !U g = f\n\
         take((f as fn u32 (u32) !P | V))\n fn u32 (u32) !P | V | W h = f as fn u32 (u32) !P | V\n 0 }",
    ));
    let names = body_names(&p, &t);
    let adapters: Vec<&String> = names.iter().filter(|n| n.starts_with("f as ")).collect();
    assert_eq!(adapters, ["f as fn u32 (u32) !P | V", "f as fn u32 (u32) !P | V | W"]);
    // an adapter calls the function itself, not another adapter
    let f = t.bodies.keys().copied().find(|d| p.def(*d).name == "f").expect("`f`");
    for (_, body) in t.bodies.iter().filter(|(d, _)| p.def(**d).name.starts_with("f as ")) {
        assert!(body.exprs.iter().any(|e| matches!(e.kind, ExprKind::Call { callee, .. } if callee == f)));
    }
}

/// The type checker and monomorphization agree on which error types are stored alike: a function pointer that the type
/// checker converts never needs an adapter (`Mono::adapt_functions` would panic), and a named function always converts
/// to a type with more errors.
#[test]
fn converted_function_pointers_need_no_adapter() {
    let accepts = |src: &str| {
        let mut diags = Diags::default();
        let program = load_source(src, &mut diags);
        check_program(&program, &mut diags);
        !diags.has_errors()
    };
    let mut converted = Vec::new();
    for from in ERROR_TYPES {
        for to in ERROR_TYPES.into_iter().filter(|to| *to != from) {
            let named = with_error_types(&format!("u32 f(u32 n) !{from} {{ n }}\nu8 main() {{ fn u32 (u32) !{to} g = f\n 0 }}"));
            let pointer = with_error_types(&format!(
                "u32 f(u32 n) !{from} {{ n }}\nu8 main() {{ mut fn u32 (u32) !{from} g = f\n fn u32 (u32) !{to} h = g\n 0 }}"
            ));
            let by_name = accepts(&named);
            if by_name {
                mono(&named);
            }
            if accepts(&pointer) {
                assert!(by_name, "`{from}` to `{to}`");
                mono(&pointer);
                converted.push((from, to));
            }
        }
    }
    assert_eq!(converted, [("P", "P | Q"), ("Q", "P | Q"), ("P | V", "U"), ("U", "P | V")]);
}
