//! Tests of monomorphization: the instances created for small programs.

use crate::datastructures::ir::hir::{ExprKind, Lit};
use crate::datastructures::types::consts::ArrayLen;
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

/// Type-checks and monomorphizes `src` (without type errors); the monomorphization errors.
fn mono_errors(src: &str) -> Vec<crate::utils::diag::Diag> {
    let mut diags = Diags::default();
    let mut program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:#?}", diags.list);
    super::run(&mut program, typed, crate::datastructures::library::LibraryFns::Reached).1
}

#[test]
fn const_arguments_name_instances_and_become_literals() {
    let (p, t) = mono(
        "usize count[T, usize N](&[T; N] xs) { N }\n\
         u8 main() { a := count(&[1u8, 2]); b := count(&[true]); c := count[u8, 2](&[3u8, 4]); 0 }",
    );
    assert_eq!(body_names(&p, &t), vec!["count[u1, 1]", "count[u8, 2]", "main"]);
    let count = t.bodies.iter().find(|(d, _)| p.def(**d).name == "count[u8, 2]").map(|(_, b)| b).expect("instance");
    assert!(count.exprs.iter().any(|e| matches!(e.kind, ExprKind::Lit(Lit::Int(2)))));
    assert!(!count.exprs.iter().any(|e| matches!(e.kind, ExprKind::ConstArg(_))));
    // every array type of the instance has a number as its length
    for e in &count.exprs {
        if let TyKind::Array { len, .. } = t.types.kind(e.ty) {
            assert!(len.known().is_some());
        }
    }
}

#[test]
fn computed_lengths_and_repetitions_are_folded() {
    let (p, t) = mono(
        "[u8; N + 1] padded[usize N]() { [7u8; N + 1] }\n\
         u8 main() { x := padded[2](); 0 }",
    );
    let padded = t.bodies.iter().find(|(d, _)| p.def(**d).name == "padded[2]").map(|(_, b)| b).expect("instance");
    assert!(padded.exprs.iter().any(|e| matches!(e.kind, ExprKind::Repeat { count: ArrayLen::Known(3), .. })));
}

/// `[x; 3]` of a move type becomes a block binding `x` once and a list of two clones and `x` itself; in the instance
/// of a generic function for a copy type the repetition stays.
#[test]
fn repetitions_of_move_types_become_clones() {
    let (p, t) = mono(
        "@impl(Clone) struct N([char] t)\n\
         [T; 3] three[T: Clone](T x) { [x; 3] }\n\
         u8 main() { a := three(N(\"x\"))\n b := three(1u8)\n 0 }",
    );
    let body = |name: &str| t.bodies.iter().find(|(d, _)| p.def(**d).name == name).map(|(_, b)| b).expect(name);
    let moved = body("three[N]");
    assert!(!moved.exprs.iter().any(|e| matches!(e.kind, ExprKind::Repeat { .. })));
    let list = moved.exprs.iter().find_map(|e| match &e.kind {
        ExprKind::List(xs) => Some(xs.clone()),
        _ => None,
    });
    let list = list.expect("the repetition becomes a list");
    assert_eq!(list.len(), 3);
    let calls = list.iter().filter(|x| matches!(moved.exprs[x.0 as usize].kind, ExprKind::Call { .. })).count();
    assert_eq!(calls, 2, "two clones, then the value itself");
    assert!(body("three[u8]").exprs.iter().any(|e| matches!(e.kind, ExprKind::Repeat { .. })));
}

#[test]
fn instances_of_generic_items_are_checked_against_bounds_and_lengths() {
    let errs = mono_errors(
        "usize pos[usize N: N > 0]() { N }\n\
         usize outer[usize M]() { pos[M - 1]() }\n\
         u8 main() { x := outer[1](); 0 }",
    );
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert_eq!(errs[0].msg, "the instance `pos[0]` does not satisfy the bound `N > 0` of `pos`");
    assert_eq!(errs[0].labels[0].msg, "the arguments are computed in the instance `outer[1]`");

    let errs = mono_errors("usize shrink[usize N]() { xs := [0u8; N - 1]; xs.len }\nu8 main() { x := shrink[0](); 0 }");
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert_eq!(errs[0].msg, "an array length of the instance `shrink[0]` is negative: `-1`");
}
