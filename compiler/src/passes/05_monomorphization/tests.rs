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

/// Whatever way a value comes to a const parameter, it is one of the parameter's type.
#[test]
fn const_arguments_outside_of_their_type_are_errors() {
    let error = |src: &str| {
        let errs = mono_errors(src);
        assert_eq!(errs.len(), 1, "{errs:#?}\nin:\n{src}");
        (errs[0].msg.clone(), errs[0].notes.clone())
    };
    let below = "u8 v[u8 M]() { M }\nu8 w[u8 M]() { v[M - 1]() }\nu8 x[u8 M]() { w[M / 2]() }\nu8 main() { x[1]() }";
    let (msg, notes) = error(below);
    assert_eq!(msg, "the value given for the const parameter `M` of `v` is -1, which does not fit `u8`");
    assert_eq!(notes[..2], ["`u8` holds 0 to 255", "the instances that lead here: `x[1]` -> `w[0]` -> `v[-1]`"]);

    let v = |rest: &str| error(&format!("u8 v[u8 M]() {{ M }}\n{rest}")).0;
    let msg = v("u8 z[u8 M]() { v[M + 1]() }\nu8 main() { z[254]() + z[255]() }");
    assert_eq!(msg, "the value given for the const parameter `M` of `v` is 256, which does not fit `u8`");
    let msg = v("u8 z[u8 M]() { v[10 / M]() }\nu8 main() { z[0]() }");
    assert_eq!(msg, "the value given for the const parameter `M` of `v` is undefined: `10 / 0`");
    // a value of another integer type
    let msg = v("u8 z[usize N]() { v[N * 1]() }\nu8 main() { z[256]() }");
    assert_eq!(msg, "the value given for the const parameter `M` of `v` is 256, which does not fit `u8`");
    // the position of a type, and a method of the type
    let s = "struct S[usize N](u8 x)\nimpl S[N] { pub usize .n() { N } }\n";
    let (msg, _) = error(&format!("{s}u8 z[usize N]() {{ s := S[N - 1](3); s.x }}\nu8 main() {{ z[0]() }}"));
    assert_eq!(msg, "the value given for the const parameter `N` of `S` is -1, which does not fit `usize`");
    // the type of a field, reported once although a variable of the outer type needs both
    let nested = "struct S[u8 N](u8 x)\nstruct T[u8 N](?S[N * 2] s)\nu8 main() { _t := T[128](none); 0 }";
    let (msg, notes) = error(nested);
    assert_eq!(msg, "the value given for the const parameter `N` of `S` is 256, which does not fit `u8`");
    assert_eq!(notes[1], "the instances that lead here: `T[128]` -> `S[256]`");
    // a value inferred from the length of an array
    let infer = "u8 len[u8 N](&[u8; N] xs) { N }\nu8 z[usize N]() { xs := [1u8; N + 1]; len(&xs) }\nu8 main() { z[255]() }";
    let (msg, _) = error(infer);
    assert_eq!(msg, "the value given for the const parameter `N` of `len` is 256, which does not fit `u8`");
}

#[test]
fn endless_const_instances_are_errors() {
    let src = "usize f[usize N](usize k) { if k == 0 { N } else { f[N + 1](k - 1) } }\nu8 main() { f[0](3) as u8 }";
    let errs = mono_errors(src);
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert_eq!(errs[0].msg, "the instances of `f` never end");
    let chain = "the instances that lead here: `f[0]` -> `f[1]` -> `f[2]` -> .. -> `f[298]` -> `f[299]` -> `f[300]`";
    assert!(errs[0].notes.iter().any(|n| n == chain), "{errs:#?}");
}

/// Error types for the conversions of functions: a variant set, sets that hold values, and what they are made of.
const ERROR_TYPES: [&str; 10] = ["P", "Q", "V", "W", "P | Q", "P | V", "V | W", "P | V | W", "P | Q | u32", "U"];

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

/// The instance of a generic type for an `ext` type is one of its own, whose functions call the impls of that type, while
/// its fields have the types of the values.
#[test]
fn instances_for_ext_types_keep_their_arguments() {
    let (p, t) = mono(
        "struct Celsius(f64 x)\next Celsius as Kelvin\nstruct Of[T](T x)\n\
         u8 main() { a := Of(Celsius(1.0)); b := Of(Kelvin(1.0)); 0 }",
    );
    let fields = |name: &str| {
        let (_, sig) = t.structs.iter().find(|(d, _)| p.def(**d).name == name).expect("the instance");
        sig.fields.iter().map(|f| t.types.kind(f.ty).clone()).collect::<Vec<_>>()
    };
    assert_eq!(fields("Of[Celsius]"), fields("Of[Kelvin]"));
}

/// If monomorphization cannot confirm an impl that the type checker relied on, the user gets an error at the call that names
/// type and trait: neither a wrong function nor a crash. No program is known that leads there, so the test changes the
/// impls in between.
#[test]
fn an_undecided_impl_is_an_error_at_the_call() {
    let src = "trait Tag { u32 .tag() }\nstruct G[T](T x)\nimpl Tag for G[T: Copy] { u32 .tag() { 1 } }\n\
               impl Tag for u8 { u32 .tag() { 2 } }\nu8 main() { g := G(5u16); discard g.tag(); 0 }";
    type Change = fn(&mut Vec<crate::datastructures::types::generics::TraitImpl>);
    let unmet: Change = |impls| {
        let tag = impls[0].trait_;
        impls.iter_mut().filter(|i| i.trait_ == tag).for_each(|i| {
            i.generics.params.iter_mut().for_each(|p| p.bounds.push(tag));
        });
    };
    let twice: Change = |impls| impls.push(impls[0].clone());
    let none: Change = |impls| impls.clear();
    for (change, why) in [(unmet, "the bounds of the impl for it do not hold"), (twice, "two impls for it fit"), (none, "it has no impl")] {
        let mut diags = Diags::default();
        let mut program = load_source(src, &mut diags);
        let mut typed = check_program(&program, &mut diags);
        assert!(!diags.has_errors(), "{:#?}", diags.list);
        let tag = program.defs.iter().find(|(_, d)| d.name == "Tag").map(|(id, _)| id).expect("the trait");
        typed.generic.impls.retain(|i| i.trait_ == tag);
        change(&mut typed.generic.impls);
        let (_, errors) = super::run(&mut program, typed, crate::datastructures::library::LibraryFns::Reached);
        let [e] = &errors[..] else { panic!("one error expected: {errors:#?}") };
        assert_eq!(e.msg, "cannot decide which `tag` of the trait `Tag` to call for the type `G[u16]`");
        assert!(src[e.span.lo..e.span.hi].starts_with("g.tag()"), "{e:#?}");
        assert!(format!("{e:?}").contains(why), "{e:#?}");
    }
}

/// For `ext P as C`, `C` uses the function of `P`. An error union with `Self` in it has other members for `C`, and only the
/// error of the function itself is converted: a union anywhere else in the signature is an error, however deep it is hidden.
#[test]
fn an_inherited_function_with_a_union_hidden_in_its_signature_is_an_error() {
    let hiding = [
        "Result[u32, [Self] | u32]",
        "(Result[u32, [Self] | u32], u8)",
        "[Result[u32, [Self] | u32]; 2]",
        "[Result[u32, [Self] | u32]]",
        "[?Result[u32, [Self] | u32]]",
        "*Result[u32, [Self] | u32]",
        "&Result[u32, [Self] | u32]",
        "&mut Result[u32, [Self] | u32]",
        "[]Result[u32, [Self] | u32]",
        "[]mut Result[u32, [Self] | u32]",
        "#Result[u32, [Self] | u32]",
        "&sync Result[u32, [Self] | u32]",
        "fn u32 () ![Self] | u32",
        "fn u32 (Result[u32, [Self] | u32])",
        "Box[Result[u32, [Self] | u32]]",
        "Box[Box[Result[u32, [Self] | u32]]]",
        "Two[u8, [Result[u32, [Self] | u32]]]",
        "Fielded[Self]",
        "Deep[Self]",
        "Pay[Self]",
        "FnField[Self]",
        "Named[Self]",
        "Future[Result[u32, [Self] | u32]]",
        // the same type for `C`, but the union is in the second one only
        "(Half[Self, C], Half[C, Self])",
    ];
    let harmless = [
        "Self",
        "Box[Self]",
        "Result[Self, u32]",
        "Rec[Self]",
        "Two[Self, Result[u8, u32 | [char]]]",
        "fn Self (Self)",
        "(Half[Self, C], Half[Self, C])",
    ];
    let refused = ["`C` cannot use the function `m` of `P`"];
    for place in Place::ALL {
        for ty in hiding {
            // `Result[T, E] f()` is `T f() !E`: the union is the error type of the function, which is converted
            let converted = matches!(place, Place::Return) && ty == hiding[0];
            let expected: &[&str] = if converted { &[] } else { &refused };
            if !place.is_illegal(ty) {
                assert_eq!(inherited_errors(ty, place), expected, "{place:?} {ty}");
            }
        }
        for ty in harmless {
            if !place.is_illegal(ty) {
                assert_eq!(inherited_errors(ty, place), [""; 0], "{place:?} {ty}");
            }
        }
    }
}

/// Where the signature of a trait function has a type.
#[derive(Debug, Clone, Copy)]
enum Place {
    Param,
    Return,
    /// `u0 f() !T`
    Error,
    /// `u0 f() !T | u8`
    ErrorMember,
    /// the parameter is a generic struct with the type in a field
    Field,
}

impl Place {
    const ALL: [Place; 5] = [Place::Param, Place::Return, Place::Error, Place::ErrorMember, Place::Field];

    /// Whether the language does not allow the type `ty` here: an error holds no links, and `Self` alone is no member of a
    /// union. A `Future` must be consumed.
    fn is_illegal(self, ty: &str) -> bool {
        match self {
            Place::Param | Place::Return => false,
            Place::Error => ty.starts_with(['&']) || ty.starts_with("[]") || ty.starts_with("Future"),
            Place::ErrorMember => Place::Error.is_illegal(ty) || ty == "Self",
            Place::Field => ty.starts_with("Future"),
        }
    }

    /// The trait function `m` with the type `ty` here, without its body.
    fn signature(self, ty: &str) -> String {
        match self {
            Place::Param => format!("u0 .m({ty} a)"),
            Place::Return => format!("{ty} .m()"),
            Place::Error => format!("u0 .m() !{ty}"),
            Place::ErrorMember => format!("u0 .m() !{ty} | u8"),
            Place::Field => "u0 .m(Hold[Self] a)".into(),
        }
    }
}

/// The errors of a program that calls the function `m` of `P` for `ext P as C`, too, where the signature of `m` has the
/// type `ty` (with `Self`) at `place`.
fn inherited_errors(ty: &str, place: Place) -> Vec<String> {
    let of_t = ty.replace("Self", "T");
    let sig = place.signature(ty);
    let (arg, call) = match place {
        Place::Param => (of_t.as_str(), "if some(v) = a { x.m(v) }"),
        Place::Field => ("Hold[T]", "if some(v) = a { x.m(v) }"),
        Place::Return if ty.starts_with("Result") => ("u8", "discard x.m() catch { loop {} }"),
        Place::Return => ("u8", "discard x.m()"),
        Place::Error | Place::ErrorMember => ("u8", "x.m() catch {}"),
    };
    let src = format!(
        "use std.thread\n\
         struct P(u32 n)\n\
         ext P as C\n\
         struct Box[T](?T x)\n\
         struct Two[A, D](?A a, ?D d)\n\
         struct Fielded[T: Affine](?Result[u32, [T] | u32] x)\n\
         struct Half[A: Affine, D: Affine](?*A a, Fielded[D] d)\n\
         struct Deep[T: Affine](?Fielded[T] x)\n\
         enum Pay[T: Affine](No, Yes(Result[u32, [T] | u32]))\n\
         struct FnField[T: Affine](?fn u32 () ![T] | u32 f)\n\
         ext Fielded[T] as Named[T: Affine]\n\
         struct Rec[T: Affine](?*mut Rec[T] next, ?T x)\n\
         {hold}\n\
         trait M: Affine {{ {sig} }}\n\
         impl M for P {{ {own} {{ loop {{}} }} }}\n\
         u0 go[T: M](T x, ?{arg} a) {{ {call} }}\n\
         u8 main() {{ go(P(1), none)\n go(P(1) as C, none)\n 0 }}\n",
        hold = if matches!(place, Place::Field) { format!("struct Hold[T: Affine](?{of_t} x)") } else { String::new() },
        own = sig.replace("Self", "P"),
    );
    let mut diags = Diags::default();
    let mut program = load_source(&src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{place:?} {ty}: {:#?}", diags.list);
    let (_, errors) = super::run(&mut program, typed, crate::datastructures::library::LibraryFns::Reached);
    errors.into_iter().map(|e| e.msg).collect()
}
