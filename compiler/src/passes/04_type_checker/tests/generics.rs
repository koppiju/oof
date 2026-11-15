//! Generic structs, enums, functions and impls: type parameters, type arguments, inference, bounds.

use super::*;

const PAIR: &str = "struct Pair[A, B](A first, B second)\n";

/// The type arguments of the first call of a function named `name` in `main`.
fn call_ty_args(t: &Typed, name: &str, program_src: &str) -> Vec<String> {
    let _ = program_src;
    let b = main_body(t);
    b.exprs
        .iter()
        .find_map(|e| match &e.kind {
            ExprKind::Call { ty_args, .. } if !ty_args.is_empty() => Some(ty_args.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no generic call of {name}"))
        .iter()
        .map(|ty| ty_name(t, *ty))
        .collect()
}

#[test]
fn generic_structs_and_type_arguments() {
    let t = ok(&format!("{PAIR}u8 main() {{ Pair[u8, bool] p = Pair(1, true); q := Pair(2u16, 'c'); x := p.first; 0 }}"));
    assert_eq!(local_ty(&t, "x"), "u8");
    err(&format!("{PAIR}u8 main() {{ Pair[u8] p = Pair(1, true); 0 }}"), "`Pair` takes 2 type arguments but 1 given");
    err("struct S(i32 x)\nu8 main() { S[i32] s = S(1); 0 }", "`S` does not take type arguments");
    err(&format!("{PAIR}u8 main() {{ Pair[u8, bool] p = Pair(true, 1); 0 }}"), "mismatched types");
}

#[test]
fn type_arguments_are_inferred_from_arguments_and_expected_type() {
    let src = "T id[T](T x) { x }\nu8 main() { u16 a = id(3); b := id(true); 0 }";
    let t = ok(src);
    assert_eq!(call_ty_args(&t, "id", src), vec!["u16"]);
    assert_eq!(local_ty(&t, "b"), "bool");
    // only the expected type determines `T`
    ok("struct Box[T](?T v)\nimpl[T] Box[T] { Self empty() { Box(none) } }\nu8 main() { Box[i32] b = Box::empty(); 0 }");
    err(
        "struct Box[T](?T v)\nimpl[T] Box[T] { Self empty() { Box(none) } }\nu8 main() { b := Box::empty(); 0 }",
        "cannot infer the type argument `T` of `Box::empty`",
    );
}

#[test]
fn explicit_type_arguments() {
    let src = "T id[T](T x) { x }\nu8 main() { a := id::[u8](3); 0 }";
    let t = ok(src);
    assert_eq!(local_ty(&t, "a"), "u8");
    err("T id[T](T x) { x }\nu8 main() { a := id::[u8, bool](3); 0 }", "`id` takes 1 type argument but 2 given");
    err("T id[T](T x) { x }\nu8 main() { a := id::[u8](true); 0 }", "mismatched types");
    // a generic function as a value
    ok("T id[T](T x) { x }\nu8 main() { fn i32 (i32) f = id; g := id::[u8]; 0 }");
}

#[test]
fn generic_enums_and_patterns() {
    let t = ok(
        "enum Opt[T] { No, Yes(T) }\n\
         T get[T](Opt[T] o, T d) { match o { Opt::Yes(v) => v, Opt::No => d } }\n\
         u8 main() { a := get(Opt::Yes(3u8), 4); Opt[bool] n = Opt::No; b := get(n, true); 0 }",
    );
    assert_eq!(local_ty(&t, "a"), "u8");
    assert_eq!(local_ty(&t, "b"), "bool");
    err("enum Opt[T] { No, Yes(T) }\nu8 main() { n := Opt::No; 0 }", "cannot infer the type argument `T` of `Opt`");
}
