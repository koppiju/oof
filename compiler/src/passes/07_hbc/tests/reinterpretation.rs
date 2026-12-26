//! The storage that casts between raw pointers use as a value of another type.

use super::*;
use crate::datastructures::types::ty::TyId;

/// The reinterpretations of a program with the functions `code`: `T <- S` for "a link to a `T` may point to an `S`".
fn reinterpretations(code: &str) -> Vec<String> {
    let o = run(&format!(
        "extern \"C\" {{ #mut u8 malloc(usize n)\n #mut u8 keep(#mut u8 p)\n @noescape u0 look(#u8 p)\n \
         @noescape #B find(#A a) }}\n\
         struct A(i64 v)\nstruct B(i64 v)\nstruct Pair(A first, i32 n)\n\
         struct ToA(&A l)\nstruct ToB(&B l)\nstruct Holds(#B p)\n\
         i64 read(&B b) {{ b.v }}\n{code}"
    ));
    let tcx = TyCx::new(&o.program, &o.typed);
    let rel = TypeRel::of_program(&tcx, &o.mir.bodies);
    let types = (0..o.typed.types.len()).map(|i| TyId(i as u32));
    types
        .flat_map(|t| rel.reinterpreted().origins(t).map(move |s| (t, s)))
        .map(|(t, s)| format!("{} <- {}", tcx.ty_str(t), tcx.ty_str(s)))
        .collect()
}

/// A program that makes a pointer `p` of a variable `a` of type `A` by `code` and a link of `p`.
fn linked(code: &str) -> Vec<String> {
    reinterpretations(&format!("i64 use_it() {{ mut a := A(1)\n {code}\n unsafe read(&*p) }}\nu8 main() {{ use_it() as u8 }}"))
}

#[test]
fn a_link_made_of_a_cast_pointer_points_into_the_storage_of_the_first_type() {
    for code in [
        "p := &a as #A as #B",
        "p := (&a as #A as #u8 as usize) as #B",
        "h := new Holds(&a as #A as #B)\n p := h.p",
        "mut [#B] ps := [&a as #A as #B]\n p := ps[0]",
        "p := unsafe keep(&mut a as #mut A as #mut u8) as #B",
        "p := unsafe find(&a as #A)",
        "zero := 0usize as #A\n p := (zero + (&a as #A - zero)) as #B",
    ] {
        assert!(linked(code).contains(&"B <- A".to_string()), "{code}: {:?}", linked(code));
    }
}

#[test]
fn memory_of_foreign_code_is_no_storage_of_another_type() {
    let used = "discard unsafe look(&a.v as #i64 as #u8)";
    assert_eq!(linked(&format!("{used}\n p := unsafe malloc(8) as #B")), Vec::<String>::new());
}

#[test]
fn a_cast_whose_result_makes_no_link_reinterprets_nothing() {
    let code = "u8 main() { a := A(1)\n b := B(2)\n unsafe look(&a as #A as #u8)\n p := &a as #A as #i64\n \
                (unsafe *p + read(&b)) as u8 }";
    assert_eq!(reinterpretations(code), Vec::<String>::new());
}

#[test]
fn a_value_at_the_start_of_the_storage_is_no_reinterpretation() {
    let code = "i64 first(&A a) { a.v }\nu8 main() { q := Pair(A(1), 2)\n p := &q as #Pair as #A\n \
                unsafe first(&*p) as u8 }";
    assert_eq!(reinterpretations(code), Vec::<String>::new());
}

#[test]
fn a_pointer_moved_in_steps_of_the_first_field_may_point_to_another_one() {
    let code = |second: &str| format!(
        "struct Two(ToA a, ToB b)\nu8 main() {{ a := A(1)\n b := B(2)\n s := Two(ToA(&a), ToB(&b))\n \
         p := &s as #Two as #ToA{second}\n l := unsafe &*p\n l.l.v as u8 }}"
    );
    let found = reinterpretations(&code(" + 1"));
    assert!(found.contains(&"ToA <- Two".to_string()) && found.contains(&"A <- B".to_string()), "{found:?}");
    assert_eq!(reinterpretations(&code("")), Vec::<String>::new());
}

#[test]
fn a_pointer_moved_from_element_to_element_reinterprets_nothing() {
    let code = "u8 main() { [A; 2] a = [A(1), A(2)]\n p := &a as #[A; 2] as #A + 1\n l := unsafe &*p\n l.v as u8 }";
    assert_eq!(reinterpretations(code), Vec::<String>::new());
}

#[test]
fn links_in_reinterpreted_storage_point_into_the_storage_of_either_type() {
    let code = "u8 main() { a := A(1)\n s := ToA(&a)\n p := &s as #ToA as #ToB\n unsafe read((*p).l) as u8 }";
    let found = reinterpretations(code);
    assert!(found.contains(&"B <- A".to_string()) && found.contains(&"A <- B".to_string()), "{found:?}");
}
