//! The storage that casts between raw pointers use as a value of another type.

use super::*;
use crate::datastructures::types::ty::TyId;

/// The reinterpretations of a program with the functions `code`: `T <- S` for "a link to a `T` may point to an `S`".
fn reinterpretations(code: &str) -> Vec<String> {
    let o = run(&format!(
        "extern \"C\" {{ #mut u8 malloc(usize n)\n #mut u8 keep(#mut u8 p)\n @noescape u0 look(#u8 p)\n \
         @noescape #mut u8 opened()\n u0 set(#mut u8 h, #A p)\n \
         u0 set_number(#mut u8 h, usize p)\n @noescape #B get(#mut u8 h)\n @noescape usize get_number(#mut u8 h)\n \
         @noescape u0 get_at(#mut u8 h, #mut #B out)\n \
         @noescape #B find(#A a)\n @noescape u0 split(#A a, #mut #B end)\n u0 place(#A a, #mut usize end)\n \
         u0 fill(#A a, #mut u8 end)\n @noescape u0 fill_only(#A a, #mut u8 end)\n \
         u0 put(#A a, #mut usize end)\n u0 put_any(#A a, #mut u8 end)\n \
         usize number(#A a) }}\n\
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
        "mut p := 0usize as #B\n unsafe split(&a as #A, &mut p as #mut #B)",
        "mut n := 0usize\n unsafe place(&a as #A, &mut n as #mut usize)\n p := n as #B",
        "mut n := 0usize\n unsafe put(&a as #A, &mut n as #mut usize)\n p := n as #B",
        "mut n := 0usize\n unsafe fill(&a as #A, &mut n as #mut usize as #mut u8)\n p := n as #B",
        "unsafe split(&a as #A, opened() as #mut #B)\n p := unsafe *(opened() as ##B)",
        "mut p := 0usize as #B\n unsafe put_any(&a as #A, &mut p as #mut #B as #mut u8)",
        "f := [number]\n p := unsafe f[a.v as usize](&a as #A) as #B",
        "f := [put]\n mut n := 0usize\n unsafe f[a.v as usize](&a as #A, &mut n as #mut usize)\n p := n as #B",
        "zero := 0usize as #A\n p := (zero + (&a as #A - zero)) as #B",
        // kept by one function, handed out by another that keeps nothing itself
        "h := unsafe opened()\n unsafe set(h, &a as #A)\n p := unsafe get(h)",
        "h := unsafe opened()\n unsafe set(h, &a as #A)\n p := unsafe get_number(h) as #B",
        "h := unsafe opened()\n unsafe set(h, &a as #A)\n mut p := 0usize as #B\n unsafe get_at(h, &mut p as #mut #B)",
        "h := unsafe opened()\n unsafe set(h, &a as #A)\n p := unsafe *(h as ##B)",
        "h := unsafe opened()\n unsafe set(h, &a as #A)\n p := unsafe *(h as #usize) as #B",
        "h := unsafe opened()\n unsafe set_number(h, &a as #A as usize)\n p := unsafe get(h)",
    ] {
        assert!(linked(code).contains(&"B <- A".to_string()), "{code}: {:?}", linked(code));
    }
}

/// A `@noescape` function leaves no address in a number, and none where its declaration names no place of one.
#[test]
fn storage_filled_by_noescape_functions_holds_no_address() {
    let code = "mut n := 0usize\n unsafe fill_only(&a as #A, &mut n as #mut usize as #mut u8)\n p := n as #B";
    assert_eq!(linked(code), Vec::<String>::new());
    let code = "mut p := 0usize as #B\n unsafe fill_only(&a as #A, &mut p as #mut #B as #mut u8)";
    assert_eq!(linked(code), Vec::<String>::new());
}

/// Storage of a number that is used as a place of a pointer holds an address afterwards: written by the program, or by
/// a foreign function that names such a place in its declaration.
#[test]
fn a_pointer_stored_in_a_number_is_read_from_it() {
    for code in [
        "mut n := 0usize\n q := &mut n as #mut usize as #mut #A\n unsafe { *q = &a as #A }\n p := n as #B",
        "mut n := 0usize\n unsafe split(&a as #A, &mut n as #mut usize as #mut #B)\n p := n as #B",
        "mut r := 0usize as #B\n q := &mut r as #mut #B as #mut usize\n unsafe { *q = &a as #A as usize }\n p := r",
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

/// The declaration of a generic type is no storage of the program: that it may hold anything relates no two types.
#[test]
fn a_generic_type_with_reinterpreted_contents_relates_no_other_types() {
    let o = run("struct Cell[T](i64 n, T x)\nstruct Other(u16 a)\nstruct Third(u32 b)\n\
         u8 main() { n := 1i64\n p := &n as #i64 as #u64\n l := unsafe &*p\n c := Cell(2i64, 3u8)\n o := Other(4)\n \
         t := Third(5)\n (*l + c.n as u64 + o.a as u64 + t.b as u64) as u8 }");
    let tcx = TyCx::new(&o.program, &o.typed);
    let rel = TypeRel::of_program(&tcx, &o.mir.bodies);
    let find = |name: &str| (0..o.typed.types.len()).map(|i| TyId(i as u32)).find(|t| tcx.ty_str(*t) == name).unwrap();
    let unrelated = [find("Other"), find("Third")];
    assert!(rel.share_reinterpreted(find("i64"), find("u64")));
    for t in unrelated {
        assert!(!rel.share_reinterpreted(find("u64"), t) && !rel.share_reinterpreted(unrelated[0], unrelated[1]));
    }
}

/// The types of the program with the functions `code` whose values in raw memory are not only used one by one.
fn uneven(code: &str) -> Vec<String> {
    let o = run(&format!(
        "use sal.heap\nuse std.mem\nextern \"C\" {{ @noescape u0 fill(#mut u8 p) }}\n\
         struct A(i64 v, ?&A next)\nstruct B(i64 v)\nstruct Held(*i64 o, ?&A a)\nstruct M(i64 v, Held held)\nu8 main() {{ p := unsafe heap::alloc[A](2)!!\n {code}\n \
         unsafe heap::dealloc(p)\n 0 }}"
    ));
    let tcx = TyCx::new(&o.program, &o.typed);
    let rel = TypeRel::of_program(&tcx, &o.mir.bodies);
    rel.reinterpreted().uneven().iter().map(|t| tcx.ty_str(*t)).collect()
}

#[test]
fn a_block_whose_values_are_used_one_by_one_is_even() {
    for code in [
        "unsafe *(p + 1) = A(1, none)",
        "unsafe *(p + 1) = A(1, some(unsafe &*(p + 0)))\n l := unsafe &*(p + 1)\n discard l.v",
        "unsafe mem::put(p + 1, A(1, none))\n x := unsafe mem::take(p + 1)\n discard x.v",
        "unsafe *(p + 1) = A(1, none)\n x := unsafe *(p + 1)\n discard x.v",
        "n := unsafe &(*(p + 1)).v\n discard *n",
    ] {
        assert_eq!(uneven(code), Vec::<String>::new(), "{code}");
    }
}

#[test]
fn a_block_used_as_other_storage_is_uneven() {
    for code in [
        "b := p as #mut A as #mut B + 1\n l := unsafe &*b\n discard l.v",
        "b := p as #mut A as #mut B + 1\n unsafe *b = B(1)",
        "unsafe fill(p as #mut A as #mut u8)",
    ] {
        assert_eq!(uneven(code), ["A"], "{code}");
    }
}

/// Moving a part out of a place leaves the links of the part there, so the block is not searched for its own links.
#[test]
fn a_block_whose_values_lose_a_part_with_links_is_uneven() {
    let code = |taken: &str| {
        format!(
            "m := unsafe heap::alloc[M](1)!!\n unsafe mem::put(m as #mut M, M(1, Held(new 1i64, none)))\n \
             x := unsafe (*(m + 0)){taken}\n discard x\n unsafe heap::dealloc(m)"
        )
    };
    assert_eq!(uneven(&code(".held")), ["M"]);
    assert_eq!(uneven(&code("")), Vec::<String>::new());
    assert_eq!(uneven(&code(".held.o")), Vec::<String>::new());
}
