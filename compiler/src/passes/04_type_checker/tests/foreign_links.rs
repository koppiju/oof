//! Declarations that would let C code store a link (`datastructures/types/foreign_links.rs`,
//! `docs/language-reference/src/items/extern.md#links-behind-raw-pointers`).

use super::*;

/// The hints of the errors that the foreign function `declaration` gives.
fn hints(declaration: &str) -> Vec<String> {
    let (_, diags) = check(&with_main(declaration));
    diags.errors().flat_map(|d| d.hints()).map(|h| h.to_string()).collect()
}

fn with_main(declaration: &str) -> String {
    format!("struct Item(u32 id, ?&u8 at)\nextern \"C\" {{ {declaration} }}\nu8 main() {{ 0 }}")
}

#[test]
fn foreign_functions_cannot_be_given_a_place_for_a_link() {
    for (ty, instead) in [
        ("#mut &Item", "#mut #Item"),
        ("#mut &mut Item", "#mut #mut Item"),
        ("#mut ?&Item", "#mut #Item"),
        ("#mut ?&mut Item", "#mut #mut Item"),
        ("#mut &mut ?&Item", "#mut #mut #Item"),
        ("##mut &Item", "##mut #Item"),
        // through the types that are stored like C structs
        ("#mut [&Item; 2]", "#mut [#Item; 2]"),
        ("#mut (&Item, u8, ?&Item)", "#mut (#Item, u8, #Item)"),
        ("#mut [&Item]", "#mut [#Item]"),
        ("#mut *?&Item", "#mut *#Item"),
        ("#*mut &Item", "#*mut #Item"),
        ("#mut ?(?&Item)", "#mut ?#Item"),
        ("#mut ?(?(?&Item))", "#mut ?(?#Item)"),
        ("#mut Result[&Item, u8]", "#mut Result[#Item, u8]"),
        ("#&mut sync ?&Item", "#&mut sync #Item"),
        // through links and slices that C code can write behind
        ("#&mut ?&Item", "#&mut #Item"),
        ("#[]mut ?&Item", "#[]mut #Item"),
    ] {
        let message = format!("could store a link behind `{ty}`");
        err(&with_main(&format!("u0 f({ty} p)")), &message);
        err(&with_main(&format!("{ty} f()")), &message);
        let hints = hints(&format!("u0 f({ty} p)"));
        assert!(hints.iter().any(|h| h.contains(&format!("declare it as `{instead}`"))), "{ty}: {hints:?}");
        ok(&with_main(&format!("u0 f({instead} p)")));
    }
}

#[test]
fn the_hint_says_how_to_make_the_link() {
    for (ty, access) in [
        ("#mut &Item", "code: `&*p`"),
        ("#mut &mut Item", "code: `&mut *p`"),
        ("#mut ?&Item", "unless `p` is null: `some(&*p)`"),
        ("#mut ?&mut Item", "unless `p` is null: `some(&mut *p)`"),
    ] {
        let hints = hints(&format!("u0 f({ty} p)"));
        assert!(hints.iter().any(|h| h.contains(access)), "{ty}: {hints:?}");
    }
}

#[test]
fn slices_are_replaced_by_a_struct() {
    for (ty, place) in [("#mut []u8", "[]u8"), ("#mut ?[]u8", "?[]u8"), ("#mut [[]mut u8; 2]", "[]mut u8")] {
        err(&with_main(&format!("u0 f({ty} p)")), &format!("could store a slice behind `{ty}`"));
        let hints = hints(&format!("u0 f({ty} p)"));
        let expected = [format!("in place of `{place}`"), "`struct Span(#u8 data, usize len)`".to_string()];
        assert!(expected.iter().all(|e| hints[0].contains(e)), "{ty}: {hints:?}");
        assert_eq!(hints.len(), 1, "a slice cannot be exchanged as bytes: {hints:?}");
    }
}

#[test]
fn a_function_that_exchanges_links_takes_bytes() {
    let hints = hints("u0 qsort(#mut &u64 base, usize n, usize size, usize compare)");
    assert!(hints[1].contains("if `qsort` only exchanges the links") && hints[1].contains("`as #mut u8`"), "{hints:?}");
    ok("extern \"C\" { u0 qsort(#mut u8 base, usize n, usize size, usize compare) }\n\
        u8 main() {\n    x := 1u64\n    y := 2u64\n    mut l := [&x, &y]\n    \
        unsafe qsort(&mut l as #mut [&u64; 2] as #mut u8, 2, sizeof(&u64), 0)\n    0\n}");
}

#[test]
fn foreign_functions_may_read_links_and_change_what_is_not_counted() {
    for ty in
        ["#&Item", "#?&Item", "#[&Item]", "#[]u8", "#mut *Item", "#mut [u8]", "#mut u8", "#mut #&Item", "#(&Item, u8)"]
    {
        ok(&with_main(&format!("u0 f({ty} p)")));
    }
}

#[test]
fn links_beside_other_fields_are_an_obligation_of_the_program() {
    // `Item` has a link among its fields
    let types = "struct Holder[T](T value, u32 n)\nenum Slot(Used(&u8), Free)\nstruct List([&u8] items)\n\
                 struct Alone[T](T value)\n";
    for ty in
        ["#mut Item", "#mut Holder[?&u8]", "#mut Slot", "#mut List", "#mut [Item; 2]", "#mut ?Item", "#mut Alone[u8]"]
    {
        ok(&format!("{types}{}", with_main(&format!("u0 f({ty} p)"))));
    }
}

#[test]
fn a_struct_of_links_only_is_a_place_for_a_link() {
    let types = "struct Only(?&u8 at)\nstruct Two(&u8 a, []u8 b)\nstruct Outer(Only a, (Two, Two) b)\n\
                 struct Alone[T](T value)\nstruct Pair[A, B](A a, B b)\nstruct Behind[T](#mut Alone[T] at, u8 n)\n\
                 ext Only as Named\n";
    let src = |ty: &str| format!("{types}{}", with_main(&format!("u0 f({ty} p)")));
    for ty in [
        "#mut Only",
        "#mut Two",
        "#mut Outer",
        "#mut [Only; 2]",
        "#mut ?Only",
        "#mut Named",
        "#mut Alone[?&u8]",
        "#mut Alone[Alone[&u8]]",
        "#mut Pair[&u8, []u8]",
        "#Behind[&u8]",
    ] {
        err(&src(ty), &format!("behind `{ty}`, which nothing would count"));
    }
    for ty in ["#Only", "#own Only", "#mut Pair[&u8, u8]", "#Behind[u8]", "#mut Alone[*&u8]"] {
        ok(&src(ty));
    }
    err_labeled(&src("#mut Only"), "use a type with `#u8` in `at`", &["C code gets there through this"]);
}

#[test]
fn function_types_have_no_links_by_value() {
    let types =
        "struct Two(?&u8 at, u32 n)\nenum Slot(Used(&u8), Free)\nenum Bad(At(#mut ?&u8), Other)\next &u8 as Named\n";
    let src = |ty: &str| format!("{types}{}", with_main(&format!("u0 f(#{ty} p)")));
    for f in [
        "unsafe fn u0 (&u8)",
        "unsafe fn u0 (?&mut u8)",
        "unsafe fn u0 ([]u8)",
        "unsafe fn u0 ((u8, &u8))",
        "unsafe fn u0 ([&u8; 2])",
        "unsafe fn u0 (Two)",
        "unsafe fn u0 (Slot)",
        "unsafe fn u0 (Named)",
        "unsafe fn &u8 ()",
        "unsafe fn ?&u8 (u8)",
        "unsafe fn u32 (u8) !Bad",
    ] {
        err(&src(f), "which nothing would count");
    }
    for f in
        ["unsafe fn u0 (#u8)", "unsafe fn #u8 ()", "unsafe fn u0 (*Item)", "unsafe fn [&u8] ()", "fn i32 (#&u8, #&u8)"]
    {
        ok(&src(f));
    }
    let message = "a link in the `&u8` of `unsafe fn u0 (&u8)` could pass between the program and C code";
    err_labeled(&src("unsafe fn u0 (&u8)"), message, &["a `&u8` can pass between the program and C code through this"]);
    err(&src("unsafe fn u0 (&u8)"), "write `#u8` in the function type, and make the link from the pointer `p`");
    err(&src("unsafe fn u0 ([]u8)"), "write `#Span` in place of `[]u8`");
}

#[test]
fn types_with_endless_instances_are_searched_to_the_end() {
    let src = |types: &str, ty: &str| format!("{types}\n{}", with_main(&format!("u0 f({ty} p)")));
    ok(&src("struct Nest[T](T v, ?*Nest[[T]] next)", "#mut Nest[u8]"));
    ok(&src("struct Nest[T](T v, ?*Nest[[T]] a, ?*Nest[*T] b, ?*Nest[(T, T)] c)", "#mut Nest[u8]"));
    // the link comes only with the second instance
    err(&src("struct Nest[A, B](u8 n, #mut A at, ?*Nest[B, ?B] next)", "#Nest[u8, &u8]"), "could store a link");
    err(&src("struct Nest[T](u8 n, ?*Nest[&T] next, #mut T at)", "#Nest[u8]"), "could store a link");
}

#[test]
fn long_chains_of_types_need_no_stack() {
    let chain = |ty: &str| {
        let types: String = (0..3000).map(|i| format!("struct S{i}(u32 a, #mut S{} n)\n", i + 1)).collect();
        format!("{types}struct S3000({ty} at)\n{}", with_main("u0 f(#mut S0 p)"))
    };
    ok(&chain("u8"));
    err(&chain("#mut &u8"), "could store a link behind `#mut S0`");
    let in_place: String = (0..3000).map(|i| format!("struct S{i}(S{} n)\n", i + 1)).collect();
    err(&format!("{in_place}struct S3000(&u8 at)\n{}", with_main("u0 f(#mut S0 p)")), "could store a link");
}

#[test]
fn pointers_in_structs_lead_to_places_for_links() {
    let src = |ty: &str| {
        let types = "struct Out(u8 n, #mut ?&u8 at)\nstruct Outer(Out out)\nenum Place(In(&mut &u8), No)\n\
                     struct Tree(?*Tree left, ?*Tree right, u8 n)";
        format!("{types}\n{}", with_main(&format!("u0 f({ty} p)")))
    };
    let labels = ["C code can write a `?&u8` through this", "C code gets there through this"];
    err_labeled(&src("#Out"), "use a type with `#mut #u8` in `at`", &labels);
    err_labeled(&src("#Outer"), "could store a link behind `#Outer`", &["C code gets there through this"; 2]);
    err_labeled(&src("#Place"), "use a type with `&mut #u8` in `In`", &["C code gets there through this"]);
    ok(&src("#mut Tree"));
}

#[test]
fn an_owning_pointer_hands_the_memory_over() {
    // the program does not see what C code writes to memory it no longer has, but sees what it gets
    ok(&with_main("u0 release(#own ?&Item p)"));
    err(&with_main("#own ?&Item make(usize n)"), "could store a link behind `#own ?&Item`");
    err(&with_main("u0 release(#own #mut ?&Item p)"), "could store a link");
    err(&with_main("u0 on_release(#unsafe fn u0 (#own ?&Item) f)"), "C code could store a link");
}

#[test]
fn ext_types_are_looked_through() {
    let src = |ty: &str| format!("ext ?&u8 as Slot\next [Slot; 2] as Slots\n{}", with_main(&format!("u0 f({ty} p)")));
    err_labeled(&src("#mut Slot"), "declare it as `#mut #u8`", &["`Slot` stands for `?&u8`"]);
    let both = ["`Slot` stands for `?&u8`", "`Slots` stands for `[Slot; 2]`"];
    err_labeled(&src("#mut Slots"), "declare it as `#mut [#u8; 2]`", &both);
    ok(&src("#Slots"));
}

#[test]
fn function_types_in_declarations_follow_the_same_rule() {
    let message = "C code could store a link behind the `#mut ?&Item` of `unsafe fn u0 (#mut ?&Item)`";
    err(&with_main("u0 on_change(#unsafe fn u0 (#mut ?&Item) f)"), message);
    err(&with_main("u0 on_change(#unsafe fn u0 (#mut ?&Item) f)"), "write `#mut #Item` in the function type");
    err(&with_main("u0 on_change(#fn u0 (&mut ?&Item) f)"), "could pass between the program and C code");
    ok(&with_main("u0 on_change(#unsafe fn u0 (#mut #Item) f)"));
    ok(&with_main("u0 sort(#mut u8 base, usize n, #fn i32 (#&Item, #&Item) compare)"));
    let table = format!("struct Handler(unsafe fn u0 (#mut ?&u8) run)\n{}", with_main("u0 on_change(#Handler h)"));
    err_labeled(&table, "behind the `#mut ?&u8`", &["the function type is declared here"]);
}

#[test]
fn user_data_with_callbacks_is_declared_as_bytes() {
    let src = "struct Event(i32 code)\nstruct App(u32 n, fn u0 (&Event) on_event)\n\
               extern \"C\" { u0 set_user_data(#mut App app) }\nu8 main() { 0 }";
    err(src, "write `#Event` in the function type");
    err(
        src,
        "declare `#mut u8` instead: convert the pointer with `as #mut u8` for C code, and back with `as #mut App`",
    );
}
