//! Enum set types (D228, `docs/language-reference/src/items/enums.md#enum-sets`): `A | B` and `A & B` over enums
//! without payloads, their aliases, widening, error types of functions, raising and matching through sets.

use super::*;
use crate::datastructures::types::def::DefKind;
use crate::datastructures::types::ty::EnumSetTy;
use crate::passes::resolver::Binding;

/// Enums used by several tests: `NumErr` is the union of two of them, `Twice` shares a variant name with `ParseErr`.
const ENUMS: &str = "@copy enum ParseErr(Empty, BadDigit)\n\
                     @copy enum RangeErr(TooBig, TooSmall)\n\
                     @copy enum Twice(Empty)\n\
                     use ParseErr | RangeErr as NumErr\n";

fn with_enums(rest: &str) -> String {
    format!("{ENUMS}{rest}")
}

/// The type of the local `name` of `main`, as the compiler displays it.
fn shown_ty(t: &Typed, name: &str) -> String {
    let l = main_body(t).locals.iter().find(|l| l.name == name).expect("local");
    let program_names = |d: DefId| format!("#{}", d.0);
    crate::datastructures::types::display::render_ty(l.ty, &mut |ty| t.types.kind(ty).clone(), &program_names)
}

#[test]
fn union_and_intersection_are_computed_by_contents() {
    let t = ok(&with_enums(
        "u8 main() {\n ParseErr | ParseErr a = ParseErr::Empty\n (NumErr | Twice) & RangeErr b = RangeErr::TooBig\n \
         NumErr & (RangeErr | Twice) c = RangeErr::TooBig\n NumErr | Twice d = Twice::Empty\n 0\n}",
    ));
    // a set of one enum is the enum itself
    assert_eq!(local_ty(&t, "a"), "enum");
    assert_eq!(local_ty(&t, "b"), "enum");
    assert_eq!(local_ty(&t, "c"), "enum");
    assert_eq!(shown_ty(&t, "d").matches('|').count(), 2);
    assert!(has_coercion(&t, Coercion::EnumToSet));
}

#[test]
fn set_operands_must_be_enums_without_payloads() {
    err(&with_enums("u8 main() { ParseErr & Twice x = ParseErr::Empty; 0 }"), "has no values");
    err_labeled(
        &with_enums("u8 main() { RangeErr & Twice x = RangeErr::TooBig; 0 }"),
        "`RangeErr & Twice` has no values",
        &["the variants of `RangeErr`", "the variants of `Twice`"],
    );
    err(&with_enums("@copy struct S(u8 x)\nu8 main() { S | ParseErr x = ParseErr::Empty; 0 }"), "`|` combines enums");
    // an enum with payloads makes a set that holds values; a linear one is not supported yet
    ok(&with_enums("@copy enum P(A(u8), B)\nu8 main() { P | ParseErr x = ParseErr::Empty; 0 }"));
    err(
        &with_enums("@linear enum L(A(u8))\nu8 main() { L | ParseErr x = ParseErr::Empty; 0 }"),
        "the linear enum `L` cannot be an operand of `|` yet",
    );
    err(&with_enums("@copy enum G[T](A, B)\nu8 main() { G[u8] | ParseErr x = ParseErr::Empty; 0 }"), "generic enum");
    err(&with_enums("u8 main() { all | ParseErr x = ParseErr::Empty; 0 }"), "`all` cannot be an operand of `|`");
}

#[test]
fn values_widen_to_supersets_only() {
    let t = ok(&with_enums(
        "u8 main() {\n NumErr n = RangeErr::TooBig\n RangeErr r = RangeErr::TooSmall\n NumErr m = r\n \
         NumErr | Twice w = n\n u1 same = n == m\n u1 other = r == Twice::Empty\n 0\n}",
    ));
    assert!(has_coercion(&t, Coercion::EnumToSet));
    assert!(has_coercion(&t, Coercion::SetWiden));
    err(&with_enums("u8 main() { NumErr n = RangeErr::TooBig; RangeErr r = n; 0 }"), "mismatched types");
    err(&with_enums("u8 main() { NumErr n = Twice::Empty; 0 }"), "mismatched types");
}

#[test]
fn enums_and_sets_as_error_types() {
    ok(&with_enums(
        "u32 digit(char c) !ParseErr { if c < '0' { oof::BadDigit }\n 1 }\n\
         u32 parse(char c) !NumErr { if c == 'x' { oof::TooBig }\n if c == 'y' { oof RangeErr::TooSmall }\n \
         digit(c)! }\n\
         u32 any(char c) !NumErr | Twice { parse(c)! + digit(c)! }\n\
         u8 main() {\n u32 a = parse('1') catch e { NumErr x = e; 0 }\n u32 b = digit('1') catch e { ParseErr p = e; 0 }\n 0\n}",
    ));
    err(
        &with_enums("u32 digit(char c) !ParseErr { 1 }\nu32 f() !RangeErr { digit('1')! }\nu8 main() { 0 }"),
        "`ParseErr` is not a subset of `RangeErr`",
    );
    err(&with_enums("u32 f() !RangeErr { oof::Empty }\nu8 main() { 0 }"), "`Empty` is not an error id of `RangeErr`");
    err(
        &with_enums("u32 f() !RangeErr { oof ParseErr::Empty }\nu8 main() { 0 }"),
        "`ParseErr` is not a subset of `RangeErr`",
    );
    // other error types are held as values (`tests/results.rs`)
    ok(&with_enums("@copy struct S(u8 x)\nu32 f() !S { 1 }\nu8 main() { 0 }"));
    ok(&with_enums("@copy enum P(A(u8))\nu32 f() !P { 1 }\nu8 main() { 0 }"));
}

#[test]
fn same_named_variants_are_written_through_their_enums() {
    // `Empty` is declared by `ParseErr` and `Twice`: both are members of the union
    let both = "u32 f() !ParseErr | Twice { oof::Empty }\nu8 main() { 0 }";
    err_labeled(
        &with_enums(both),
        "the error id `Empty` is ambiguous: write one of `oof::ParseErr::Empty`, `oof::Twice::Empty`",
        &["`ParseErr::Empty` is declared here", "`Twice::Empty` is declared here"],
    );
    ok(&with_enums("u32 f() !ParseErr | Twice { oof::Twice::Empty }\nu8 main() { 0 }"));
    ok(&with_enums("u32 f() !ParseErr | Twice { oof::BadDigit }\nu8 main() { 0 }"));
    // through an alias: unambiguous names only
    ok(&with_enums("u8 main() { NumErr e = NumErr::TooBig; 0 }"));
    err(
        &with_enums("use ParseErr | Twice as Both\nu8 main() { Both e = Both::Empty; 0 }"),
        "`Both::Empty` is ambiguous in the union `Both`",
    );
}

#[test]
fn matching_a_set_names_variants_through_their_enums() {
    ok(&with_enums(
        "u8 f(NumErr e) {\n match e {\n ParseErr::Empty | ParseErr::BadDigit => 1,\n NumErr::TooBig => 2,\n \
         RangeErr::TooSmall => 3,\n }\n}\nu8 main() { 0 }",
    ));
    err(
        &with_enums("u8 f(NumErr e) {\n match e {\n ParseErr::Empty => 1,\n RangeErr::TooBig => 2,\n }\n}\nu8 main() { 0 }"),
        "`ParseErr::BadDigit` not covered",
    );
    err(
        &with_enums("u8 f(NumErr e) {\n match e {\n Twice::Empty => 1,\n _ => 2,\n }\n}\nu8 main() { 0 }"),
        "`Twice::Empty` is not a variant of `NumErr`",
    );
}

#[test]
fn error_types_widen_through_function_pointers_and_trait_impls() {
    ok(&with_enums(
        "u32 digit(char c) !ParseErr { 1 }\nu8 main() {\n fn u32 (char) !NumErr g = digit\n u32 x = g('1')!!\n 0\n}",
    ));
    err(
        &with_enums("u32 parse(char c) !NumErr { 1 }\nu8 main() { fn u32 (char) !ParseErr g = parse; 0 }"),
        "mismatched types",
    );
    ok(&with_enums(
        "trait Parse { u32 .get() !NumErr }\n@copy struct A(u32 v)\n\
         impl Parse for A { u32 .get() !RangeErr { oof::TooBig } }\nu8 main() { 0 }",
    ));
}

/// `errset` is sugar (D228): an enumeration declares a copy enum without payloads, a union a type alias; the name of
/// either stands for the set of its error ids, which mixes with enums in set types.
#[test]
fn error_sets_are_enums_and_set_aliases() {
    let src = "errset IoErr ( NOT_FOUND, DENIED )\nerrset Other ( X )\nerrset AppErr = IoErr | Other\n\
               @copy enum Twice(Empty)\nu32 f() !AppErr | Twice { oof::DENIED }\n\
               u8 main() { IoErr e = IoErr::DENIED; AppErr a = e; AppErr | Twice b = Twice::Empty; 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let t = check_program(&program, &mut diags);
    assert!(diags.errors().next().is_none(), "{:?}", diags.list);
    let lookup = |name: &str| match program.lookup(program.root, name) {
        Some(Binding::Def(d)) => d,
        _ => panic!("no {name}"),
    };
    let (io, app) = (lookup("IoErr"), lookup("AppErr"));
    assert_eq!(program.def(io).kind, DefKind::Enum);
    assert!(t.enums[&io].is_copy && !t.enums[&io].is_sum_type());
    assert!(program.children(io).iter().all(|id| program.is_error_id(*id)));
    assert_eq!(program.def(app).kind, DefKind::TypeAlias);
    // an error set's values are variant ids: its type is a set, not the enum
    assert!(matches!(t.types.kind(main_body(&t).locals[0].ty), TyKind::EnumSet(EnumSetTy::Union(s)) if s == &[io]));
}

/// Sets with an enum with payloads hold values (D228): variants are matched with their payloads, widening to a
/// larger set works between such sets, not from a set of variant ids.
#[test]
fn sets_of_enums_with_payloads_hold_values() {
    let src = format!("{ENUMS}@copy enum P(At(u32 n), End)\n@copy enum Q(Closed)\nuse P | Q as PQ\n");
    ok(&format!("{src}u8 f(PQ e) {{ match e {{ P::At(n) => 1, P::End => 2, Q::Closed => 3 }} }}\n\
                 u32 g(u32 x) !PQ {{ if x == 0 {{ oof::At(1) }}\n if x == 1 {{ oof::Closed }}\n x }}\n\
                 u8 main() {{ PQ a = P::At(3)\n PQ | RangeErr b = a\n 0 }}"));
    err(&format!("{src}u8 f(PQ e) {{ match e {{ P::At(n) => 1, Q::Closed => 3 }} }}\nu8 main() {{ 0 }}"), "`P::End` not covered");
    err(&format!("{src}u8 f(PQ e) {{ match e {{ RangeErr::TooBig => 1, _ => 2 }} }}\nu8 main() {{ 0 }}"), "is not a variant of `PQ`");
    err(&format!("{src}u8 main() {{ NumErr n = RangeErr::TooBig\n NumErr | P w = n\n 0 }}"), "mismatched types");
}
