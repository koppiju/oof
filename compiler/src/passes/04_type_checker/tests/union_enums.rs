//! Union enums (D234, `docs/language-reference/src/items/enums.md#union-enums`): `enum X = A | B` declares a nominal
//! enum with the variants of its members; members convert into it, it does not convert back.

use super::*;
use crate::datastructures::types::ty::EnumSetTy;

/// Enums used by several tests: `NumErr` is the union of two of them, `Twice` shares a variant name with `ParseErr`,
/// `Pos` has payloads.
const ENUMS: &str = "@copy enum ParseErr(Empty, BadDigit)\n\
                     @copy enum RangeErr(TooBig, TooSmall)\n\
                     @copy enum Twice(Empty)\n\
                     @copy enum Pos(At(u32 line), Nowhere)\n\
                     enum NumErr = ParseErr | RangeErr\n";

fn with_enums(rest: &str) -> String {
    format!("{ENUMS}{rest}")
}

/// Whether the local `name` of `main` has a union enum as its type.
fn has_union_ty(t: &Typed, name: &str) -> bool {
    let l = main_body(t).locals.iter().find(|l| l.name == name).expect("local");
    matches!(t.types.kind(l.ty), TyKind::EnumSet(EnumSetTy { nominal: Some(_), .. }))
}

#[test]
fn a_union_enum_names_its_variants_like_an_enum() {
    let t = ok(&with_enums(
        "[]char describe(NumErr e) {\n match e {\n Empty => \"empty\",\n BadDigit => \"digit\",\n \
         NumErr::TooBig => \"big\",\n RangeErr::TooSmall => \"small\",\n }\n}\n\
         u8 main() {\n a := NumErr::TooBig\n NumErr b = Empty\n 0\n}",
    ));
    assert!(has_union_ty(&t, "a"));
    assert!(has_union_ty(&t, "b"));
    assert!(has_coercion(&t, Coercion::EnumToSet));
}

#[test]
fn variants_of_the_same_name_are_written_through_their_members() {
    // `ParseErr` and `Twice` both declare `Empty`: allowed, but only the qualified forms name it
    let both = "enum Both = ParseErr | Twice\n\
                u32 f(u1 c) !Both {\n if c { oof::Twice::Empty }\n oof::BadDigit\n}\n\
                u8 g(Both b) { match b { ParseErr::Empty => 0, Twice::Empty => 1, BadDigit => 2 } }\n";
    ok(&with_enums(&format!("{both}u8 main() {{ Both b = Twice::Empty; Both c = BadDigit; 0 }}")));
    let ambiguous = "`Empty` is ambiguous: write one of `ParseErr::Empty`, `Twice::Empty`";
    err_labeled(
        &with_enums(&format!("{both}u8 h(Both b) {{ match b {{ Empty => 0, _ => 1 }} }}\nu8 main() {{ 0 }}")),
        ambiguous,
        &["`ParseErr::Empty` is declared here", "`Twice::Empty` is declared here"],
    );
    err(&with_enums(&format!("{both}u8 main() {{ Both b = Empty; 0 }}")), ambiguous);
    err(&with_enums(&format!("{both}u8 main() {{ b := Both::Empty; 0 }}")), "`Both::Empty` is ambiguous");
    err(&with_enums(&format!("{both}u32 k() !Both {{ oof::Empty }}\nu8 main() {{ 0 }}")), "`oof::Empty` is ambiguous");
}

#[test]
fn members_must_be_enums_without_type_parameters() {
    err(&with_enums("@copy struct S(u8 x)\nenum X = S | ParseErr\nu8 main() { 0 }"), "`|` combines enums");
    let generic = with_enums("@copy enum G[T](V(T))\nenum X = G[u8] | ParseErr\nu8 main() { 0 }");
    err(&generic, "cannot be an operand of `|` yet");
    err(&with_enums("enum X = Y | ParseErr\nenum Y = X | RangeErr\nu8 main() { 0 }"), "is its own member");
}

#[test]
fn members_convert_into_the_union_enum_in_every_position() {
    ok(&with_enums(
        "u32 digit() !ParseErr { oof::BadDigit }\n\
         u32 parse(u1 big) !NumErr {\n if big { oof::TooBig }\n RangeErr r = RangeErr::TooSmall\n \
         if !big { oof r }\n digit()!\n}\n\
         NumErr pass(NumErr e) { e }\n NumErr give() { RangeErr::TooBig }\n\
         u8 main() {\n NumErr a = ParseErr::Empty\n NumErr b = pass(RangeErr::TooSmall)\n \
         fn u32 () !NumErr f = digit\n r := digit()\n Result[u32, NumErr] s = r\n \
         u1 same = a == ParseErr::Empty\n 0\n}",
    ));
}

#[test]
fn a_union_enum_does_not_convert_into_its_members_or_other_unions() {
    err(&with_enums("u8 main() { NumErr n = RangeErr::TooBig; RangeErr r = n; 0 }"), "never into one of its members");
    err(
        &with_enums("enum Other = ParseErr | RangeErr\nu8 main() { NumErr n = RangeErr::TooBig; Other o = n; 0 }"),
        "mismatched types: expected `Other`, found `NumErr`",
    );
    err(&with_enums("u32 f() !NumErr { 0 }\nu32 g() !ParseErr { f()! }\nu8 main() { 0 }"), "NumErr");
    // into the enum set types with all its variants
    ok(&with_enums("u8 main() { NumErr n = RangeErr::TooBig; ParseErr | RangeErr | Twice s = n; 0 }"));
}

#[test]
fn nested_union_enums_are_flattened() {
    let t = ok(&with_enums(
        "@copy enum Late(Timeout)\nenum AppErr = NumErr | Late\n\
         u8 main() {\n NumErr n = TooBig\n AppErr a = n\n AppErr b = Timeout\n AppErr c = BadDigit\n \
         u8 x = match c { Empty => 0, BadDigit => 1, TooBig => 0, TooSmall => 0, Timeout => 0 }\n 0\n}",
    ));
    assert!(has_union_ty(&t, "a"));
    assert!(has_coercion(&t, Coercion::SetWiden));
}

#[test]
fn matches_on_a_union_enum_cover_all_its_variants() {
    err(
        &with_enums("u1 f(NumErr e) { match e { Empty => 0, BadDigit => 0, TooBig => 1 } }\nu8 main() { 0 }"),
        "`RangeErr::TooSmall` not covered",
    );
    err(&with_enums("u8 main() { NumErr n = NumErr::Huge; 0 }"), "the enum `NumErr` has no variant `Huge`");
}

#[test]
fn union_enums_hold_the_payloads_of_their_members() {
    ok(&with_enums(
        "enum Located = NumErr | Pos\n\
         u32 line(Located l) { match l { At(n) => n, Nowhere => 0, _ => 1 } }\n\
         u32 f() !Located { oof Located::At(3) }\n\
         u8 main() {\n Located l = Pos::At(7)\n Located m = Located::At(2)\n Located e = TooBig\n 0\n}",
    ));
}

#[test]
fn union_enums_take_no_attributes_and_no_methods_yet() {
    err(&with_enums("@impl(Fmt)\nenum X = ParseErr | RangeErr\nu8 main() { 0 }"), "cannot be written on union enums");
    err(&with_enums("impl NumErr {\n u8 code(NumErr self) { 0 }\n}\nu8 main() { 0 }"), "cannot have methods yet");
}

/// The warning of a deprecated set alias, if `src` has one.
fn set_alias_warning(src: &str) -> Option<Diag> {
    let (_, diags) = check(src);
    let deprecated = |d: &&Diag| d.severity == Severity::Warning && d.msg.contains("named enum set is deprecated");
    diags.list.iter().find(deprecated).cloned()
}

#[test]
fn set_aliases_are_deprecated_with_a_fix_to_a_union_enum() {
    let src = "@copy enum A(One)\n@copy enum B(Two)\npub use A | B as U\nu8 main() { U u = A::One; 0 }";
    let d = set_alias_warning(src).expect("a deprecation warning");
    assert!(d.msg.contains("declare `U` as the union enum `enum U = A | B`"), "{d:?}");
    assert_eq!(d.fixed(src), "@copy enum A(One)\n@copy enum B(Two)\npub enum U = A | B\nu8 main() { U u = A::One; 0 }");
    assert!(check(&d.fixed(src)).1.errors().next().is_none());
    // members with variants of the same name too: the union enum writes them through their members
    assert!(set_alias_warning("@copy enum A(One)\n@copy enum B(One)\nuse A | B as U\nu8 main() { 0 }").is_some());
    // no union of enums
    assert!(set_alias_warning("@copy enum A(One)\nuse A as U\nuse [char] as Text\nu8 main() { 0 }").is_none());
}
