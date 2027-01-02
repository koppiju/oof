//! Enums (`docs/language-reference/src/items/enums.md`): C-like enums and sum types — declarations, copy-ness, construction,
//! variant patterns and the exhaustiveness of `match` over them.

use super::*;
use crate::datastructures::ir::hir::Handler;
use crate::datastructures::types::copying::Copying;

const SHAPE: &str = "@copy enum Shape(Circle(f64), Rect(f64 w, f64 h), Empty)\n";
const ITEM: &str = "@affine struct Res(i32 id)\nenum Item(Single(Res), Boxed(*Res), Nothing)\n";

/// Whether the enum named `name` is a copy type.
fn enum_is_copy(t: &Typed, name: &str) -> bool {
    let e = t.enums.values().find(|e| e.variants.iter().any(|v| v.name == name)).expect("enum");
    !matches!(e.copying, Copying::Never(_))
}

#[test]
fn c_like_enums() {
    let t = ok(
        "@copy enum Color(Red, Green, Blue)\n@copy enum Http(Ok = 200, NotFound = 404)\n@copy enum Neg(A = -1, B)\nu8 main() {\n c := Color::Green\n u8 n = c as u8\n b := c == Color::Red\n u16 s = Http::NotFound as u16\n 0\n}\n",
    );
    let reprs: Vec<String> = t.enums.values().map(|e| ty_name(&t, e.repr)).collect();
    assert!(
        reprs.contains(&"u8".to_string()) && reprs.contains(&"u16".to_string()) && reprs.contains(&"i8".to_string())
    );
    err_labeled(
        "@copy enum Color(Red, Green)\nu8 main() { Color d = 2 as Color; 0 }",
        "hint: map the values with `match`: `match x { 0 => Color::Red, 1 => Color::Green, _ => .. }`",
        &["`Color` is declared here"],
    );
    err("@copy enum E(A = 1, B = 1)\nu8 main() { 0 }", "same discriminant");
    err("@copy enum Color(Red, Green)\nu8 main() { x := Color::Red < Color::Green; 0 }", "cannot be applied");
    // a C-like enum without `@copy` is a move type and may have a destructor
    ok("enum E(A, B)\nimpl E { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }");
    ok("@linear enum E(A, B)\nu8 main() { E::drop(E::A); 0 }");
    err("@copy enum E(A, B)\nimpl E { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }", "cannot have a destructor");
}

#[test]
fn sum_type_declarations() {
    let t = ok(&format!("{SHAPE}{ITEM}enum List(Cons(u32, ?*List), Nil)\nu8 main() {{ 0 }}"));
    let rect = t.enums.values().flat_map(|e| &e.variants).find(|v| v.name == "Rect").expect("Rect");
    assert_eq!(rect.field_names, ["w", "h"]);
    assert!(enum_is_copy(&t, "Circle"), "all payloads are copy types");
    assert!(!enum_is_copy(&t, "Single") && !enum_is_copy(&t, "Cons"), "payloads of move types");
    let t = ok("enum Log(Line(i32))\nimpl Log { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }");
    assert!(!enum_is_copy(&t, "Line"), "an enum with a destructor is a move type");

    err("@copy enum E(A(i32), B = 2)\nu8 main() { 0 }", "discriminants are only allowed on C-like enums");
    err("@copy enum E(A(pub i32 x))\nu8 main() { 0 }", "cannot be `pub`");
    err("@copy enum E(A(i32 x, i32 x))\nu8 main() { 0 }", "duplicate field name `x`");
    err("@copy enum E(A(u0))\nu8 main() { 0 }", "a payload cannot have type `u0`");
    err("@copy enum Bad(A(Bad), B)\nu8 main() { 0 }", "`Bad` contains itself");
    err("@copy struct S(E e)\n@copy enum E(A(S), B)\nu8 main() { 0 }", "contains itself");
    err(&format!("{SHAPE}@copy struct C(Item i)\n{ITEM}u8 main() {{ 0 }}"), "is not a copy type");
}

#[test]
fn construction() {
    let t = ok(&format!(
        "{SHAPE}u8 main() {{\n a := Shape::Circle(1.5)\n b := Shape::Rect(w: 2.0, h: 3.0)\n c := Shape::Rect(h: 1.0, w: 2.0)\n d := Shape::Empty\n 0\n}}"
    ));
    assert_eq!(local_ty(&t, "b"), "enum");
    let inits = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::VariantInit { .. })).count();
    assert_eq!(inits, 3);
    err(&format!("{SHAPE}u8 main() {{ a := Shape::Circle(1.0, 2.0); 0 }}"), "expected 1 argument, found 2");
    err(&format!("{SHAPE}u8 main() {{ a := Shape::Circle(r: 1.0); 0 }}"), "there is no parameter named `r`");
    err(&format!("{SHAPE}u8 main() {{ a := Shape::Circle(true); 0 }}"), "mismatched types");
    err(&format!("{SHAPE}u8 main() {{ a := Shape::Circle; 0 }}"), "the variant `Shape::Circle` has a payload");
    err(&format!("{SHAPE}u8 main() {{ a := Shape::Empty(); 0 }}"), "has no payload and cannot be called");
}

#[test]
fn sum_types_have_no_equality_or_conversion() {
    err(&format!("{SHAPE}u8 main() {{ x := Shape::Empty == Shape::Empty; 0 }}"), "cannot be applied");
    err(&format!("{SHAPE}u8 main() {{ x := Shape::Empty as u8; 0 }}"), "only C-like enums convert to integers");
}

#[test]
fn variant_patterns_bind_payloads() {
    // by value: copies and moves
    let t = ok(&format!(
        "{SHAPE}{ITEM}u8 main() {{\n s := Shape::Rect(1.0, 2.0)\n if Shape::Rect(w, _) = s {{ }}\n it := Item::Boxed(new Res(1))\n match it {{ Item::Boxed(b) => {{}}, _ => {{}} }}\n 0\n}}"
    ));
    assert_eq!(local_ty(&t, "w"), "f64");
    assert_eq!(local_ty(&t, "b"), "*struct");
    // through a link (D12): owners are bound as links, copies are copied, other move types are bound in place (D121)
    let t = ok(&format!(
        "{ITEM}u8 main() {{\n it := Item::Boxed(new Res(1))\n &Item r = &it\n match *r {{ Item::Boxed(b) => {{}}, _ => {{}} }}\n 0\n}}"
    ));
    assert_eq!(local_ty(&t, "b"), "&struct");
    let bodies = t.bodies.values().flat_map(|b| &b.pats);
    let link = BindingMode::Link { mutable: false, in_place: false };
    assert!(bodies.into_iter().any(|p| matches!(p.kind, PatKind::Binding { mode, .. } if mode == link)));
    let t = ok(&format!("{ITEM}i32 f(&Item r) {{ match *r {{ Item::Single(x) => x.id, _ => 0 }} }}\nu8 main() {{ 0 }}"));
    let in_place = BindingMode::Link { mutable: false, in_place: true };
    assert!(t.bodies.values().flat_map(|b| &b.pats).any(|p| matches!(p.kind, PatKind::Binding { mode, .. } if mode == in_place)));
}

/// D187: a `mut` binding of a copy payload matched through a mutable link is bound in place, so that assigning to
/// it changes the matched value; without `mut`, through a shared link, or matching by value it stays a copy.
#[test]
fn mut_copy_payloads_through_mutable_links_bind_in_place() {
    let in_place = BindingMode::Link { mutable: true, in_place: true };
    let modes = |src: &str| -> Vec<BindingMode> {
        let t = ok(&format!("{SHAPE}{src}\nu8 main() {{ 0 }}"));
        let pats = t.bodies.values().flat_map(|b| b.pats.clone()).collect::<Vec<_>>();
        pats.into_iter().filter_map(|p| if let PatKind::Binding { mode, .. } = p.kind { Some(mode) } else { None }).collect()
    };
    assert_eq!(modes("u0 f(&mut Shape s) { if Shape::Rect(mut w, _) = s { w = 1.0 } }"), [in_place]);
    assert_eq!(modes("u0 f(&mut ?i32 o) { if some(mut x) = o { x += 1 } }"), [in_place]);
    assert_eq!(modes("f64 f(&mut Shape s) { if Shape::Rect(w, _) = s { return w }\n 0.0 }"), [BindingMode::Value]);
    assert_eq!(modes("u0 f(&Shape s) { if Shape::Rect(mut w, _) = s { w = 1.0 } }"), [BindingMode::Value]);
    assert_eq!(modes("u0 f(Shape s) { if Shape::Rect(mut w, _) = s { w = 1.0 } }"), [BindingMode::Value]);
}

#[test]
fn variant_pattern_errors() {
    let f = |arms: &str| format!("{SHAPE}u8 f(Shape s) {{ match s {{ {arms} }} }}\nu8 main() {{ 0 }}");
    err(&f("Shape::Rect(w) => 1, _ => 0"), "has 2 payload fields, but the pattern has 1 sub-pattern");
    err(&f("Shape::Circle => 1, _ => 0"), "the variant `Shape::Circle` has a payload");
    err(&f("Shape::Empty() => 1, _ => 0"), "the variant `Shape::Empty` has no payload");
    err(&format!("@copy enum O(A(i32))\n{}", f("O::A(x) => 1, _ => 0")), "expected `Shape`, found a variant of `O`");
    err(&f("Shape::Circle(true) => 1, _ => 0"), "mismatched types");
}

/// D116: a bare name that is a variant of the scrutinee's enum matches that variant.
#[test]
fn bare_variant_names_in_patterns_match_the_variants() {
    let opt = "@copy enum Opt[T](Some(T x), None)\n@linear enum Other(None, Some(u32))\n";
    let f = |param: &str, arms: &str| format!("{opt}u32 f({param} o) {{ match o {{ {arms} }} }}\nu8 main() {{ 0 }}");
    let t = ok(&f("Opt[u32]", "Some(a) => a, None => 0"));
    assert!(t.bodies.values().any(|b| b.pats.iter().any(|p| matches!(p.kind, PatKind::Const(_)))), "`None` matches");
    assert!(!t.bodies.values().any(|b| b.locals.iter().any(|l| l.name == "None")), "`None` binds nothing");
    // exhaustive without a catch-all, and through a link
    ok(&f("&Opt[u32]", "Some(a) => a, None => 0"));
    // the qualified form keeps working; other names stay bindings
    ok(&f("Opt[u32]", "Opt::Some(a) => a, other => 0"));
    err(&f("Opt[u32]", "Some => 1, None => 0"), "the variant `Some` has a payload");
    err(&f("Opt[u32]", "Some(a) => a, mut None => 0"), "`mut` cannot be applied to the variant `None`");
    // a bare name of a variant of another enum is not looked up
    err(&f("Opt[u32]", "Some(a) => a, Gone(x) => 0"), "cannot find enum variant `Gone`");
}

/// D120: where a value of an enum is expected, its variants are named without the enum; the type arguments come from
/// the expected type.
#[test]
fn bare_variant_names_in_expressions() {
    let res = "@copy enum Res[T, E](OK(T v), ERR(E e))\n@copy struct H(Res[u32, u8] r)\nu0 take(Res[u32, u8] r) {}\n";
    let main = |body: &str| format!("{res}Res[u32, u8] foo(u32 x) {{ if x > 10 {{ OK(x) }} else {{ ERR(0) }} }}\nu8 main() {{\n{body}\n0\n}}\n");
    ok(&main(
        "Res[u32, u8] a = OK(5)\nmut b := foo(1)\nb = ERR(3)\nh := H(OK(7))\ntake(ERR(1))\n\
         [Res[u32, u8]; 2] rs = [OK(1), ERR(2)]\n?Res[u32, u8] o = OK(9)",
    ));
    // patterns in conditions
    ok(&main("if OK(v) = foo(56) { take(OK(v)) }\nmut r := foo(1)\nwhile ERR(_) = r { r = OK(1) }"));
    // no expected enum
    let src = main("x := OK(5)");
    err_labeled(&src, "cannot tell which enum `OK` belongs to", &["`Res::OK` is declared here"]);
    assert_eq!(fixed(&src, "cannot tell which enum"), src.replace("x := OK(5)", "x := Res::OK(5)"));
    let (_, diags) = check(&src);
    assert_eq!(diags.errors().count(), 1, "no follow-up errors: {:#?}", diags.list);
    // a name that is also an item in scope
    let src = format!("{res}@copy enum Other(OK, NO)\nu8 main() {{\nRes[u32, u8] a = OK(5)\n0\n}}\n");
    let msg = "`OK` is ambiguous: it names an item in scope and the variant `Res::OK`";
    let src2 = format!("{res}u32 OK(u32 x) {{ x }}\nu8 main() {{\nRes[u32, u8] a = OK(5)\n0\n}}\n");
    err_labeled(&src2, msg, &["the variant `Res::OK` is declared here", "`OK` is also declared here"]);
    assert_eq!(fixed(&src2, "is ambiguous"), src2.replace("a = OK(5)", "a = Res::OK(5)"));
    // a variant of another enum is not in scope by its bare name: only the expected enum counts
    ok(&src);
}

#[test]
fn exhaustiveness_of_variant_patterns() {
    let f = |arms: &str| format!("{SHAPE}u8 f(Shape s) {{ match s {{ {arms} }} }}\nu8 main() {{ 0 }}");
    ok(&f("Shape::Circle(_) => 1, Shape::Rect(_, _) => 2, Shape::Empty => 3"));
    err(&f("Shape::Circle(_) => 1, Shape::Empty => 3"), "`Shape::Rect(_, _)` not covered");
    let o = "@copy enum O(A(u1, ?u8), B)\n";
    let g = |arms: &str| format!("{o}u8 f(O o) {{ match o {{ {arms} }} }}\nu8 main() {{ 0 }}");
    ok(&g("O::A(true, _) => 1, O::A(false, none) => 2, O::A(false, some(_)) => 3, O::B => 4"));
    err(&g("O::A(true, _) => 1, O::A(false, none) => 2, O::B => 4"), "`O::A(false, some(_))` not covered");
    err(&g("O::A(_, some(0..=9)) => 1, O::A(_, none) => 2, O::B => 4"), "`O::A(false, some(10))` not covered");
    // guarded arms do not count; arms covered by earlier ones are unreachable
    err(&g("O::A(x, _) if x => 1, O::B => 2"), "`O::A(_, _)` not covered");
    let (_, diags) = check(&g("O::A(_, _) => 1, O::A(true, none) => 2, O::B => 3"));
    assert!(diags.list.iter().any(|d| d.severity == Severity::Warning && d.msg.contains("unreachable match arm")));
}

// ------------------------------------------------------------------------------------------------
// variant ids and the provided `Fmt` of plain enums (D228)
// ------------------------------------------------------------------------------------------------

#[test]
fn plain_enum_variants_have_program_wide_variant_ids() {
    let src = "@copy enum A(X, Y)\nenum S(P(u8), Q)\n@copy enum E( Z )\n@copy enum B(U = 7, V)\nenum G[T](M, N)\n\
               u8 main() { 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let t = check_program(&program, &mut diags);
    assert!(diags.errors().next().is_none());
    let own = |d: &DefId| program.def(*d).module == program.root;
    let ids: Vec<DefId> = t.variant_ids.ids.iter().copied().filter(own).collect();
    let names: Vec<&str> = ids.iter().map(|d| program.def(*d).name.as_str()).collect();
    // sum types and generic enums have none; variants are numbered in the same sequence
    assert_eq!(names, ["X", "Y", "Z", "U", "V"]);
    let codes: Vec<u32> = ids.iter().map(|d| t.variant_ids.code(*d)).collect();
    assert!(codes.windows(2).all(|w| w[1] == w[0] + 1), "not consecutive: {codes:?}");
    assert!(codes[0] > 0);
}

#[test]
fn plain_enums_implement_fmt() {
    ok("use std.io\n@copy enum C(R, G)\nu0 show[T: Fmt](T v) { io::println(f\"{v}\") }\n\
        u8 main() { show(C::R); io::println(f\"{C::G:#}\"); [char] s = C::G.to_str(); 0 }");
    // a sum type and a generic enum still ask for it
    err("@copy enum S(P(u8), Q)\nu0 show[T: Fmt](T v) {}\nu8 main() { show(S::Q); 0 }", "`S: Fmt`");
    err("@copy enum G[T](M, N)\nu0 show[T: Fmt](T v) {}\nu8 main() { show(G[u8]::M); 0 }", "Fmt` is not satisfied");
    // an `impl Fmt` written by hand replaces the provided one
    ok("use std.io\n@copy enum C(R, G)\nimpl Fmt for C { u0 .fmt(&mut Formatter out) { out.write(\"c\") } }\n\
        u8 main() { io::println(f\"{C::R}\"); 0 }");
}

#[test]
fn impl_fmt_on_a_plain_enum_is_redundant() {
    warn("@copy @impl(Fmt) enum C(R, G)\nu8 main() { 0 }", "`@impl(Fmt)` is redundant: an enum without payloads");
    let fixed_by_warning = |src: &str| {
        let (_, diags) = check(src);
        let w = diags.list.iter().find(|d| d.msg.contains("`@impl(Fmt)` is redundant")).expect("warning");
        w.fixed(src)
    };
    assert_eq!(fixed_by_warning("@copy @impl(Fmt) enum C(R)\nu8 main() { 0 }"), "@copy enum C(R)\nu8 main() { 0 }");
    assert_eq!(
        fixed_by_warning("@copy @impl(Fmt, Eq) enum C(R)\nu8 main() { 0 }"),
        "@copy @impl(Eq) enum C(R)\nu8 main() { 0 }"
    );
    assert_eq!(
        fixed_by_warning("@copy @impl(Eq, Fmt) enum C(R)\nu8 main() { 0 }"),
        "@copy @impl(Eq) enum C(R)\nu8 main() { 0 }"
    );
    // not on a sum type
    let (_, diags) = check("@copy @impl(Fmt) enum S(P(u8), Q)\nu8 main() { 0 }");
    assert!(!diags.list.iter().any(|d| d.msg.contains("redundant")));
}

/// Enums declare constructors `Self init(..)` like structs; `E(..)` chooses among them by the arguments, and their
/// body returns a variant. An enum without one has no constructor to call.
#[test]
fn enum_constructors() {
    let src = "@copy enum Level(Low, High(u8 v))\nimpl Level {\n pub Self init(u8 v) { if v < 10 { Self::Low } else { Level::High(v) } }\n \
               pub Self init(u1 high) { if high { Self::High(255) } else { Self::Low } }\n}\n";
    let t = ok(&format!("{src}u8 main() {{ a := Level(3u8); b := Level(true); c := new Level(9u8); 0 }}"));
    let b = main_body(&t);
    assert_eq!(b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. })).count(), 3, "every call goes to `init`");
    assert_eq!(local_ty(&t, "a"), "enum");
    err(&format!("{src}u8 main() {{ a := Level(1u8, 2u8); 0 }}"), "no overload of `Level` takes these arguments");
    err(&format!("{src}u8 main() {{ a := Level::init(1u8); 0 }}"), "the constructor `Level::init` cannot be named");
    // variants stay `E::V(..)`; without an `init` there is no `E(..)`
    ok(&format!("{src}u8 main() {{ a := Level::High(3); 0 }}"));
    err_labeled(
        &format!("{SHAPE}u8 main() {{ s := Shape(1.0); 0 }}"),
        "the enum `Shape` has no constructor [an enum value is built by one of its variants",
        &["`Shape` is declared here without a constructor `init`"],
    );
    warn(
        "@copy enum E(A)\nimpl E { Self init(u8 v) { Self(v) } }\nu8 main() { 0 }",
        "`E(..)` calls this constructor itself [the arguments choose the constructor that contains the call",
    );
    // generic enums take the type arguments from the arguments or from `Self`
    let opt = "enum Opt[T](Some(T v), None)\nimpl Opt[T] {\n Self init(T v, u1 wrap) { if wrap { Self::Some(v) } else { Self(v) } }\n \
               Self init(T v) { Self::Some(v) }\n}\n";
    let t = ok(&format!("{opt}u8 main() {{ o := Opt(1u32, true); 0 }}"));
    let o = main_body(&t).locals.iter().find(|l| l.name == "o").expect("local `o`");
    let TyKind::Enum { args, .. } = t.types.kind(o.ty) else { panic!("`o` is no enum") };
    assert_eq!(ty_name(&t, args[0]), "u32");
}

/// `@implicit` constructors of enums convert like those of structs (D224): at a declaration, an argument, and
/// when forwarding an error with `!` (D228).
#[test]
fn implicit_enum_constructors() {
    let src = "@copy enum FsErr(NotFound)\n@copy enum ParseErr(Bad)\n@copy enum AppErr(Fs(FsErr e), Parse(ParseErr e))\n\
               impl AppErr {\n @implicit pub Self init(FsErr e) { Self::Fs(e) }\n @implicit pub Self init(ParseErr e) { Self::Parse(e) }\n}\n\
               u32 open() !FsErr { oof::NotFound }\nu32 parse() !ParseErr { oof::Bad }\n";
    let t = ok(&format!("{src}u0 take(AppErr e) {{}}\nu8 main() {{ AppErr a = FsErr::NotFound\n take(ParseErr::Bad)\n 0 }}"));
    assert!(has_coercion(&t, Coercion::ImplicitInit));
    let t = ok(&format!("{src}u32 load() !AppErr {{ open()! + parse()! }}\nu8 main() {{ 0 }}"));
    let forwards = t.bodies.values().flat_map(|b| &b.exprs);
    let converted = forwards.filter(|e| matches!(e.kind, ExprKind::Handle { handler: Handler::ForwardConverted { .. }, .. }));
    assert_eq!(converted.count(), 2);
    // a collection literal or a collecting `for`, also inferring the type arguments, and through an `ext` type
    let bag = "enum Bag[T](Empty, Items([T] xs))\nimpl Bag[T] {\n @implicit Self init([T] xs) { Self::Items(xs) }\n}\n\
               ext Bag[u8] as Sack\n";
    ok(&format!("{bag}u8 main() {{ Bag b = [1u8, 2]\n Bag[u32] c = for x in [1u32, 2] {{ x * 2 }}\n s := Sack([4u8])\n 0 }}"));
    err(
        &format!("{src}u8 main() {{ AppErr a = 1u8\n 0 }}"),
        "`AppErr` converts implicitly only from `FsErr`, `ParseErr`",
    );
}
