//! Implicit constructors `@implicit Self init(P p)` (D224, `implicit_inits.rs`).

use super::*;

/// A struct with an implicit constructor taking an `f64`.
const CELSIUS: &str =
    "@copy struct Celsius(f64 deg)\nimpl Celsius {\n    @implicit pub Self init(f64 d) { Self(d) }\n}\n";

/// `CELSIUS` and `body` as the statements of `main`.
fn with_main(items: &str, body: &str) -> String {
    format!("{CELSIUS}{items}u8 main() {{\n{body}\n0\n}}\n")
}

/// The type of the local `name` of `main`.
fn local_ty(t: &Typed, name: &str) -> String {
    let l = main_body(t).locals.iter().find(|l| l.name == name).unwrap_or_else(|| panic!("no local {name}"));
    ty_name(t, l.ty)
}

/// The number of implicit constructor calls in `main`.
fn implicit_calls(t: &Typed) -> usize {
    let implicit = |e: &&crate::datastructures::ir::hir::Expr| {
        matches!(e.kind, ExprKind::Coerce { kind: Coercion::ImplicitInit, .. })
    };
    main_body(t).exprs.iter().filter(implicit).count()
}

/// Checks a program of the modules `main` (the root) and `units`.
fn check_with_units(main: &str, units: &str) -> Diags {
    let mut diags = Diags::default();
    let mut sources = crate::passes::resolver::Overlay::default();
    let root = std::path::PathBuf::from("/virtual/main.oof");
    sources.set(root.clone(), main.to_string());
    sources.set(std::path::PathBuf::from("/virtual/units.oof"), units.to_string());
    let program = crate::passes::resolver::load_program_from(&root, &sources, &mut diags);
    check_program(&program, &mut diags);
    diags
}

#[test]
fn values_convert_where_the_target_type_is_known() {
    let items = "struct Reading(Celsius at)\nCelsius warm() { 21.5 }\nu0 show(Celsius c) { }\n";
    let body = "Celsius c = 20\nf64 raw = 3.5\nCelsius d = raw\nshow(1.5)\nr := Reading(18.0)\n\
                [Celsius; 2] two = [1.0, 2.0]\nmut Celsius e = d\ne = 4.0\nf := Celsius(5.0)";
    let t = ok(&with_main(items, body));
    // the declarations of `c` and `d`, the argument, the field, two elements, the assignment
    assert_eq!(implicit_calls(&t), 7);
}

#[test]
fn values_do_not_convert_without_a_target_type() {
    // `:=` keeps the type of the value
    let t = ok(&with_main("", "x := 21.5"));
    assert_eq!(local_ty(&t, "x"), "f64");
    assert_eq!(implicit_calls(&t), 0);
    // nor do operands of operators
    assert!(check(&with_main("", "Celsius c = 1.0\nb := c == 21.5")).1.has_errors());
    assert!(check(&with_main("", "Celsius c = 1.0\nd := c + 1.0")).1.has_errors());
}

#[test]
fn conversions_are_not_chained() {
    // a value must have the parameter type: an `f32` is not widened first
    let widened = with_main("", "f32 x = 1.5\nCelsius c = x");
    let label = "the `@implicit` constructor taking a `f64`";
    err_labeled(&widened, "mismatched types: expected `Celsius`, found `f32`", &[label]);
    // nor is a value converted by two implicit constructors
    let kelvin = "@copy struct Kelvin(f64 k)\nimpl Kelvin {\n    \
                  @implicit pub Self init(Celsius c) { Self(c.deg + 273.15) }\n}\n";
    err(&with_main(kelvin, "Kelvin k = 21.5"), "mismatched types: expected `Kelvin`");
    // one conversion is fine
    ok(&with_main(kelvin, "Celsius c = 1.0\nKelvin k = c"));
}

#[test]
fn literals_take_the_parameter_type() {
    let text = "struct Name([char] text)\nimpl Name {\n    @implicit pub Self init([char] text) { Self(text) }\n}\n";
    let bag = "struct Bag([u8] items)\nimpl Bag {\n    @implicit pub Self init([u8] items) { Self(items) }\n}\n";
    let body = "Name n = \"ju\"\nBag b = [1, 2, 3]\nBag c = for i in 0..4 { if i > 1 { i } }\n[u8] v = [4]\nBag d = v";
    let t = ok(&with_main(&format!("{text}{bag}"), body));
    assert_eq!(implicit_calls(&t), 4);
    // a fixed array value would need two conversions
    let src = with_main(bag, "[u8; 2] a = [1, 2]\nBag b = a");
    err(&src, "mismatched types: expected `Bag`, found `[u8; 2]` [`Bag` converts implicitly only from `[u8]`");
    assert!(fixed(&src, "mismatched types").contains("Bag b = Bag(a)"));
    // a variable holding text is no literal: it keeps its type
    err(&with_main(text, "s := \"ju\"\nName n = s"), "mismatched types: expected `Name`");
}

#[test]
fn several_fitting_constructors_are_ambiguous() {
    let two = "@copy struct Big(f64 v)\nimpl Big {\n    @implicit pub Self init(f64 v) { Self(v) }\n    \
               @implicit pub Self init(f32 v) { Self(v) }\n}\n";
    let src = format!("{two}u8 main() {{ Big b = 1.5\n0 }}\n");
    err_labeled(
        &src,
        "ambiguous implicit conversion from `float literal` to `Big` [oof chooses among implicit conversions only by",
        &["the `@implicit` constructor taking a `f64`", "the `@implicit` constructor taking a `f32`"],
    );
    assert!(fixed(&src, "ambiguous implicit conversion").contains("Big b = Big(1.5)"));
    // a value of one parameter type is not ambiguous
    ok(&format!("{two}u8 main() {{ f32 x = 1.5\nBig b = x\n0 }}\n"));
}

/// A literal chooses the constructor of its own kind: an integer literal an integer parameter, a string literal the
/// text type that keeps its storage.
#[test]
fn literals_choose_the_constructor_of_their_kind() {
    let json = "@copy enum J(I(i64), F(f64))\nimpl J {\n    @implicit pub Self init(i64 v) { J::I(v) }\n    \
                @implicit pub Self init(f64 v) { J::F(v) }\n}\n";
    let t = ok(&format!("{json}u8 main() {{ J a = 5\nJ b = 2.5\n0 }}\n"));
    let params: Vec<String> = main_body(&t)
        .exprs
        .iter()
        .filter_map(|e| match &e.kind {
            ExprKind::Call { callee, .. } => Some(ty_name(&t, t.fns[callee].params[0].ty)),
            _ => None,
        })
        .collect();
    assert_eq!(params, ["i64", "f64"]);
    let text = "struct Name([char] s)\nimpl Name {\n    @implicit pub Self init([]char s) { Self(s.to_str()) }\n    \
                @implicit pub Self init([char] s) { Self(s) }\n}\n";
    ok(&format!("{text}u8 main() {{ Name n = \"ju\"\n0 }}\n"));
}

#[test]
fn an_implicit_constructor_competing_with_a_built_in_conversion_is_ambiguous() {
    let src = "@copy struct Celsius(f64 deg)\n@implicit ext Celsius as Warm\nimpl Celsius {\n    \
               @implicit pub Self init(Warm w) { Self(w.deg) }\n}\n\
               u8 main() { Warm w = Celsius(1.0)\nCelsius c = w\n0 }\n";
    err(src, "ambiguous implicit conversion from `Warm` to `Celsius` [the built-in conversion");
}

#[test]
fn implicit_constructors_infer_no_type_arguments() {
    let wrapper = "@copy struct Wrapper[T](T v)\nimpl Wrapper[T] {\n    @implicit pub Self init(T v) { Self(v) }\n}\n\
                   u0 take[T](Wrapper[T] w) { }\nu0 take_u8(Wrapper[u8] w) { }\n";
    assert!(check(&format!("{wrapper}u8 main() {{ take(1.5)\n0 }}\n")).1.has_errors());
    // known type arguments are fine
    ok(&format!("{wrapper}u8 main() {{ take_u8(7)\ntake[f64](1.5)\nWrapper[u1] w = true\n0 }}\n"));
}

#[test]
fn implicit_constructors_must_be_visible() {
    let units = "@copy pub struct Celsius(f64 deg)\nimpl Celsius {\n    @implicit Self init(f64 d) { Self(d) }\n}\n\
                 @copy pub struct Meters(f64 m)\nimpl Meters {\n    @implicit pub Self init(f64 m) { Self(m) }\n}\n";
    let diags = check_with_units("use .units::{Meters}\nu8 main() { Meters m = 2.0\n0 }\n", units);
    assert!(!diags.has_errors(), "{:#?}", diags.list);
    let diags = check_with_units("use .units::{Celsius}\nu8 main() { Celsius c = 2.0\n0 }\n", units);
    assert!(diags.errors().any(|d| d.msg.contains("mismatched types: expected `Celsius`")), "{:#?}", diags.list);
}

#[test]
fn malformed_implicit_constructors_are_reported() {
    let decl = |init: &str| format!("@copy struct P(f64 x)\nimpl P {{\n    {init}\n}}\nu8 main() {{ 0 }}\n");
    let cases = [
        ("@implicit pub Self init(f64 a, f64 b) { Self(a) }", "takes exactly one parameter, this one takes 2"),
        ("@implicit pub Self init[T](T a) { Self(1.0) }", "cannot have type parameters of its own [where the"),
        ("@implicit pub Self init(f64 a) !Bad { Self(a) }", "cannot fail [the call is not written in the code"),
        ("@implicit pub unsafe Self init(f64 a) { Self(a) }", "cannot be `unsafe`"),
        ("@implicit pub Self init(f64 a: a > 0.0) { Self(a) }", "cannot have a precondition"),
        ("@implicit pub Self init(Self p) { p }", "cannot take a `P` itself"),
        ("@implicit(on_error) pub Self init(f64 a) { Self(a) }", "`@implicit` on a constructor takes no argument"),
    ];
    for (init, msg) in cases {
        let src = decl(init).replace("u8 main", "@copy enum Bad{ NO }\nu8 main");
        err_labeled(&src, msg, &["the constructor is declared implicit here"]);
    }
    // a trait member named `init` is an ordinary function
    err(
        "trait Make { @implicit Self init(f64 a) }\nu8 main() { 0 }",
        "`@implicit` can only be used on destructors and constructors",
    );
}
