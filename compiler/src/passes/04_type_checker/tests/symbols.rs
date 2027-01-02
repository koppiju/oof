//! The symbol table (`type_checker::symbols`): which declaration every name resolves to, and what hover shows.

use std::ops::Deref;

use crate::datastructures::symbols::{Symbol, SymbolId, SymbolKind, SymbolTable};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::{Program, load_source};
use crate::passes::type_checker::{SymbolDocs, check_program, collect_symbols};
use crate::utils::diag::Diags;

/// A program (possibly with errors) with its symbol table.
struct Symbols {
    src: String,
    program: Program,
    typed: Typed,
    table: SymbolTable,
}

/// A symbol with its declaration and doc comment, as hover shows them.
#[derive(Debug)]
struct Found<'a> {
    symbol: &'a Symbol,
    signature: String,
    docs: Option<String>,
}

impl Deref for Found<'_> {
    type Target = Symbol;

    fn deref(&self) -> &Symbol {
        self.symbol
    }
}

fn symbols(src: &str) -> Symbols {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let table = collect_symbols(&program, &typed);
    Symbols { src: src.to_string(), program, typed, table }
}

impl Symbols {
    /// The byte offset of the `n`-th (from 0) occurrence of the word `needle`.
    #[track_caller]
    fn offset(&self, needle: &str, n: usize) -> usize {
        let is_word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
        let whole = |i: usize| !is_word(self.src[..i].chars().next_back()) && !is_word(self.src[i + needle.len()..].chars().next());
        let found = self.src.match_indices(needle).map(|(i, _)| i).filter(|i| whole(*i)).nth(n);
        found.unwrap_or_else(|| panic!("no occurrence {n} of `{needle}`"))
    }

    /// The symbol named by the `n`-th occurrence of `needle` (at its first character).
    #[track_caller]
    fn at(&self, needle: &str, n: usize) -> Found<'_> {
        let (id, _) = self.table.at(self.program.root, self.offset(needle, n)).expect("no symbol there");
        self.found(id)
    }

    fn found(&self, id: SymbolId) -> Found<'_> {
        let docs = SymbolDocs::new(&self.program, &self.typed, &self.table);
        Found { symbol: self.table.symbol(id), signature: docs.signature(id), docs: docs.docs(id) }
    }

    /// Asserts that the `use_n`-th occurrence of `needle` refers to the declaration at its `decl_n`-th occurrence.
    #[track_caller]
    fn resolves(&self, needle: &str, use_n: usize, decl_n: usize) -> Found<'_> {
        let symbol = self.at(needle, use_n);
        assert_eq!(symbol.name_span.lo, self.offset(needle, decl_n), "`{needle}` #{use_n}: {symbol:?}");
        symbol
    }

    /// The number of references to the symbol declared at the `n`-th occurrence of `needle`.
    fn uses(&self, needle: &str, n: usize) -> usize {
        let (id, _) = self.table.at(self.program.root, self.offset(needle, n)).unwrap();
        self.table.references_to(id).count()
    }
}

#[test]
fn shadowed_locals_resolve_to_the_innermost_declaration() {
    let s = symbols("u32 f(u32 a) {\n    x := a\n    {\n        x := true\n        b := x\n    }\n    return x + a\n}\n");
    assert_eq!(s.resolves("x", 2, 1).signature, "u1 x");
    assert_eq!(s.resolves("x", 3, 0).signature, "u32 x");
    let a = s.resolves("a", 2, 0);
    assert_eq!((a.kind, a.signature.as_str()), (SymbolKind::Param, "u32 a"));
    assert_eq!(s.uses("a", 0), 2);
    // the declaration itself is a name of the symbol too
    assert_eq!(s.at("b", 0).signature, "u1 b");
}

#[test]
fn fields_resolve_through_links_and_owners() {
    let s = symbols(
        "@copy struct Point(i32 x, i32 y)\ni32 f(&Point p, *Point q, &mut Point r) {\n    r.y = 1\n    return p.x + q.x + r.y\n}\n",
    );
    let x = s.resolves("x", 1, 0);
    assert_eq!((x.kind, x.signature.as_str()), (SymbolKind::Field, "i32 x"));
    s.resolves("x", 2, 0);
    s.resolves("y", 1, 0);
    assert_eq!(s.uses("x", 0), 2);
    assert_eq!(s.uses("y", 0), 2);
    // the types of the parameters name the struct
    s.resolves("Point", 1, 0);
    assert_eq!(s.uses("Point", 0), 3);
}

#[test]
fn methods_overloads_and_named_arguments() {
    let s = symbols(
        "@copy struct C(u32 n)\nimpl C {\n    u0 mut.inc() { this.n += 1 }\n    u32 .get() { return this.n }\n    C make(u32 start) { return C(n: start) }\n}\n\
         u32 add(u32 a) { a }\nu32 add(u32 a, u32 b) { a + b }\n\
         u8 main() {\n    mut c := C::make(start: 1)\n    c.inc()\n    discard add(1, 2) + add(3)\n    return c.get() as u8\n}\n",
    );
    let inc = s.resolves("inc", 1, 0);
    assert_eq!((inc.kind, inc.signature.as_str()), (SymbolKind::Method, "u0 mut.inc()"));
    assert_eq!(s.resolves("get", 1, 0).signature, "u32 .get()");
    let make = s.resolves("make", 1, 0);
    assert_eq!((make.kind, make.signature.as_str()), (SymbolKind::AssocFn, "C make(u32 start)"));
    // the overload chosen by the type checker
    assert_eq!(s.resolves("add", 2, 1).signature, "u32 add(u32 a, u32 b)");
    assert_eq!(s.resolves("add", 3, 0).signature, "u32 add(u32 a)");
    // `this` is the receiver, `n:` the field, `start:` the parameter
    assert_eq!(s.at("this", 0).signature, "&mut C this");
    s.resolves("n", 1, 0);
    s.resolves("n", 3, 0);
    s.resolves("start", 2, 0);
    // the impl is a symbol of its own, located at `impl`
    let imp = s.at("impl", 0);
    assert_eq!((imp.kind, imp.name.as_str()), (SymbolKind::Impl, "impl C"));
    assert_eq!(s.table.symbol(inc.parent.unwrap()).name, "impl C");
}

#[test]
fn uses_in_generic_code_and_of_instances_refer_to_the_generic_definitions() {
    let s = symbols(
        "@linear struct Box[T](T value)\nT unbox[T](Box[T] b) { return b.value }\n\
         u8 main() {\n    x := unbox(Box(5u8))\n    y := unbox[u1](Box(true))\n    Box[i32] z = Box(value: 3)\n    return x + z.value as u8\n}\n",
    );
    let unbox = s.resolves("unbox", 1, 0);
    assert_eq!(unbox.signature, "T unbox[T](Box[T] b)");
    s.resolves("unbox", 2, 0);
    s.resolves("value", 1, 0);
    s.resolves("value", 2, 0);
    s.resolves("value", 3, 0);
    assert_eq!(s.at("Box", 0).signature, "@linear struct Box[T](T value)");
    assert_eq!(s.uses("Box", 0), 5);
    assert_eq!(s.at("x", 0).signature, "u8 x");
}

#[test]
fn variants_errors_modules_and_globals() {
    let s = symbols(
        "use std.io\n@copy enum Color(Red, Rgb(u8 r, u8 g, u8 b))\n@copy enum IoErr( NOT_FOUND )\nmut u32 COUNT = 0\n\
         u32 f(Color c) !IoErr {\n    match c {\n        Color::Rgb(r, _, _) => io::println(f\"{r}\"),\n        Color::Red => oof::NOT_FOUND,\n    }\n    COUNT += 1\n    return COUNT\n}\n",
    );
    assert_eq!(s.resolves("Rgb", 1, 0).signature, "Color::Rgb(u8 r, u8 g, u8 b)");
    assert_eq!(s.resolves("Red", 1, 0).signature, "Color::Red");
    s.resolves("Color", 2, 0);
    assert_eq!(s.at("Color", 0).signature, "@copy enum Color(Red, Rgb)");
    assert_eq!(s.at("IoErr", 1).signature, "@copy enum IoErr(NOT_FOUND)");
    assert_eq!(s.resolves("NOT_FOUND", 1, 0).signature, "IoErr::NOT_FOUND = 0");
    assert_eq!(s.resolves("COUNT", 2, 0).signature, "mut u32 COUNT");
    let io = s.at("io", 1);
    assert_eq!((io.kind, io.name.as_str()), (SymbolKind::Module, "std.io"));
    // `use std.io` names the module too
    assert_eq!(s.at("io", 0).name, "std.io");
    assert_eq!(s.at("r", 1).signature, "u8 r");
}

#[test]
fn signatures_show_the_kind_of_types_and_doc_comments() {
    let s = symbols(
        "/// A point.\n/// On a grid.\n@copy struct P(i32 x)\nstruct A(i32 a)\n@linear struct L(i32 l)\n\
         @copy enum E(A)\n/// Fails.\nunsafe u32 g(mut u32 n) !E { n }\n",
    );
    let p = s.at("P", 0);
    assert_eq!((p.signature.as_str(), p.docs.as_deref()), ("@copy struct P(i32 x)", Some("A point.\nOn a grid.")));
    assert_eq!(s.at("A", 1).signature, "struct A(i32 a) // inferred: @copy");
    assert_eq!(s.at("L", 0).signature, "@linear struct L(i32 l)");
    let g = s.at("g", 0);
    assert_eq!((g.signature.as_str(), g.docs.as_deref()), ("unsafe u32 g(mut u32 n) !E", Some("Fails.")));
    assert_eq!(s.at("x", 0).docs, None);
    let s = symbols("struct P(\n    /// How many.\n    @label(\"n\") i32 n,\n    i32 m,\n)\n@copy\n/// A state.\nenum E(\n    /// On.\n    @x\n    A,\n)\n");
    assert_eq!(s.at("n", 1).docs.as_deref(), Some("How many."));
    assert_eq!(s.at("m", 0).docs, None);
    assert_eq!(s.at("E", 0).docs.as_deref(), Some("A state."));
    assert_eq!(s.at("A", 1).docs.as_deref(), Some("On."));
}

#[test]
fn programs_with_errors_keep_their_symbols() {
    let s = symbols("u32 f(u32 a) {\n    b := a + true\n    return missing(b) + a\n}\n");
    s.resolves("a", 1, 0);
    s.resolves("a", 2, 0);
    assert_eq!(s.resolves("b", 1, 0).name, "b");
    assert!(s.table.at(s.program.root, s.offset("missing", 0)).is_none());
}

/// Variants named without their enum (D116, D120) resolve to the variants, in patterns and in expressions; a name
/// that is also an item resolves to the variant the type checker took.
#[test]
fn bare_variant_names_resolve_to_the_variants() {
    let s = symbols(
        "@copy enum Res(OK(u32 v), ERR, NONE)\nu32 OK(u32 x) { x }\nRes f() { OK(1) }\nRes g() { NONE }\n\
         u32 h(Res r) {\n    match r {\n        OK(v) => v,\n        ERR => 0,\n        NONE => 1,\n    }\n}\n",
    );
    assert_eq!(s.resolves("OK", 2, 0).kind, SymbolKind::Variant);
    assert_eq!(s.resolves("NONE", 1, 0).kind, SymbolKind::Variant);
    assert_eq!(s.resolves("OK", 3, 0).kind, SymbolKind::Variant);
    assert_eq!(s.resolves("ERR", 1, 0).kind, SymbolKind::Variant);
    assert_eq!(s.resolves("NONE", 2, 0).kind, SymbolKind::Variant);
}

/// Names in conditions (of globals, parameters and variables) and the traits of `@impl(..)` are uses.
#[test]
fn conditions_and_impl_requests_use_names() {
    let s = symbols(
        "u32 LIMIT = 10\nu32 base: base > LIMIT = 20\nu32 f(u32 a: a < LIMIT) { u32 x: x < LIMIT = 1\n x + a }\n\
         @impl(Eq)\nstruct P(u32 v)\nu8 main() { 0 }",
    );
    for n in 1..=3 {
        s.resolves("LIMIT", n, 0);
    }
    assert_eq!(s.at("Eq", 0).kind, SymbolKind::Trait);
}
