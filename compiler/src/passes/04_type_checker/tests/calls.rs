//! Functions, overloading and methods.

use super::*;

#[test]
fn overload_resolution() {
    let src = "u0 put(u8 x) {}\nu0 put(u32 x) {}\nu0 put(f64 x) {}\n";
    ok(&format!("{}u8 main() {{ put(7u8); put(5.0); 0 }}", src));
    ok("u0 put(u8 x) {}\nu0 put(u32 x) {}\nu8 main() { u16 n = 1; put(n); 0 }");
    err(&format!("{}u8 main() {{ put(7); 0 }}", src), "ambiguous call to `put`");
    // an integer literal prefers an integer parameter to a floating point one
    let t = ok("u0 put(f64 x) {}\nu0 put(i64 x) {}\nu8 main() { put(7); 0 }");
    let call = main_body(&t).exprs.iter().find_map(|e| match &e.kind {
        ExprKind::Call { callee, .. } => Some(*callee),
        _ => None,
    });
    let callee = call.expect("a call");
    assert_eq!(t.fns[&callee].params[0].ty, t.common.i64);
    err(&format!("{}u8 main() {{ put(true); 0 }}", src), "no overload of `put` matches");
    err("u0 put(u8 x) {}\nu0 put(u8 y) {}\nu8 main() { 0 }", "already declared with these parameter types");
    ok("u0 f([]u32 s) {}\nu0 f(u32 x) {}\nu8 main() { [u32; 2] a = [1, 2]; f(&a); f(3); 0 }");
}

/// A slice `a[lo..hi]` passed where every overload takes a mutable slice is mutable, so the element type selects
/// the overload.
#[test]
fn overloads_taking_mutable_slices_accept_subslices() {
    let src = "u0 fill([]mut u8 s) {}\nu0 fill([]mut char s) {}\nu0 show([]u8 s) {}\nu0 show([]mut char s) {}\n";
    ok(&format!("{src}u8 main() {{ mut [char; 4] b = ['a'; 4]; fill(b[1..]); 0 }}"));
    ok(&format!("{src}u8 main() {{ mut [u8; 2] c = [0; 2]; fill(c[..1]); 0 }}"));
    // with an immutable candidate the slice stays immutable: it matches `show([]u8)` only
    ok(&format!("{src}u8 main() {{ [u8; 2] c = [0; 2]; show(c[..1]); 0 }}"));
    err(&format!("{src}u8 main() {{ [char; 4] b = ['a'; 4]; fill(b[1..]); 0 }}"), "cannot create a mutable slice");
}

#[test]
fn methods_and_associated_functions() {
    let src = "@copy struct Counter(u32 n)\nimpl Counter {\n Counter zero() { Counter(0) }\n u32 .get() { this.n }\n u0 mut.add(u32 d) { this.n += d }\n}\n";
    let t = ok(&format!(
        "{}u8 main() {{\n mut c := Counter::zero()\n c.add(5)\n u32 v = c.get()\n mut h := new Counter(0)\n h.add(1)\n u32 w = Counter(3).get()\n Counter::add(&mut c, 2)\n 0\n}}",
        src
    ));
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Link { mutable: true, .. })));
    err(
        &format!("{}u8 main() {{ Counter a = Counter(1); a.add(1); 0 }}", src),
        "cannot call the mutating method `add`",
    );
    // the target of a read-only owner cannot be changed, while a `*mut T` needs no `mut` place
    ok(&format!("{}u8 main() {{ k := new Counter(0); k.add(1); 0 }}", src));
    err(
        &format!("{}u8 main() {{ *Counter k = new Counter(0); k.add(1); 0 }}", src),
        "cannot call the mutating method",
    );
    err(
        &format!("{}u8 main() {{ mut c := Counter(0); &Counter l = &c; l.add(1); 0 }}", src),
        "cannot call the mutating method",
    );
    err(
        &format!("{}u8 main() {{ c := Counter(0); x := c.zero(); 0 }}", src),
        "is an associated function of `Counter`, not a method",
    );
    err(&format!("{}u8 main() {{ c := Counter(0); x := c.nope(); 0 }}", src), "no method `nope` on type `Counter`");
    err("@copy struct C(u32 n)\nimpl C { u0 .reset() { this.n = 0 } }\nu8 main() { 0 }", "immutable link `&C`");
    ok(
        "@copy struct C(u32 n)\nimpl C { C make() { Self::other() }\n C other() { C(1) }\n Self .me() { C(this.n) } }\nu8 main() { 0 }",
    );
}

#[test]
fn function_pointers() {
    ok("i32 add(i32 a, i32 b) { a + b }\nu8 main() { fn i32 (i32, i32) op = add; i32 r = op(2, 3); 0 }");
    err(
        "i32 add(i32 a, i32 b) { a + b }\nu8 main() { fn i32 (i32, i32) op = add; i32 r = op(2); 0 }",
        "expected 2 arguments, found 1",
    );
}

#[test]
fn unsafe_and_extern() {
    let src = "extern \"C\" {\n usize strlen(#char s);\n}\nunsafe u8 peek(#u8 p) { unsafe *p }\n";
    ok(&format!("{}u8 main() {{ usize n = unsafe strlen(\"hi\" as #char); 0 }}", src));
    err(
        &format!("{}u8 main() {{ usize n = strlen(\"hi\" as #char); 0 }}", src),
        "call to unsafe function `strlen` requires an unsafe context",
    );
    err("u8 bad(#u8 p) { *p }\nu8 main() { 0 }", "dereferencing a raw pointer requires an unsafe context");
    ok(&format!(
        "{}u8 main() {{ mut u8 x = 1; #mut u8 p = &mut x as #mut u8; u8 y = unsafe peek(p as #u8); unsafe {{ *p = 2 }}; usize a = p as usize; 0 }}",
        src
    ));
    err("extern \"C\" { u0 f(&u8 x); }\nu8 main() { 0 }", "not FFI-safe");
}

#[test]
fn raw_pointer_arithmetic() {
    ok_main("[u8; 4] a = [1, 2, 3, 4]\n#u8 p = &a[0] as #u8\n#u8 q = p + 1\nisize d = q - p\nu1 lt = p < q");
}

#[test]
fn raw_pointer_casts_change_pointee_and_mutability() {
    ok_main("mut i64 x = 1\n#i64 p = &x as #i64\n#mut u8 b = p as #mut u8\n#u32 w = b as #u32\n#i64 back = w as #i64");
    err_main("mut i64 x = 1\n#i64 p = &x as #i64\n&i64 r = p as &i64", "cannot convert");
}

#[test]
fn indexing_a_raw_pointer_gives_an_address() {
    ok_main("[u8; 4] a = [1, 2, 3, 4]\n#u8 p = &a[0] as #u8\n#u8 q = p[2]\nu8 x = unsafe *p[3]");
    err_main("[u8; 4] a = [1, 2, 3, 4]\n#u8 p = &a[0] as #u8\nu8 x = p[1]", "mismatched types");
    let src = "u8 main() {\n mut [u8; 2] a = [1, 2]\n #mut u8 p = &mut a[0] as #mut u8\n unsafe { p[1] = 7 }\n 0\n}\n";
    let d = error_with(src, "this expression is a raw pointer, not the place it points to");
    assert!(d.fixed(src).contains("unsafe { *p[1] = 7 }"), "{}", d.fixed(src));
}

#[test]
fn casts() {
    ok_main(
        "u8 c = 'a' as u8\nchar d = 65 as char\nu64 x = 300u32 as u64\nu8 t = 300u32 as u8\nf32 f = 3 as f32\ni32 i = 2.7 as i32\nu8 b = true as u8",
    );
    err_main("x := 'a' as u32", "`char` converts only to and from `u8`");
    err_main("x := 1.0 as u1", "cannot convert");
}

#[test]
fn typeof_and_sizeof() {
    let t = ok_main("[]char t = typeof(1u8 + 2)\nusize n = sizeof(u64)");
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(&e.kind, ExprKind::Str(s) if s == b"u8")));
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::SizeOf(_))));
}

#[test]
fn printing() {
    let src = "use std.io\n";
    ok(&format!("{src}u8 main() {{ io::println(f\"{{1}} x {{2.5:.1}} {{'c':>3}}\"); io::print(7); io::println(\"100%\"); 0 }}"));
    err(&format!("{src}@copy struct P(i32 x)\nu8 main() {{ io::println(f\"{{P(1)}}\"); 0 }}"), "cannot be formatted");
    ok(&format!("{src}@impl(Fmt) @copy struct P(i32 x)\nu8 main() {{ io::println(f\"{{P(1)}}\"); [char] s = P(2).to_str(); 0 }}"));
    err(&format!("{src}u8 main() {{ io::println(f\"{{1.5:x}}\"); 0 }}"), "does not apply to a value of type `f64`");
    err(&format!("{src}u8 main() {{ s := f\"a\"; 0 }}"), "an f-string is not a value");
    // a raw pointer is written as its address, padded like a number; no radix, no `#`
    let raw = format!("{src}u8 main() {{ #u8 p = 0usize as #u8; ?#mut u8 q = none; io::println(f\"{{p}} {{p:>8}} {{q}}\"); 0 }}");
    ok(&raw);
    err(&raw.replace("{p:>8}", "{p:x}"), "the format specification `x` does not apply to a value of type `#u8`");
}

/// The alternate form `#` (D154) applies to values written by their `Fmt`, which read it with `out.alternate()`;
/// the other specifications do not, and `#` does not apply to numbers.
#[test]
fn alternate_form_of_fmt_values() {
    let src = "use std.io\n@copy @impl(Fmt) enum C(R, G(u8))\n";
    let main = |body: &str| format!("{src}u8 main() {{ {body}; 0 }}");
    ok(&main("c := C::R; io::println(f\"{c} {c:#}\"); [char] s = f\"{c:#}\".to_str()"));
    let user = "@copy struct T(i32 v)\n\
                impl Fmt for T { u0 .fmt(&mut Formatter out) { u1 a = out.alternate(); out.write(f\"{a}\") } }\n";
    ok(&format!("{src}{user}u8 main() {{ io::println(f\"{{T(1):#}}\"); 0 }}"));
    let d = error_with(&main("io::println(f\"{C::R:>8}\")"), "does not apply to a value of type `C`");
    assert!(d.notes.iter().any(|n| n.contains("takes only `#`")), "{:?}", d.notes);
    err(&main("io::println(f\"{1:#}\")"), "does not apply to a value of type `i32`");
}

#[test]
fn the_percent_form_is_replaced_by_f_strings() {
    let src = "use std.io\nu8 main() {\n x := 1\n io::println(\"x = % and %, {ok}\", x + 1, \"text\")\n 0\n}\n";
    let d = error_with(src, "`io::println` takes one value or f-string: the `%` form was removed");
    assert!(d.fixed(src).contains("io::println(f\"x = {x + 1} and text, {{ok}}\")"), "{}", d.fixed(src));
    // not mechanical: one argument too few
    let d = error_with("use std.io\nu8 main() { io::println(\"% %\", 1); 0 }", "the `%` form was removed");
    assert!(d.fixes.is_empty());
    // the text has other rules than that of an f-string on one line
    for text in ["r\"%\\d\"", "\"\"\"\n  %\n  \"\"\""] {
        let d = error_with(&format!("use std.io\nu8 main() {{ io::println({text}, 1); 0 }}"), "the `%` form was removed");
        assert!(d.fixes.is_empty(), "{text}");
    }
}

#[test]
fn statics() {
    ok(
        "u32 MAX = 1_000\n[u8; 4] MAGIC = [0x7f, 'E' as u8, 'L' as u8, 'F' as u8]\n[]char G = \"hello\"\nu32 A = B + 1\nu32 B = 2\n@tls\nmut u64 count = 0\nu8 main() { count += 1; u32 m = MAX; [u8; MAX2] z = [0; 3]; 0 }\nusize MAX2 = 3\n",
    );
    err("mut u32 counter = 0\nu8 main() { 0 }", "must be `@tls` or `sync`");
    err("u32 C = D\nu32 D = C\nu8 main() { 0 }", "cyclic initialization");
    err("u32 X = 1\nu8 main() { X = 2; 0 }", "is not mutable");
}

/// All threads use a global that is neither `@tls` nor `sync` without a lock, so nothing is written through it.
#[test]
fn nothing_is_written_through_a_shared_global() {
    let decls = "struct K(i64 v)\nstruct H(?&K n, *mut K o)\nstruct B(?*mut K b)\n*mut K g = new K(0)\n\
                 *mut B b = new B(none)\n[*mut K] many = [new K(0)]\nH h = H(none, new K(1))\n\
                 &mut K link = &mut *new K(1)\n?*mut K maybe = some(new K(2))\n";
    let main = |body: &str| format!("{decls}u0 set(&mut K k) {{ k.v = 1 }}\nu8 main() {{ {body}\n 0 }}");
    let writes = [
        ("g.v = 1", "g"),
        ("g.v += 1", "g"),
        ("*g = K(2)", "g"),
        ("k := &mut *g", "g"),
        ("set(&mut *g)", "g"),
        ("x := replace(&mut b.b, none)", "b"),
        ("many[0].v = 1", "many"),
        ("h.o.v = 1", "h"),
        ("link.v = 1", "link"),
        ("maybe?!.v = 1", "maybe"),
    ];
    for (body, name) in writes {
        let why = format!("through the global variable `{name}`, which is neither `@tls` nor `sync`");
        error_with(&main(body), &why);
    }
    for reads in ["x := g.v + many[0].v + h.o.v + link.v", "l := &*g\n x := l.v", "if some(k) = &maybe { x := k.v }"] {
        ok(&main(reads));
    }
    // a `@tls` variable belongs to one thread, and a `sync` object is written under its lock
    ok("struct K(i64 v)\n@tls *mut K g = new K(0)\n*mut sync K s = new K(0)\n\
        u8 main() { g.v = 1\n lock *s as mut k { k.v = 1 }\n 0 }");
}

/// D103: every global may have a run-time initializer; one that reads such a global runs at run time too. The
/// globals shared by all threads come first in the initialization order, the `@tls` globals after them, each group
/// with the constant initializers first.
#[test]
fn globals_with_run_time_initializers() {
    let (t, own) = ok_own("@tls mut u32 t = 1\n@tls mut u32 u = seed()\nu32 A = E + 1\nu32 E = seed()\nu32 K = 3\n\
                u32 seed() { 1 }\nu8 main() { 0 }");
    // declared as `t`, `u`, `A`, `E`, `K` (definitions are numbered in declaration order)
    let order: Vec<DefId> = t.init_order.iter().copied().filter(|g| own.contains(g)).collect();
    let [k, a, e, tc, u] = order[..] else { panic!("expected 5 initializers: {order:?}") };
    assert!(tc < u && u < a && a < e && e < k, "order K, A, E, t, u: {:?}", t.init_order);
    assert!(!t.runtime_inits.contains(&k) && !t.runtime_inits.contains(&tc), "`K` and `t` are constant");
    assert!([a, e, u].iter().all(|d| t.runtime_inits.contains(d)), "`A` reads the run-time global `E`");
    assert!(t.tls_statics.contains(&tc) && t.tls_statics.contains(&u) && !t.tls_statics.contains(&a));
    // reading a mutable global makes an initializer a run-time one
    ok("@tls mut u32 t = 1\n@tls mut u32 u = t + 1\nu8 main() { 0 }");
}

/// The globals are destroyed implicitly (the `@tls` ones when their thread ends), so their types are affine — or
/// able to hold nothing (`?T`, `[T]`): such a linear global must be empty then (a static obligation, `hbc`).
#[test]
fn globals_must_be_destroyable() {
    let conn = "@linear struct Conn(u32 fd)\n";
    let t = ok(&format!("{conn}[Conn] conns = new [Conn]\n@tls mut ?Conn c = none\nu8 main() {{ 0 }}"));
    assert_eq!(t.linear_globals.len(), 2);
    err_labeled(
        &format!("{conn}@tls mut Conn c = Conn(1)\nu8 main() {{ 0 }}"),
        "the `@tls` global `c` of type `Conn` cannot be destroyed when its thread ends",
        &["`Conn` holds linear values"],
    );
    ok("struct Conn(u32 fd)\n@tls mut ?Conn c = none\n[Conn] conns = new [Conn]\nu8 main() { 0 }");
}

/// Immutable integer and `char` globals with constant initializers are folded (`Typed::static_consts`); mutable
/// globals, other types and values that overflow their type are initialized at run time.
#[test]
fn constant_statics_are_folded() {
    let (t, own) = ok_own("i64 A = B * 2 + 1\ni64 B = 20\nchar C = 'a'\nu8 D = 300 as u8\n\
                i32 OVER = 2147483647 + 1\n?i32 O = some(1)\n@tls\nmut i32 M = 1\nu8 main() { 0 }");
    // A, B, C, D; not OVER, O, M
    let mut values: Vec<i128> = t.static_consts.iter().filter(|(d, _)| own.contains(d)).map(|(_, v)| *v).collect();
    values.sort();
    assert_eq!(values, vec![20, 41, 44, 97]);
}

/// Associated constants of numbers, `char` and `u1` fold like constant globals (D201): their uses are their values
/// for the concrete type of the impl (`u16::BITS` is 16), so they may appear in array lengths, also of struct fields,
/// and in the initializers of constant globals.
#[test]
fn associated_constants_are_folded() {
    let (t, own) = ok_own("struct Buf([u8; u16::BITS] bytes)\nimpl Buf {\n pub usize SIZE = Self::HALF * 2\n pub usize HALF = 4\n}\n\
                u32 LIMIT = u32::MAX - 1\ni8 LOW = i8::MIN\n[u8; Buf::SIZE] PAD = [0; 8]\n\
                u8 main() { [u8; u64::BITS] a = [0; 64]; x := u32::MAX; 0 }");
    let mut values: Vec<i128> = t.static_consts.iter().filter(|(d, _)| own.contains(d)).map(|(_, v)| *v).collect();
    values.sort();
    assert_eq!(values, vec![-128, 4294967294]);
    let calls = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. })).count();
    assert_eq!(calls, 0, "`u32::MAX` is its value");
    err(
        "struct P(i32 x)\nimpl P {\n pub P ORIGIN = P(0)\n}\nu8 main() { [u8; P::ORIGIN] a = []; 0 }",
        "`P::ORIGIN` is not an integer constant known at compile time",
    );
}

#[test]
fn main_signature() {
    err("i32 main() { 0 }", "invalid signature of `main`");
    err("u8 main(u8 x) { 0 }", "invalid signature of `main`");
}

/// A type mismatch names the source of the expected type: the declared type, the parameter, the field, the return
/// type (D87).
#[test]
fn mismatches_name_the_source_of_the_expected_type() {
    let src = "@copy struct Point(i32 x, i32 y)\nu32 add(u32 a, u1 flag) { a }\nu32 ret() {\n true }\n\
               u8 main() {\n u32 x = true\n y := add(1, 2)\n p := Point(1, false)\n 0 }";
    let found = |line: &str| {
        let (_, diags) = check(src);
        let d = diags.errors().find(|d| d.labels_by_line(src).iter().any(|l| l.starts_with(line))).cloned();
        d.unwrap_or_else(|| panic!("no error with a label on line {line}"))
    };
    let d = found("6: ");
    assert_eq!(d.labels_by_line(src), vec!["6: this has type `u1`", "6: `x` is declared with type `u32` here"]);
    assert_eq!(d.hints(), vec!["give the value the type `u32`, or change the declared type to `u1`"]);
    assert!(found("7: ").labels_by_line(src).contains(&"2: parameter `flag` is declared here with type `u1`".into()));
    assert!(found("8: ").labels_by_line(src).contains(&"1: field `y` is declared here with type `i32`".into()));
    assert!(found("4: ").labels_by_line(src).contains(&"3: the function returns `u32`, declared here".into()));
}

/// A value of the wrong type where a struct is expected that offers a public conversion `from_..` taking it: the
/// fix wraps the value in the conversion (`Permissions::from_mode(0o644)`, Q99c).
#[test]
fn mismatches_offer_a_conversion_function_of_the_expected_type() {
    let src = "@copy struct Mode(u32 bits)\nimpl Mode {\n pub Mode from_bits(u32 b) { Mode(b) }\n \
               pub Mode from_name([]char n) { Mode(0) }\n}\nu0 set(Mode m) {}\nu8 main() {\n set(0o644)\n 0\n}\n";
    let d = error_with(src, "mismatched types: expected `Mode`, found `integer literal`");
    assert!(d.notes.iter().any(|n| n.contains("`Mode::from_bits` converts a value into one")), "{:#?}", d.notes);
    assert!(fixed(src, "mismatched types").contains(" set(Mode::from_bits(0o644))"));
    // text converts to the other function's parameter
    let text = src.replace("set(0o644)", "set(\"rw\")");
    assert!(fixed(&text, "mismatched types").contains(" set(Mode::from_name(\"rw\"))"));
    // no conversion takes a `u1`
    let flag = src.replace("set(0o644)", "set(true)");
    let d = error_with(&flag, "mismatched types");
    assert!(d.hints().iter().all(|h| !h.contains("from_")), "{:?}", d.hints());
}

/// Call errors name the declaration of the callee and suggest similar names (D87).
#[test]
fn call_errors_name_the_callee() {
    let src = "u32 add(u32 a, u32 b) { a + b }\nu8 main() {\n x := add(1)\n 0 }";
    let d = error_with(src, "expected 2 arguments, found 1");
    assert_eq!(d.labels_by_line(src), vec!["1: `add` is declared here: `add(u32 a, u32 b)`"]);
    assert_eq!(d.hints(), vec!["pass one argument per parameter of `add(u32 a, u32 b)`"]);
    let src = "u32 length(u32 a) { a }\nu8 main() {\n x := lenght(1)\n 0 }";
    let d = error_with(src, "cannot find function `lenght`");
    assert_eq!(d.hints(), vec!["a similar name exists: `length`"]);
    let src = "u32 f(u32 a) { a }\nu32 f(u1 b) { 1 }\nu8 main() {\n x := f(1.5)\n 0 }";
    let d = error_with(src, "no overload of `f`");
    assert_eq!(d.labels_by_line(src).len(), 2, "{:?}", d.labels_by_line(src));
}

/// D101: `x->f(..)` calls the associated function `f` whose first parameter is `Self`, passing `x` by value (moved,
/// or copied for copy types); `.` keeps calling methods only, and each operator points to the other where it fits.
#[test]
fn move_calls() {
    let src = "@linear struct Tok(u32 n)\nimpl Tok {\n u32 redeem(Self self, u32 d) { n := self.n\n self->drop()\n n + d }\n \
               u32 .peek() { this.n }\n Tok make() { Tok(1) }\n Tok next(Self self) { Tok(self.n + 1) }\n u0 drop(Self self) {}\n}\n";
    let t = ok(&format!(
        "{src}u8 main() {{\n t := Tok(1)\n u32 a = t.peek()\n u32 b = t->next()->next()->redeem(2)\n 0\n}}"
    ));
    let calls = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. }));
    assert_eq!(calls.count(), 4, "`peek` and three move calls");
    // copy values are copied
    ok(
        "@copy struct P(u32 x)\nimpl P { u32 twice(Self self) { self.x * 2 } }\nu8 main() { p := P(2)\n u32 a = p->twice() + p.x\n 0 }",
    );
    // generic types and trait members
    ok(
        "@linear struct Box[T](T v)\nimpl Box[T] { T open(Self self) { self.v } }\nu8 main() { b := Box(3u32)\n u32 v = b->open()\n 0 }",
    );
    ok(
        "trait Eat { u32 eat(Self self) }\n@copy struct A(u32 x)\nimpl Eat for A { u32 eat(Self self) { self.x } }\nu8 main() { a := A(1)\n u32 v = a->eat()\n 0 }",
    );

    let call = |stmt: &str| format!("{src}u8 main() {{\n t := Tok(1)\n {stmt}\n 0\n}}");
    let dot = call("u32 v = t.redeem(1)");
    err_labeled(
        &dot,
        "`redeem` takes `Tok` by value and is not a method",
        &["with `Self` as its first parameter", "`.` passes a link"],
    );
    assert_eq!(fixed(&dot, "`redeem` takes"), dot.replace("t.redeem", "t->redeem"));
    let arrow = call("u32 v = t->peek()\n t->drop()");
    err_labeled(&arrow, "`->peek` needs a function `peek` that takes `Tok` by value", &["declared here as a method"]);
    assert_eq!(fixed(&arrow, "`->peek`"), arrow.replace("t->peek", "t.peek"));
    err(&call("t2 := t->make()\n t2->drop()"), "call it as `Tok::make(..)`");
    err(&call("l := &t\n l->drop()\n t->drop()"), "`->` does not dereference");
    err(&call("t->drop(1)"), "expected 0 arguments, found 1");
}

#[test]
fn owning_raw_pointers() {
    let ext = "extern \"C\" {\n #own u8 malloc(usize n)\n u0 free(#own u8 p)\n}\n";
    // an address copy does not consume the owning pointer
    ok(&format!("{ext}u8 main() {{ #own u8 p = unsafe malloc(4)\n #mut u8 q = p + 1\n #mut u8 r = p[2]\n usize a = p as usize\n \
                 #mut u8 s = p\n unsafe free(p)\n 0 }}"));
    // a plain pointer becomes owning only in an unsafe context
    err(
        &format!("{ext}u8 main() {{ mut u8 x = 1\n &mut u8 l = &mut x\n #mut u8 q = l as #mut u8\n #own u8 p = q as #own u8\n ignore(p)\n 0 }}"),
        "requires an unsafe context",
    );
    err_main("u8 x = 1\nignore(x)", "only owning raw pointers can be leaked with `ignore`");
    err_main("ignore()", "`ignore` takes one owning raw pointer, found 0 arguments");
    // through a frozen place the owning pointer only reads
    err(
        "@linear struct B(#own u8 data)\nimpl B { u0 .poke() { unsafe *this.data = 1 } u0 drop(Self self) { d := self.data\n d->ignore() } }\n\
         u8 main() { 0 }",
        "cannot assign to this place",
    );
}

/// Raw pointers lend themselves as weaker ones without a cast (D231): `#own T` → `#mut T` → `#T`, in declarations,
/// arguments and return values, also when a type argument is inferred; never stronger, never to another pointee.
#[test]
fn raw_pointers_weaken_implicitly() {
    let ext = "extern \"C\" {\n #own u64 take()\n u0 give(#own u64 p)\n}\n\
               u0 read(#u64 p) {}\nu0 write(#mut u64 p) {}\nu0 read_any[T](#T p) {}\n#u64 view(#mut u64 p) { p }\n";
    // both steps, and both at once; the owning pointer is consumed only by `give`
    ok(&format!(
        "{ext}u8 main() {{ #own u64 p = unsafe take()\n #mut u64 m = p\n #u64 r = m\n #u64 s = p\n write(p)\n read(p)\n \
         read(m)\n read_any(p)\n read_any(m)\n r2 := view(m)\n unsafe give(p)\n 0 }}"
    ));
    // `#T` never becomes `#mut T`: the error says why and how to get one
    let src = "u0 write(#mut u64 p) {}\nu8 main() { mut u64 x = 1\n #u64 r = &x as #u64\n write(r)\n 0 }";
    let d = error_with(src, "mismatched types: expected `#mut u64`, found `#u64`");
    assert!(d.notes.iter().any(|n| n.contains("only to weaker ones (`#own T` → `#mut T` → `#T`)")), "{:?}", d.notes);
    assert!(d.hints().iter().any(|h| h.contains("`p as #mut u64`")), "{:?}", d.notes);
    assert!(d.labels.iter().any(|l| l.msg.contains("parameter `p` is declared here")), "{:?}", d.labels);
    // nor does a plain pointer become an owning one
    err_main(
        "mut u64 x = 1\n #mut u64 m = &mut x as #mut u64\n #own u64 o = m\n ignore(o)",
        "a plain raw pointer never becomes an owning one implicitly",
    );
    // the pointee type never changes implicitly (and the note on strengthening does not apply)
    let d = error_with("u8 main() { mut u64 x = 1\n #mut u64 m = &mut x as #mut u64\n #u8 b = m\n 0 }", "expected `#u8`");
    assert!(d.notes.iter().all(|n| !n.contains("weaker")), "{:?}", d.notes);
}

/// `x.f(..)` with a field `f` holding a function pointer names the field and proposes `(x.f)(..)`.
#[test]
fn calling_a_function_pointer_field_like_a_method() {
    let src = "struct Route(fn u32 (u32) handler)\nu32 twice(u32 x) { x * 2 }\nu8 main() {\n r := Route(twice)\n return r.handler(3) as u8\n}";
    let d = error_with(src, "`handler` is a field of `Route`, not a method");
    assert_eq!(d.labels_by_line(src), vec!["1: the field `handler` holds a function pointer `fn u32 (u32)`"]);
    let fixed = d.fixed(src);
    assert!(fixed.contains("return (r.handler)(3) as u8"), "{fixed}");
    ok(&fixed);
}

/// A call through a module that is not imported names the module, with the `use` item as the fix; an f-string
/// argument is not reported on its own.
#[test]
fn calls_through_modules_that_are_not_imported() {
    let src = "u8 main() {\n    x := 5\n    io::println(f\"{x}\")\n    0\n}\n";
    let (_, diags) = check(src);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert_eq!(errors, ["cannot find the module `io`: it is not imported"]);
    assert!(fixed(src, "cannot find the module").starts_with("use std.io\nu8 main()"));
    err("u8 main() { foo::bar(1)\n0 }", "import the module with `use` (`use a.foo` binds `foo`)");
}

/// Importing items of a module binds only the items, not the module name (Q116b): a path through the module is an
/// error that says so, with a fix that names the imported item or imports the module.
#[test]
fn item_imports_do_not_bind_the_module() {
    let src = "use std.io::{ println }\nu8 main() {\n    io::println(\"hi\")\n    0\n}\n";
    let d = error_with(src, "cannot find the module `io`");
    assert!(d.notes.iter().any(|n| n.contains("binds only the items, not the module")), "{:?}", d.notes);
    assert!(d.labels.iter().any(|l| l.msg.contains("imports items of `std.io`, but not the name `io`")), "{d:?}");
    assert!(d.fixed(src).contains("    println(\"hi\")"), "{}", d.fixed(src));
    // an item that is not imported: the fix imports the module
    let src = "use std.io::{ println }\nu8 main() { io::print(\"hi\"); 0 }\n";
    assert!(fixed(src, "cannot find the module `io`").starts_with("use std.io\nuse std.io::{ println }"));
    // the same for types and values
    let src = "use std.time::{ Instant }\nu0 wait(time::Duration d) {}\nu8 main() { 0 }\n";
    err(src, "binds only the items, not the module");
    assert!(fixed(src, "cannot find type `time::Duration`").starts_with("use std.time\nuse std.time::{ Instant }"));
    err("use std.math::*\nu8 main() { f64 x = math::PI; 0 }", "binds only the items, not the module");
    // the module name is free for other names, such as a parameter
    ok("use std.io::{ println }\nu0 show([]char io) { println(io) }\nu8 main() { 0 }");
    ok("use std.time::{ Duration }\nu0 wait(u64 time) { discard Duration::from_millis(time) }\nu8 main() { 0 }");
    ok("use std.io::{ println }\nuse std.io\nu8 main() { println(\"a\"); io::println(\"b\"); 0 }");
}

/// Arrays, slices and growable arrays implement `Fmt` when their elements do (D203), also for trait bounds; the
/// specifications other than `#` do not apply to them.
#[test]
fn sequences_of_formattable_elements_are_formattable() {
    let src = "use std.io\nu0 show[T: Fmt](T x) { io::println(f\"{x}\") }\n@copy struct P(i32 x)\n";
    let main = |body: &str| format!("{src}u8 main() {{ {body}; 0 }}");
    ok(&main("[u32] v = new [1, 2]\nshow(v)\n[u8; 2] a = [1, 2]\nio::println(f\"{a} {a[..]} {a:#}\")"));
    err(&main("[P] v = new [P(1)]\nio::println(f\"{v}\")"), "a sequence is formatted (`[a, b]`) when its element type");
    err(&main("[u8; 2] a = [1, 2]\nio::println(f\"{a:x}\")"), "does not apply to a value of type `[u8; 2]`");
}

/// A function called through a module that has no such function but a type of the module with that member names the
/// member: an associated function is called through the type (the fix, `File::open` where `File` is imported,
/// `fs::File::open` otherwise), a method on a value.
#[test]
fn module_functions_that_are_members_of_a_type_name_the_type() {
    let call = |imports: &str, call: &str| format!("{imports}u8 main() {{\n f := {call} catch {{ return 1 }}\n 0\n}}\n");
    let src = call("use std.fs\n", "fs::open(\"a\")");
    let d = error_with(&src, "cannot find function `fs::open`");
    assert_eq!(d.hints(), vec!["call it through its type: `fs::File::open(..)`"]);
    assert!(d.labels.iter().any(|l| l.msg == "`open` is declared here, as an associated function of `File`"));
    let fixed = d.fixed(&src);
    assert!(fixed.contains("f := fs::File::open(\"a\")"), "{fixed}");
    let src = call("use std.fs\nuse std.fs::{ File }\n", "fs::append(\"a\")");
    assert_eq!(error_with(&src, "fs::append").hints(), vec!["call it through its type: `File::append(..)`"]);
    let src = call("use std.fs\n", "fs::read_link(\"a\")");
    let hint = "call it on a `Path`: `x.read_link(..)` instead of `fs::read_link(x, ..)`";
    assert_eq!(error_with(&src, "fs::read_link").hints(), vec![hint]);
}

/// D-2026-12-17c: the `checked_*` methods of the integer types are `try_*` now; a call with the old name says so and
/// renames it.
#[test]
fn renamed_integer_methods_name_their_new_name() {
    let src = "u8 main() {\n x := 200u8\n y := x.checked_add(100) else 255\n y\n}\n";
    let d = error_with(src, "no method `checked_add` on type `u8`");
    assert!(d.notes[0].contains("`checked_add` is `try_add` now"), "{:?}", d.notes);
    assert_eq!(d.hints(), vec!["rename the method to `try_add`"]);
    assert!(d.fixed(src).contains("y := x.try_add(100) else 255"), "{}", d.fixed(src));
    // only on integers: elsewhere it is an ordinary unknown method
    let src = "struct P(u8 x)\nu8 main() {\n p := P(1)\n p.checked_add(1)\n 0\n}\n";
    assert!(!error_with(src, "no method `checked_add`").hints().iter().any(|h| h.contains("try_add")));
}

/// The `overflowing_*` methods of the integer types were removed: a call names the function that returns the same.
#[test]
fn removed_integer_methods_name_what_to_write_instead() {
    let src = "u8 main() {\n r := 200u8.overflowing_add(100)\n 0\n}\n";
    let d = error_with(src, "no method `overflowing_add` on type `u8`");
    assert!(d.notes[0].contains("were removed"), "{:?}", d.notes);
    let hint = "write `arith::add_overflow(x, y)` (`use cix.arith`), or `x.try_add` for `none` on overflow";
    assert_eq!(d.hints(), vec![hint]);
}

/// A position in text is found by `position` and, for a single `char`, by the methods of every slice: the calls of the
/// former methods say so.
#[test]
fn removed_text_methods_name_what_to_write_instead() {
    let src = "u8 main() {\n t := \"a:b\"\n i := t.find_char(':') else 0\n i as u8\n}\n";
    let d = error_with(src, "no method `find_char` on type `[char; 3]`");
    assert_eq!(d.hints(), vec!["write `t.index_of(&c)`, or `t.position(\":\")` for a text"]);
    let src = "u8 main() {\n t := \"a:b\"\n i := t.find(\":\") else 0\n i as u8\n}\n";
    let d = error_with(src, "mismatched types");
    assert!(d.hints().contains(&"rename the method to `position`"), "{:?}", d.hints());
    assert!(d.fixed(src).contains("t.position(\":\")"), "{}", d.fixed(src));
}

/// The copy of a text is `copy` only; `to_array` stays the copy of every other slice, also in generic code that a program
/// uses with text.
#[test]
fn text_has_one_name_for_its_copy() {
    let src = "u8 main() {\n t := \"ab\".to_array()\n t.len as u8\n}\n";
    let d = error_with(src, "no method `to_array` on type");
    assert_eq!(d.hints(), vec!["write `copy`"]);
    assert!(d.fixed(src).contains("\"ab\".copy()"), "{}", d.fixed(src));
    ok("[T] twice[T: Copy]([]T xs) { mut out := xs.to_array()\n out.append(xs)\n out }\n\
        u8 main() { (twice(\"ab\").len + twice([1u32]).len) as u8 }\n");
}

/// The executors are created by their constructors: the former functions name them. Their raw handle stays private.
#[test]
fn executors_are_created_by_their_constructors() {
    for (old, new) in [("serial()", "Serial()"), ("pool(2)", "Pool(2)")] {
        let src = format!("use std.thread\nu8 main() {{\n _e := thread::{old}\n 0\n}}\n");
        let d = error_with(&src, "cannot find function `thread::");
        assert!(d.fixed(&src).contains(&format!("_e := thread::{new}")), "{}", d.fixed(&src));
    }
    let main = |stmt: &str| format!("use std.thread\nu8 main() {{\n e := thread::Pool(2)\n {stmt}\n 0\n}}\n");
    error_with(&main("_h := e.handle"), "field `handle` of `Pool` is private");
    error_with(&main("#mut u8 p = unsafe 8usize as #mut u8\n _f := thread::Pool(p)"), "mismatched types");
}

/// Calls of the byte-level heap functions that the typed `sal.heap` replaced (D229) say what replaced them: `free` is
/// renamed by a fix, a call of `alloc` or `realloc` written the old way explains the new signature.
#[test]
fn calls_of_the_replaced_heap_functions_name_their_replacement() {
    let main = |body: &str| format!("use sal.heap\nu8 main() {{\n{body}\n 0\n}}\n");
    let src = main(" #own u8 p = unsafe heap::alloc[u8](4)!!\n unsafe heap::free(p)");
    let d = error_with(&src, "cannot find function `heap::free`");
    assert!(d.notes[0].contains("`free(#own u8 p)` was replaced by `dealloc[T](#own T p)`"), "{:?}", d.notes);
    assert_eq!(d.hints(), vec!["rename the call to `heap::dealloc`"]);
    assert!(d.fixed(&src).contains(" unsafe heap::dealloc(p)"));
    let d = error_with(&main(" p := unsafe heap::alloc(16, 8) else return 1"), "expected 1 argument, found 2");
    let hint = "allocate `count` elements with `unsafe heap::alloc[T](count)!` (or handle the error with `catch`)";
    assert!(d.hints().contains(&hint), "{:?}", d.notes);
    assert!(d.notes.iter().any(|n| n.contains("takes a number of elements of type `T`")), "{:?}", d.notes);
    let old_realloc = " q, _ := unsafe heap::realloc(p, 64)\n unsafe heap::dealloc(q)";
    let d = error_with(&main(&format!(" #own u8 p = unsafe heap::alloc[u8](4)!!\n{old_realloc}")), "realloc");
    let hint = "resize with `unsafe heap::realloc(&mut p, count)!` and keep using `p`";
    assert!(d.hints().contains(&hint), "{:?}", d.notes);
}

/// `cix.mem` counts elements of the pointee type (D231): a byte-level call written the old way, with a byte pointer
/// and a pointer to other elements, explains the typed signature; byte pointers on both sides still copy bytes.
#[test]
fn calls_of_the_byte_level_memory_functions_explain_the_typed_ones() {
    let main = |body: &str| {
        format!("use cix.mem\nu8 main() {{\n mut [u64; 2] a = [1, 2]\n mut [u8; 16] b = [0; 16]\n{body}\n 0\n}}\n")
    };
    let src = main(" unsafe mem::copy(&mut b as #mut u8, &a as #u64, 16)");
    let d = error_with(&src, "mismatched types: expected `#u8`, found `#u64`");
    assert!(d.notes.iter().any(|n| n.contains("copies `count` values of type `T` (not bytes)")), "{:?}", d.notes);
    assert!(d.hints().iter().any(|h| h.contains("count elements, not bytes")), "{:?}", d.notes);
    let d = error_with(&main(" unsafe mem::set(&mut a as #mut u64, 0, 16, 1)"), "expected 3 arguments, found 4");
    assert!(d.notes.iter().any(|n| n.contains("sets every byte of `count` values")), "{:?}", d.notes);
    ok(&main(" unsafe mem::copy(&mut b as #mut u8, (&a as #u64) as #u8, 16)"));
    ok(&main(" unsafe mem::move(&mut a as #mut u64, &a as #u64, 2)"));
}

/// A method that the receiver lacks but a type made from it has names that type and how to make one (D219: a
/// `Path` reads no contents, a `File` opened from it does).
#[test]
fn methods_of_a_type_made_from_the_receiver_name_that_type() {
    let src = "use std.fs::{ Path }\nu8 main() {\n Path p = \"a\"\n t := p.read_text()\n 0\n}\n";
    let d = error_with(src, "no method `read_text`");
    let hint = "make a `File` first, with `mut f := File::open(x)!` (or `File::create`, `File::append`), then call \
                `f.read_text(..)`, and close it afterwards: `f->close()`";
    assert_eq!(d.hints(), vec![hint]);
    assert!(d.labels.iter().any(|l| l.msg == "`read_text` is declared here, as a method of `File`"), "{d:#?}");
    assert!(d.notes.iter().any(|n| n.ends_with("a `File` is made from a `Path`")), "{d:#?}");
    // a method that no type made from the receiver has keeps the general hint
    let src = src.replace("read_text", "read_texts");
    assert!(error_with(&src, "no method `read_texts`").hints()[0].starts_with("check the spelling"));
}

/// A handler applied to a function without an error clause whose sibling `try_f` has one (D218: `close` panics on its
/// rare failure, `try_close` returns it) names the sibling, and the fix calls it, keeping the handler.
#[test]
fn handled_calls_of_functions_with_a_try_form_call_the_try_form() {
    let src = "use std.fs::{ File, FsErr }\nu0 f(File g) !FsErr {\n g->close()!\n}\nu8 main() { 0 }\n";
    let d = error_with(src, "`!` can only be applied to a call of a fallible function");
    assert!(d.notes.iter().any(|n| n.starts_with("`close` has no error clause: its failure is rare")), "{d:#?}");
    assert!(d.labels.iter().any(|l| l.msg == "`try_close` is declared here: it returns the error instead"));
    let with_try = d.fixed(src);
    assert!(with_try.contains("g->try_close()!"), "{with_try}");
    ok(&with_try);
    // a free function: `io::readln` and `io::try_readln`
    let src = "use std.io\nu8 main() {\n l := io::readln() catch { return 1 }\n 0\n}\n";
    let fixed = fixed(src, "can only be applied to a call");
    assert!(fixed.contains("io::try_readln() catch"), "{fixed}");
}

/// An optional pattern tested against a call of a function whose `try_` sibling returns the optional (`io::readln()`
/// returns empty text at the end of the input, `io::try_readln()` returns `none`) names the sibling, and the fix
/// calls it with `!!`.
#[test]
fn optional_patterns_on_a_plain_form_call_the_try_form() {
    let src = "use std.io\nu8 main() {\n while some(l) = io::readln() { io::println(l) }\n 0\n}\n";
    let d = error_with(src, "expected `[char]`, found an optional pattern");
    assert!(d.labels.iter().any(|l| l.msg == "`try_readln` is declared here: it returns `?[char]`"), "{d:#?}");
    let with_try = d.fixed(src);
    assert!(with_try.contains("while some(l) = io::try_readln()!! {"), "{with_try}");
    ok(&with_try);
    // the overload with a prompt: the sibling with as many parameters is named
    let src = "use std.io\nu8 main() {\n while some(l) = io::readln(\"> \") { io::println(l) }\n 0\n}\n";
    let d = error_with(src, "expected `[char]`, found an optional pattern");
    let with_try = d.fixed(src);
    assert!(with_try.contains("while some(l) = io::try_readln(\"> \")!! {"), "{with_try}");
    ok(&with_try);
}

/// `x->f()` for a type that has only `try_f` (the handles of `sal`, which have no panicking `close`) names it, and
/// the fix calls it.
#[test]
fn arrow_calls_of_a_missing_function_with_a_try_form_name_it() {
    let src = "use sal.fs\nu0 f() !fs::FsErr {\n d := fs::open_dir(\".\")!\n d->close()!\n}\nu8 main() { 0 }\n";
    let d = error_with(src, "`->close` needs a function `close`");
    assert!(d.notes.iter().any(|n| n == "`Dir` has no `close`, only `try_close`, which returns the error of its rare failure"));
    ok(&d.fixed(src));
}
