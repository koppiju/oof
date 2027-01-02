//! Control flow and `match`.

use super::*;

// ------------------------------------------------------------------------------------------------
// control flow
// ------------------------------------------------------------------------------------------------

#[test]
fn if_expressions() {
    ok_main("u1 c = true\nu32 m = if c { 1 } else { 2 }\nx := if c { 1u8 } else { 2 }");
    err_main("u1 c = true\nu32 w = if c { 1 }", "an `if` without `else` is `none` when its condition does not hold");
    err_main("u1 c = true\nx := if c { 1 } else { true }", "incompatible types");
    err_main("if 1 { }", "expected `u1`");
}

#[test]
fn loops_and_breaks() {
    let t = ok_main(
        "u32 first = loop { u32 x = 4; if x % 2 == 0 { break x } }\ny := loop { break 5 }\nfor i in 0..10 { for j in 0..10 { if j == 3 { continue } if i == 5 { break } } }\nmut n := 3\nwhile n > 0 { n -= 1 }",
    );
    assert_eq!(local_ty(&t, "y"), "i32");
    err_main("while true { break 1 }", "`break` with a value is only allowed in `loop`");
    err_main("break", "`break` outside of a loop");
    err_main("x := loop { if true { break 1 } break true }", "an earlier `break` of this loop has type");
    err_main("while true { 5 }", "the body of a `while` or `loop` must have type `u0`");
}

#[test]
fn for_loops() {
    let t = ok_main(
        "[u32; 4] a = [1, 2, 3, 4]\nmut u32 total = 0\nfor i in 0..a.len { total += a[i] }\nfor x in &a { total += *x }\nfor y in a { total += y }\nfor u8 k in 0..=10 { }\nmut [u32] v = new [u32]\nfor e in &mut v { *e = 0 }\nfor c in 'a'..='z' { }\n[]u32 s = &a\nfor q in s { total += q }\nfor &r in s { total += *r }",
    );
    let b = main_body(&t);
    let x = b.locals.iter().find(|l| l.name == "x").unwrap();
    assert_eq!(ty_name(&t, x.ty), "&u32");
    assert_eq!(local_ty(&t, "e"), "&mut u32");
    assert_eq!(local_ty(&t, "k"), "u8");
    assert_eq!(local_ty(&t, "c"), "char");
    err_main("for x in 5 { }", "cannot iterate over a value of type `i32`");
    err_main("[u32; 2] a = [1, 2]\nfor x in &mut a { }", "cannot iterate mutably");
    err_main("for x in 0.. { }", "needs both bounds");
    err_main("for x in 0.0..1.0 { }", "the bounds of a range must be integers or characters, found `f64`");
}

/// D94: the binder says how the loop variable gets the elements; over an owning container, copy elements are copied
/// (the container stays usable) and move elements are moved out of the consumed container.
#[test]
fn for_loop_binders() {
    let src = "@linear struct T(u32 n)\nimpl T { u32 .get() { this.n }\n u0 drop(Self self) {} }\nu8 main() {\n";
    let t = ok(&format!(
        "{src}mut ts := new [T(1), T(2)]\nfor &t in ts {{ u32 a = t.get() }}\nfor &mut m in ts {{ m.n = 3 }}\n\
         for &mut T w in ts {{ w.n = 4 }}\nfor v in ts {{ v->drop() }}\nmut xs := new [1u32]\nfor x in xs {{ xs.push(x) }}\n\
         for mut y in xs {{ y += 1 }}\no := new [5u32, 6]\nfor z in o {{ }}\n0\n}}"
    ));
    // (struct types are rendered as `struct` here)
    let tys =
        [("t", "&struct"), ("m", "&mut struct"), ("w", "&mut struct"), ("v", "struct"), ("x", "u32"), ("z", "u32")];
    for (name, ty) in tys {
        assert_eq!(local_ty(&t, name), ty, "{name}");
    }
    let iters: Vec<&ForIter> = main_body(&t)
        .exprs
        .iter()
        .filter_map(|e| match &e.kind {
            ExprKind::For { iter, .. } => Some(iter),
            _ => None,
        })
        .collect();
    assert!(matches!(iters[3], ForIter::Consume { .. }));
    assert!(matches!(iters[4], ForIter::Elements { access: ElemAccess::Copy, .. }));
    err_main("xs := new [1u32]\nfor &mut x in xs { }", "cannot iterate mutably over this place");
    err_main("[]u32 s = &[1, 2]\nfor &mut x in s { }", "cannot iterate mutably over the elements of `[]u32`");
    let moved = fixed("u0 f([]Future[u32] s) { for p in s { } }\nu8 main() { 0 }", "cannot move the elements");
    assert_eq!(moved, "u0 f([]Future[u32] s) { for &p in s { } }\nu8 main() { 0 }");
    assert_eq!(fixed("u8 main() { for &i in 0..3 { }\n0 }", "cannot link"), "u8 main() { for i in 0..3 { }\n0 }");
    err_main("xs := new [1u32]\nfor &x in &xs { }", "the iterand `&a` already links to the elements");
}

/// A loop evaluates its sequence once: it holds a link to a sequence that the body could replace, move or free (or a copy of
/// a slice), and reads the others in place, without a link that a check may be needed for.
#[test]
fn loops_hold_sequences_that_may_change() {
    let types = "struct Row([i64] c)\nstruct T(*mut Row row, [i64] own, &[i64] l, []i64 s)\n[i64; 2] G = [1, 2]\n";
    let held = |seq: &str| {
        let t = ok(&format!(
            "{types}u0 f(&mut T t, &[i64] p, []i64 q, [[i64]] g, T v) {{ mut &[i64] ml = p\nmut []i64 ms = q\nmut T mv = v\n\
             mut usize i = 0\nfor &x in {seq} {{ discard *x }} }}\nu8 main() {{ 0 }}"
        ));
        let mut loops = t.bodies.values().flat_map(|b| b.exprs.iter().map(move |e| (b, e))).filter_map(|(b, e)| match &e.kind {
            ExprKind::For { iter: ForIter::Elements { seq, .. }, .. } => Some((b, b.expr(*seq))),
            _ => None,
        });
        let (b, seq) = loops.next().expect("the loop");
        match seq.kind {
            ExprKind::Deref(link) => matches!(b.expr(link).kind, ExprKind::Link { .. }),
            ExprKind::Slice { .. } => true,
            _ => false,
        }
    };
    for seq in ["g[i]", "g[0]", "t.row.c", "mv.row.c", "t.l", "mv.l", "t.s", "ml", "ms", "mv.s"] {
        assert!(held(seq), "`{seq}` may change");
    }
    for seq in ["t.own", "p", "q", "g", "v.row.c", "v.l", "v.s", "mv.own", "G"] {
        assert!(!held(seq), "`{seq}` stays the same");
    }
}

/// D94: leaving a consuming loop over linear elements early would destroy the elements not reached yet.
#[test]
fn consuming_loops_over_linear_elements_are_not_left_early() {
    let spawn = "ps := for i in 0..3 { thread::spawn { i } }\n";
    ok_main(&format!("{spawn}mut s := 0\nfor p in ps {{ s += p->join()\n if s > 1 {{ continue }} }}"));
    err_labeled(
        &format!("u8 main() {{\n{spawn}mut s := 0\nfor p in ps {{ s += p->join()\n if s > 1 {{ break }} }}\n0\n}}"),
        "the loop is left here before it has consumed every element",
        &["the loop moves the elements of type `Future[i32]` out of this one by one"],
    );
    err(
        &format!("u8 main() {{\n{spawn}for p in ps {{ discard p->join()\n return 1 }}\n0\n}}"),
        "while some(x) = a.pop()",
    );
    // a nested loop's `break` leaves only the nested loop; affine elements may be destroyed
    ok_main(&format!("{spawn}for p in ps {{ discard p->join()\n for i in 0..2 {{ break }} }}"));
    ok_main("ns := new [new 1u32, new 2u32]\nfor n in ns { if *n > 1 { break } }");
}

/// Untyped range bounds take their type from the uses of the loop variable, defaulting to `i32`.
#[test]
fn for_range_type_inferred_from_uses() {
    let t = ok_main("[u32; 3] a = [1, 2, 3]\nmut u32 s = 0\nfor i in 0..3 { s += a[i] }\nfor j in 0..3 { }");
    assert_eq!(local_ty(&t, "i"), "usize");
    assert_eq!(local_ty(&t, "j"), "i32");
    let t = ok_main("for k in 0..3 { u8 b = k }");
    assert_eq!(local_ty(&t, "k"), "u8");
    err_main("for i in 0..300 { u8 b = i }", "does not fit in `u8`");
}

// ------------------------------------------------------------------------------------------------
// match
// ------------------------------------------------------------------------------------------------

#[test]
fn match_on_ints_bools_chars() {
    ok(
        "[]char f(i32 n) { match n { 0 => \"zero\", x if x % 2 == 0 => \"even\", -5..-1 => \"neg\", _ => \"odd\" } }\nu8 main() { 0 }",
    );
    ok("u8 f(u1 b) { match b { true => 1, false => 0 } }\nu8 main() { 0 }");
    err(
        "u8 f(char c) { match c { 'a'..='z' => 1, 'A'..='Z' => 2 } }\nu8 main() { 0 }",
        "non-exhaustive match: `'\\x00'` not covered",
    );
    ok("u8 f(u8 c) { match c { 0..=127 => 1, 128..=255 => 2 } }\nu8 main() { 0 }");
    err("u8 f(u1 b) { match b { true => 1 } }\nu8 main() { 0 }", "`false` not covered");
    err("u8 f(i32 n) { match n { true => 1, _ => 2 } }\nu8 main() { 0 }", "mismatched types");
    err("u8 f(u8 n) { match n { 300 => 1, _ => 2 } }\nu8 main() { 0 }", "does not fit in `u8`");
    err("u8 f(i32 n) { match n { x | y => 1 } }\nu8 main() { 0 }", "cannot bind variables");
}

#[test]
fn match_unreachable_arm_warning() {
    let (_, diags) = check("u8 f(u1 b) { match b { _ => 1, true => 2 } }\nu8 main() { 0 }");
    assert!(!diags.has_errors());
    assert!(diags.list.iter().any(|d| d.severity == Severity::Warning && d.msg.contains("unreachable match arm")));
}

#[test]
fn match_on_enums() {
    let src = "@copy enum Color(Red, Green, Blue)\n";
    ok(&format!(
        "{}[]char name(Color c) {{ match c {{ Color::Red => \"red\", Color::Green => \"green\", Color::Blue => \"blue\" }} }}\nu8 main() {{ 0 }}",
        src
    ));
    err(
        &format!("{}u8 f(Color c) {{ match c {{ Color::Red => 1, Color::Green => 2 }} }}\nu8 main() {{ 0 }}", src),
        "`Color::Blue` not covered",
    );
    ok(&format!("{}u8 f(Color c) {{ match c {{ Color::Red | Color::Green => 1, _ => 2 }} }}\nu8 main() {{ 0 }}", src));
    ok(&format!(
        "{}impl Color {{ u8 .code() {{ match *this {{ Self::Red => 1, _ => 0 }} }} }}\nu8 main() {{ 0 }}",
        src
    ));
}

#[test]
fn match_on_optionals_and_binding_modes() {
    let src = "struct Node(i32 value, ?*Node next)\n";
    let t = ok(&format!("{}i32 f(&?*Node r) {{ if some(n) = r {{ n.value }} else {{ 0 }} }}\nu8 main() {{ 0 }}", src));
    // matching a link to an optional binds a link to the owner's target
    let has_link_binding = t.bodies.values().any(|b| {
        b.pats.iter().any(|p| matches!(p.kind, PatKind::Binding { mode: BindingMode::Link { mutable: false, .. }, .. }))
    });
    assert!(has_link_binding);
    let t = ok(&format!(
        "{}u8 main() {{ mut ?*Node head = none; match head {{ some(n) => {{ x := n }}, none => {{}} }} 0 }}",
        src
    ));
    let moves = main_body(&t).pats.iter().any(|p| matches!(p.kind, PatKind::Binding { mode: BindingMode::Value, .. }));
    assert!(moves);
    err(
        &format!("{}u8 f(?u32 o) {{ match o {{ some(5) => 1, none => 0 }} }}\nu8 main() {{ 0 }}", src),
        "`some(0)` not covered",
    );
    ok(
        "u8 f(? ?u1 o) { match o { none => 0, some(none) => 1, some(some(true)) => 2, some(some(false)) => 3 } }\nu8 main() { 0 }",
    );
    // a move-type payload matched through a link is bound in place (D121)
    ok("struct P(*u32 a)\nu8 f(&?P r) { if some(p) = r { 1 } else { 0 } }\nu8 main() { 0 }");
}

/// D12: an optional place reached through a link (`*l`) is matched by transfer; a link to an optional binds links.
#[test]
fn match_through_link_transfers_or_links() {
    let src = "struct Node(i32 value, ?*mut Node next)\n";
    let t = ok(&format!(
        "{}u8 main() {{ mut ?*mut Node h = none\n&mut ?*mut Node head = &mut h\n\
         if some(mut old) = *head {{ }}\nif some(l) = head {{ l.value = 1 }}\n0 }}",
        src
    ));
    assert_eq!(local_ty(&t, "old"), "*mut struct");
    assert_eq!(local_ty(&t, "l"), "&mut struct");
    // a read-only owner is bound as an immutable link, also through a mutable link
    let t = ok(&format!(
        "{}u8 main() {{ mut ?*Node h = none\n&mut ?*Node head = &mut h\nif some(l) = head {{ }}\n0 }}",
        src
    ));
    assert_eq!(local_ty(&t, "l"), "&struct");
    let t = ok(&format!("{}u8 main() {{ ?*Node h = none\n&?*Node r = &h\nif some(n) = r {{ }}\n0 }}", src));
    assert_eq!(local_ty(&t, "n"), "&struct");
    // moving out through an immutable link is impossible
    err(
        &format!("{}i32 f(&?*Node r) {{ if some(n) = *r {{ n.value }} else {{ 0 }} }}\nu8 main() {{ 0 }}", src),
        "cannot move the value of the move type `*Node` out of this place: it is reached through the immutable link",
    );
    // copy payloads are copied either way
    ok("i32 f(&?i32 r) { if some(x) = *r { x } else if some(y) = r { y } else { 0 } }\nu8 main() { 0 }");
}

/// Branch and `break` mismatches name every branch, and the `break` that decided the loop's type (D87).
#[test]
fn branch_mismatches_name_the_branches() {
    let src = "u8 main() {\n c := true\n x := if c { 1 } else { false }\n 0 }";
    let d = error_with(src, "`if` and `else` have incompatible types");
    assert_eq!(d.labels_by_line(src), vec!["3: this branch has type `integer literal`", "3: this branch has type `u1`"]);
    assert!(!d.hints().is_empty());
    let src = "u8 main() {\n mut i := 0\n x := loop {\n if i > 2 { break 1 }\n i += 1\n break true }\n 0 }";
    let d = error_with(src, "an earlier `break` of this loop");
    assert_eq!(d.labels_by_line(src), vec!["4: this `break` gives the loop the type `integer literal`"]);
    let src = "u8 main() {\n o := some(1)\n match o {\n some(x) => 1,\n some(x) | none => 2 }\n 0 }";
    let d = error_with(src, "the alternatives of `|` cannot bind variables");
    assert!(d.hints()[0].starts_with("match the alternatives in separate arms"), "{:?}", d.hints());
}

/// A name bound twice in a pattern names the first binding.
#[test]
fn duplicate_pattern_bindings_name_the_first_one() {
    let src = "@copy struct P(i32 a, i32 b)\n@linear enum E(Two(i32, i32))\nu8 main() {\n e := E::Two(1, 2)\n \
               match e {\n E::Two(x, x) => 1 }\n 0 }";
    let d = error_with(src, "`x` is bound more than once");
    assert_eq!(d.labels_by_line(src), vec!["6: `x` is first bound here"]);
}

/// D173: a binding that holds a value taken out of a place is changed: the error suggests matching a mutable link to
/// the place, never `mut e` alone (the warning about lost changes is a lint, `tests/lints.rs`).
#[test]
fn changes_of_values_taken_out_of_places() {
    let table = "@affine struct Slot(u32 count)\nstruct Table(?Slot slot)\nimpl Table {\n";
    let src = |body: &str| format!("{table}    u0 mut.bump() {{ {body} }}\n}}\nu8 main() {{ 0 }}");
    err_labeled(
        &src("if some(e) = this.slot { e.count += 1 }"),
        "hint: match a mutable link to change the value in place: `&mut this.slot`",
        &["`e` holds the value moved out of `this.slot`", "the pattern moves the matched value out of this place"],
    );
    let (_, diags) = check(&src("if some(e) = &mut this.slot { e.count += 1 }"));
    assert!(diags.list.is_empty(), "{:?}", diags.list);
    // a copied value: through the link, `mut` is needed, too
    let copied = |body: &str| src(body).replace("@affine ", "");
    err_labeled(
        &copied("if some(e) = this.slot { e.count += 1 }"),
        "hint: match a mutable link and bind `mut e` to change the value in place: `&mut this.slot` (with `mut e` alone, only \
         the copy changes)",
        &["`e` is a copy of the value in `this.slot`", "the pattern copies the matched value out of this place"],
    );
    err(&copied("if some(e) = &mut this.slot { e.count += 1 }"), "hint: declare the variable `mut`: `mut e`");
    let (_, diags) = check(&copied("if some(mut e) = &mut this.slot { e.count += 1 }"));
    assert!(diags.list.is_empty(), "{:?}", diags.list);
}

#[test]
fn unreachable_has_type_never() {
    // an arm, an `else` branch and a tail of any type
    ok("i32 op(char c) { match c { '+' => 1, '-' => 2, _ => unreachable(\"only + and -\") } }\nu8 main() { 0 }");
    ok("u32 f(u1 b) { if b { 1 } else { unreachable } }\nu8 main() { 0 }");
    ok("[]u8 f() { unreachable }\nu8 main() { 0 }");
    ok_main("x := if true { 1u32 } else { unreachable }");
    // the reason is kept for the check
    let t = ok("u32 f() { unreachable(\"why\") }\nu8 main() { 0 }");
    let reasons: Vec<&Option<String>> = t.bodies.values().flat_map(|b| &b.exprs).filter_map(|e| match &e.kind {
        ExprKind::Unreachable(r) => Some(r),
        _ => None,
    }).collect();
    assert_eq!(reasons, [&Some("why".to_string())]);
}

#[test]
fn unreachable_is_not_a_side_effect_free_condition() {
    err_main("assume unreachable", "contains control flow");
}
