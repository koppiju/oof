//! Pinned windows: which chains of calls net the count updates of the root their link points to.

use super::*;
use crate::datastructures::ir::mir::PinWindow;
use crate::datastructures::layout::Metadata;

/// A recency list made of links (the shape of an LRU cache) and a buffer that owns its entries.
const RECENCY: &str = "
struct Entry(i64 key, ?&mut Entry newer, ?&mut Entry older)
struct Recency(?&mut Entry newest, ?&mut Entry oldest)
impl Recency {
    u0 mut.unlink(&mut Entry e) {
        if some(o) = e.older { o.newer = e.newer } else { this.oldest = e.newer }
        if some(n) = e.newer { n.older = e.older } else { this.newest = e.older }
        e.newer = none
        e.older = none
    }
    u0 mut.link_front(&mut Entry e) {
        e.older = this.newest
        e.newer = none
        if some(n) = this.newest { n.newer = some(e) } else { this.oldest = some(e) }
        this.newest = some(e)
    }
}
u0 drop_last(&mut [*mut Entry] xs) { discard xs.pop() }
";

/// The program with the method `f` of `Recency`, whose body `body` may use `e: &mut Entry` and
/// `xs: &mut [*mut Entry]`.
fn program(body: &str) -> String {
    format!(
        "{RECENCY}impl Recency {{
    u0 mut.f(&mut Entry e, &mut [*mut Entry] xs) {{
        {body}
    }}
}}
u8 main() {{
    mut r := Recency(none, none)
    mut xs := new [*mut Entry]
    xs.push(new Entry(0, none, none))
    xs.push(new Entry(1, none, none))
    r.link_front(&mut *xs[0])
    r.link_front(&mut *xs[1])
    r.f(&mut *xs[0], &mut xs)
    r.unlink(&mut *xs[0])
    r.unlink(&mut *xs[1])
    discard xs.pop()
    discard xs.pop()
    0
}}
"
    )
}

/// The windows of the function `f`.
fn windows(o: &Out, f: &str) -> Vec<PinWindow> {
    o.mir.bodies[&o.def(f)].pinned.clone()
}

#[test]
fn a_chain_of_calls_on_one_entry_is_a_window() {
    let o = run(&program("this.unlink(e)\n        this.link_front(e)"));
    let w = windows(&o, "f");
    assert_eq!(w.len(), 1, "unlink and link_front receive the same link: {w:?}");
    assert_ne!(w[0].first, w[0].last, "the window spans both calls");
    assert!(windows(&o, "unlink").is_empty() && windows(&o, "main").is_empty(), "no other chain receives one link");
}

#[test]
fn no_window_without_pins() {
    let src = program("this.unlink(e)\n        this.link_front(e)");
    let o = run_with(&src, super::super::Settings { pins: false, ..HbcMode::Optimized.into() });
    assert!(windows(&o, "f").is_empty());
    let headers = run_with(&src, super::super::Settings { metadata: Metadata::Header, ..HbcMode::Optimized.into() });
    assert!(windows(&headers, "f").is_empty(), "with headers the runtime does not count by address");
}

#[test]
fn a_destruction_between_the_calls_ends_the_chain() {
    // the entry popped and destroyed between the calls is checked: its count must be exact there
    let o = run(&program("this.unlink(e)\n        discard xs.pop()\n        this.link_front(e)"));
    assert!(windows(&o, "f").is_empty());
}

#[test]
fn a_callee_that_destroys_an_entry_ends_the_chain() {
    let o = run(&program("this.unlink(e)\n        drop_last(xs)\n        this.link_front(e)"));
    assert!(windows(&o, "f").is_empty(), "`drop_last` may destroy the pinned entry");
}

#[test]
fn a_single_call_is_no_window() {
    let o = run(&program("this.unlink(e)"));
    assert!(windows(&o, "f").is_empty(), "nothing to net across one call");
}
