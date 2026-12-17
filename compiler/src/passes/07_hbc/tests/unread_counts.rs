//! Unread counts: the link target types whose releases code generation leaves out.

use super::*;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::Settings;
use crate::passes::hbc::lifetime::unread_link_targets;
use crate::passes::hbc::types::{TySet, TypeRel};

/// A list whose nodes link to their predecessors (`B`, proven), and objects that a holder in the heap links to
/// (`A`): `main` overwrites the owner of an `A` while the holder may link to it, so that destruction stays checked.
const TWO_TYPES: &str = "struct A(i64 v)\n\
    struct B(i64 v, ?*mut B next, ?&mut B prev)\n\
    struct Holder(?&A seen)\n\
    u0 look(&mut Holder h, &A a) { h.seen = some(a) }\n\
    u0 push(&mut ?*mut B head, i64 v) { node := new B(v, none, none)\n\
    if some(old) = *head { old.prev = some(&mut *node)\n node.next = some(old) }\n *head = some(node) }\n\
    i64 last(&B b) { l := b\n l.v }\n";

/// A program over [`TWO_TYPES`]: with `checked`, the `A` is overwritten while the holder exists.
fn two_types(checked: bool) -> String {
    let overwrite = if checked { "a = new A(2)\n" } else { "" };
    format!(
        "{TWO_TYPES}u8 main() {{ mut ?*mut B list = none\n push(&mut list, 1)\n push(&mut list, 2)\n\
         if some(b) = &list {{ discard last(b) }}\n\
         mut a := new A(1)\n h := new Holder(none)\n look(&mut *h, &*a)\n h.seen = none\n {overwrite}i64 k = a.v\n 0 }}"
    )
}

impl Out {
    /// Whether the releases of the links to the type `name` are left out.
    fn unread(&self, name: &str) -> bool {
        let tcx = TyCx::new(&self.program, &self.typed);
        let ty = (0..self.typed.types.len() as u32).map(TyId).find(|t| tcx.ty_str(*t) == name);
        self.hbc.headers.unread_link_target(ty.unwrap_or_else(|| panic!("no type `{name}`")))
    }
}

#[test]
fn links_of_a_program_without_count_readers_are_unread() {
    let o = run(&two_types(false));
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    assert!(o.unread("A") && o.unread("B"));
}

#[test]
fn links_into_checked_roots_keep_their_releases() {
    // the overwrite of `a` reads the count of an `A`: the links to an `A` are released, those to a `B` are not
    let o = run(&two_types(true));
    assert!(!o.all_proven("main", RtKind::LifetimeCheck));
    assert!(!o.unread("A"));
    assert!(o.unread("B"));
}

#[test]
fn links_to_inline_parts_of_checked_roots_keep_their_releases() {
    // a `&i64` may point into an `A`, whose count the check reads; no root that holds a `B` inline is read
    let o = run(&two_types(true));
    assert!(!o.unread("i64"));
}

#[test]
fn the_setting_keeps_every_release() {
    let settings = Settings { unread_counts: false, ..per_analysis(HbcMode::Optimized) };
    let o = run_with(&two_types(false), settings);
    assert!(!o.unread("A") && !o.unread("B"));
}

#[test]
fn full_mode_keeps_every_release() {
    let o = run_in_mode(&two_types(false), HbcMode::Full);
    assert!(!o.unread("A") && !o.unread("B"));
}

#[test]
fn a_remaining_retain_keeps_the_releases_of_its_links() {
    // (taken alone, without the roots that are read: the retain of the link stored in the holder stays in `look`,
    // so the links to an `A` keep their releases whatever is read)
    let o = run(&two_types(true));
    let tcx = TyCx::new(&o.program, &o.typed);
    let rel = TypeRel::new(&tcx);
    let unread = unread_link_targets(&rel, &o.mir.bodies, &TySet::default());
    let names: Vec<String> = unread.iter().map(|t| tcx.ty_str(*t)).collect();
    assert!(!names.contains(&"A".to_string()), "{names:?}");
    assert!(names.contains(&"B".to_string()), "{names:?}");
}

#[test]
fn a_kept_retain_does_not_keep_the_retains_of_other_types() {
    // the retain of the link stored in the holder stays for the check on `A`; its root types and those of the
    // links to a `B` share only generic stand-ins, which no root of the program has
    let o = run(&two_types(true));
    assert!(!o.all_proven("look", RtKind::LinkCount));
    assert!(o.all_proven("push", RtKind::LinkCount));
    assert!(o.all_proven("last", RtKind::LinkCount));
}
