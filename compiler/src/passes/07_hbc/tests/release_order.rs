//! Release order: a link that ends where it is copied is released after the copy is counted.

use super::*;
use crate::datastructures::ir::mir::{RtOpKind, StatementKind};

/// The task destroys the `sync` object while `main` passes its link `l` on: the last use of `l` copies it into the
/// argument of `fill`.
const TASK_DESTROYS: &str = "
struct Box([i64] items)
u0 drop_box(*mut sync Box p) { }
u0 fill(&mut sync Box l) { lock *l as mut x { x.items.push(1) } }
u8 main() {
    *mut sync Box p = new Box(new [i64])
    &mut sync Box l = &mut *p
    t := thread::spawn drop_box(p)
    fill(l)
    t->join()
    0
}
";

/// The kinds of the statements of `main` that change link counts, in order: `retain`, or `end` for the destruction
/// of a local.
fn count_updates(out: &Out) -> Vec<&'static str> {
    let body = &out.mir.bodies[&out.def("main")];
    body.blocks
        .iter()
        .flat_map(|bb| &bb.statements)
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::Retain { .. }) => Some("retain"),
            StatementKind::DestroyGroup { check: None, .. } => Some("end"),
            _ => None,
        })
        .collect()
}

#[test]
fn link_is_released_after_its_copy_is_counted() {
    for mode in [HbcMode::Optimized, HbcMode::Full] {
        let out = run_in_mode(TASK_DESTROYS, mode);
        assert!(out.errors().is_empty(), "{:?}", out.errors());
        // `l` is counted, then its copy in the argument, and only then is `l` released
        assert_eq!(count_updates(&out)[..3], ["retain", "retain", "end"], "{mode:?}");
    }
}
