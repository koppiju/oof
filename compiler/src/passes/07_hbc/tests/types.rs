//! The relations between types that the analyses share (`TypeRel`).

use super::*;
use crate::datastructures::types::ty::{TyId, TyKind};

/// A link to shared-mutable storage may point into every root that holds the value: a `smu` variable (a local of
/// the value's type) and an object owned through `*smu T`.
#[test]
fn links_to_smu_storage_point_into_the_roots_of_the_value() {
    let o = run("struct Cell(i64 v)\nstruct Other(i64 v)\nu0 read(&smu Cell c) {}\n\
                 u8 main() { smu Cell c = Cell(1)\n read(&c)\n mut *smu Cell p = new Cell(2)\n read(&*p)\n \
                 o := Other(3)\n 0 }");
    let tcx = TyCx { program: &o.program, typed: &o.typed };
    let rel = TypeRel::new(&tcx);
    let types = || (0..o.typed.types.len()).map(|i| TyId(i as u32));
    let named = |name: &str| types().find(|t| tcx.ty_str(*t) == name).unwrap_or_else(|| panic!("no type `{name}`"));
    let (cell, shared) = (named("Cell"), named("smu Cell"));
    assert!(matches!(rel.kind(shared), TyKind::Smu(inner) if *inner == cell));
    let roots = rel.containers(shared);
    assert_eq!(roots, rel.containers(cell));
    assert!(roots.set.contains(&cell), "the `smu` variable");
    assert!(roots.set.contains(&shared), "the object behind `*smu Cell`");
    assert!(!roots.set.contains(&named("Other")));
    assert!(rel.inline_in(shared, cell));
}
