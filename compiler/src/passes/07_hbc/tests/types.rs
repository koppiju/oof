//! Type-level relations: the inverse indices of inline containment and ownership reachability.

use super::*;
use super::super::types::TySet;
use crate::datastructures::types::ty::{TyId, TyKind};

/// `containers` and `owning_roots` agree with their definitions (`inline_in`, `owns_star`) on every type of a
/// program with owners, growable arrays, optionals, enums and generic code.
#[test]
fn inverse_relations_agree_with_their_definitions() {
    let src = "struct Leaf(i32 v)\nstruct Node(*mut Leaf leaf, [*mut Node] kids, ?*Leaf spare)\n\
               enum Shape(Dot, Box(*Node n))\nstruct Pair[T](T a, [T] rest)\n\
               u8 main() { p := Pair(Shape::Dot, new [Shape])\n \
               n := new Node(new Leaf(1), new [*mut Node], none)\n 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let tcx = TyCx { program: &program, typed: &typed };
    let rel = TypeRel::new(&tcx);
    let types: Vec<TyId> = (0..typed.types.len()).map(|i| TyId(i as u32)).collect();
    for &u in &types {
        if matches!(rel.kind(u), TyKind::Param { .. }) {
            continue;
        }
        let containers = types.iter().copied().filter(|r| rel.inline_in(u, *r)).collect();
        assert_eq!(rel.containers(u), TySet { all: false, set: containers }, "containers of {u:?}");
        let owners = types.iter().copied().filter(|r| rel.owns_star(*r).intersects(&TySet::one(u))).collect();
        assert_eq!(rel.owning_roots(&TySet::one(u)), TySet { all: false, set: owners }, "owners of {u:?}");
    }
    assert_eq!(rel.owning_roots(&TySet::default()), TySet::default());
    assert!(rel.owning_roots(&TySet::all()).all);
}
