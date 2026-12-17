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
    let tcx = TyCx::new(&program, &typed);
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

/// A link to shared-mutable storage may point into every root that holds the value: a `sync` variable (a local of
/// the value's type) and an object owned through either `*sync T` or `*mut sync T`, whichever of `&sync T` and
/// `&mut sync T` the link is.
#[test]
fn links_to_sync_storage_point_into_the_roots_of_the_value() {
    let src = "struct Cell(i64 v)
struct Other(i64 v)
               u0 read(&sync Cell c) {}
u0 write(&mut sync Cell c) {}
               u8 main() { sync Cell c = Cell(1)
 read(&c)
 mut *mut sync Cell p = new Cell(2)
 write(&mut *p)
               o := Other(3)
 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors());
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let types = || (0..typed.types.len()).map(|i| TyId(i as u32));
    let named = |name: &str| types().find(|t| tcx.ty_str(*t) == name).unwrap_or_else(|| panic!("no type `{name}`"));
    let cell = named("Cell");
    let shared: Vec<TyId> =
        types().filter(|t| matches!(rel.kind(*t), TyKind::Sync { inner, .. } if *inner == cell)).collect();
    assert_eq!(shared.len(), 2, "`sync Cell` and `mut sync Cell`");
    for link_target in &shared {
        let roots = rel.containers(*link_target);
        assert_eq!(roots, rel.containers(cell));
        assert!(roots.set.contains(&cell), "the `sync` variable");
        assert!(shared.iter().all(|s| roots.set.contains(s)), "the objects of both shared types");
        assert!(!roots.set.contains(&named("Other")));
        assert!(rel.inline_in(*link_target, cell));
    }
}

/// `inner_destructors` lists the destructors that run inside a value after its own: those of its fields and of the
/// objects it owns, and its own only if the value may own a value of its type.
#[test]
fn inner_destructors_run_inside_the_value() {
    let src = "struct Leaf(i32 v)\nimpl Leaf { @implicit pub u0 drop(Self self) {} }\n\
               struct Pair(Leaf a, *mut Leaf b)\nimpl Pair { @implicit pub u0 drop(Self self) {} }\n\
               struct Node(Leaf l, ?*mut Node next)\nimpl Node { @implicit pub u0 drop(Self self) {} }\n\
               struct Ptr(#mut Leaf p)\nstruct Link(&mut Leaf l)\nstruct Shared(&mut sync Leaf s)\n\
               u0 take(Ptr a, Link b, Shared c) {}\n\
               u8 main() { p := Pair(Leaf(1), new Leaf(2))\n n := Node(Leaf(3), none)\n 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let def = |name: &str| program.defs.iter().find(|(_, d)| d.name == name).expect("struct").0;
    let ty = |name: &str| {
        let types = (0..typed.types.len()).map(|i| TyId(i as u32));
        types.into_iter().find(|t| matches!(rel.kind(*t), TyKind::Struct { def: d, .. } if *d == def(name))).expect("type")
    };
    let dtor = |name: &str| typed.implicit_destructor(def(name)).expect("destructor");
    assert!(rel.inner_destructors(ty("Leaf")).is_empty());
    assert_eq!(rel.inner_destructors(ty("Pair")), [dtor("Leaf")].into());
    assert_eq!(rel.inner_destructors(ty("Node")), [dtor("Leaf"), dtor("Node")].into());
    assert_eq!(rel.destructors(ty("Pair")), [dtor("Leaf"), dtor("Pair")].into());
    // what a destructor may reach outside the value it is given
    assert!(rel.reaches_outside(ty("Link")));
    assert!(!rel.reaches_outside(ty("Pair")) && !rel.reaches_outside(ty("Shared")), "owned or shared storage only");
    assert!(!rel.reaches_outside(ty("Ptr")), "a raw pointer was made from a link, which escaped");
}
