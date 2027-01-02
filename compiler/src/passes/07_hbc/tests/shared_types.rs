//! The types of the roots that several threads may access at the same time (`concurrency::shared_types`).

use super::*;
use super::super::concurrency::shared_types;

/// Items, slots with an item in them, and boxes with a slot: links to an item may count at each of them, and links to
/// an `Other` at a box. Items are moved: a guard that starts a task would get a copy of a copied one.
const TYPES: &str = "@affine struct Item(i64 n)\nstruct Other(i32 n)\nstruct Slot(i64 k, Item item)\n\
                     struct Box(Slot slot, Other other)\nenum State(Full(Item item), Empty)\n\
                     struct Room(u8 k, State state)\ni64 read(&Item i) { i.n }\n";

/// Which of the types named `names` are shared in the program `src` (after [`TYPES`]).
fn shared_of<'n>(src: &str, names: &[&'n str]) -> Vec<&'n str> {
    let o = run(&format!("{TYPES}{src}"));
    let tcx = TyCx::new(&o.program, &o.typed);
    let shared: Vec<String> = shared_types(&tcx, &o.mir.bodies).iter().map(|t| tcx.ty_str(*t)).collect();
    names.iter().copied().filter(|n| shared.iter().any(|s| s == n)).collect()
}

const NAMES: [&str; 6] = ["Item", "Slot", "Box", "State", "Room", "Other"];

/// A variable is a root of its own: no value around it can be counted.
#[test]
fn a_variable_shares_its_type_and_the_types_in_it() {
    let whole = "u8 main() { b := Box(Slot(1, Item(2)), Other(3))\n i := Item(1)\n \
                 t := thread::spawn { read(&i) }\n discard t->join()\n 0 }";
    assert_eq!(shared_of(whole, &NAMES), ["Item"]);
    let around = "u8 main() { s := Slot(1, Item(2))\n t := thread::spawn { read(&s.item) }\n discard t->join()\n 0 }";
    assert_eq!(shared_of(around, &NAMES), ["Item", "Slot"]);
}

/// The binding of a guard stands for a part of the matched value, so a task counts its links at whatever holds it.
#[test]
fn a_matched_part_shares_the_types_around_it() {
    let src = "u8 main() { b := Box(Slot(1, Item(2)), Other(3))\n r := new Room(1, State::Full(Item(2)))\n \
               match r.state { State::Full(i) if { t := thread::spawn { read(&i) }\n t->join() == 2 } => 0, _ => 1 } }";
    assert_eq!(shared_of(src, &NAMES), ["Item", "Slot", "Box", "State", "Room", "Other"]);
}
