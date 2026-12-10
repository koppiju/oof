//! Values that move into shared-mutable storage are unlinked (`sync_moves`): where the isolation checks `T` are
//! inserted, which of them the lifetime analysis proves, and the errors.

use super::*;

const DATA: &str = "struct Item(i64 id, [u8] name)\nstruct Data([i64] items, [Item] list, i64 n)\n\
                    sync Data shared = Data(new [i64], new [Item], 0)\n";

fn checked(body: &str) -> Out {
    run(&format!("{DATA}{body}"))
}

/// The descriptions of the isolation checks of the function `f`, in id order.
fn moves(o: &Out, f: &str) -> Vec<String> {
    let d = o.def(f);
    let entries = o.hbc.table.entries.iter().filter(|e| e.info.id.item == d && e.info.id.kind == RtKind::IsolationCheck);
    entries.map(|e| e.info.description.trim_start_matches("isolation check: ").to_string()).collect()
}

#[test]
fn a_link_used_after_the_move_is_an_error_with_all_locations() {
    let o = checked(
        "u8 main() { mut [i64] y = [1, 2]\n l := &y[0]\n lock shared as mut d { d.items = y }\n i64 v = *l\n 0 }",
    );
    let error = "moving `y` into the `sync` storage locked as `d`, but `l` may still link into it and is used afterwards";
    assert_eq!(o.errors(), [error]);
    let d = &o.hbc.diags[0];
    let labels: Vec<&str> = d.labels.iter().map(|l| l.msg.as_str()).collect();
    for expected in [
        "moving `y` into the `sync` storage locked as `d`",
        "`d` is bound here: its block holds the lock of the `sync` storage",
        "`l` gets its link here",
        "the link in `l` is still used here",
    ] {
        assert!(labels.contains(&expected), "{expected}: {labels:?}");
    }
    assert!(d.notes.iter().any(|n| n.contains("would reach it without the lock, a data race")), "{:?}", d.notes);
    assert!(d.notes.iter().any(|n| n.contains("use `l` only before the value moves into the `sync` storage")));
}

#[test]
fn a_value_without_live_links_moves_without_a_check() {
    // built in place, and a link that ended before the move
    let o = checked(
        "u8 main() { mut [i64] y = [1, 2]\n l := &y[0]\n i64 v = *l\n\
         lock shared as mut d { d.items = y\n d.list.push(Item(v, [1u8])) }\n 0 }",
    );
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(
        moves(&o, "main"),
        ["moving `y` into the `sync` storage locked as `d`", "moving a temporary value into the `sync` storage locked as `d`"]
    );
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    assert!(!o.remaining_ops("main").contains(&RtKind::IsolationCheck));
}

#[test]
fn a_value_of_the_callers_keeps_its_check() {
    let o = checked(
        "u0 store([i64] y) { lock shared as mut d { d.items = y } }\n\
         u8 main() { [i64] y = [1, 2]\n l := &y[0]\n store(y)\n i64 v = *l\n 0 }",
    );
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(moves(&o, "store"), ["moving `y` into the `sync` storage locked as `d`"]);
    assert!(!o.all_proven("store", RtKind::IsolationCheck));
    assert!(o.remaining_ops("store").contains(&RtKind::IsolationCheck));
}

#[test]
fn full_instrumentation_keeps_every_check() {
    let o = run_in_mode(
        &format!("{DATA}u8 main() {{ mut [i64] y = [1, 2]\n lock shared as mut d {{ d.items = y }}\n 0 }}"),
        HbcMode::Full,
    );
    assert!(o.remaining_ops("main").contains(&RtKind::IsolationCheck));
}

#[test]
fn values_without_heap_storage_and_values_of_the_storage_need_nothing() {
    let o = checked(
        "u8 main() { i64 k = 3\n lock shared as mut d { d.n = k\n taken := replace(&mut d.items, new [i64])\n d.items = taken }\n 0 }",
    );
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("main", RtKind::IsolationCheck) || moves(&o, "main").is_empty(), "{:?}", moves(&o, "main"));
    assert!(!o.remaining_ops("main").contains(&RtKind::IsolationCheck));
}

#[test]
fn new_shared_variables_and_objects_are_checked() {
    let o = checked(
        "u0 make([i64] a, [i64] b) { sync Data local = Data(a, new [Item], 0)\n *mut sync Data owned = new Data(b, new [Item], 0)\n\
         lock local as l, *owned as o { i64 s = l.n + o.n } }\nu8 main() { make([1], [2])\n 0 }",
    );
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(
        moves(&o, "make"),
        [
            "moving `a` into the `sync` variable `local`",
            "moving a part of its first value into the `sync` variable `local`",
            "moving the new `Data` in `owned` into a new `sync` object"
        ]
    );
}

#[test]
fn a_function_lent_locked_storage_gets_its_values_checked() {
    let add = "impl Data { u0 mut.add(Item item) { this.list.push(item) } }\n";
    let o = checked(&format!(
        "{add}u0 store(Item it) {{ lock shared as mut d {{ d.add(it) }} }}\nu8 main() {{ store(Item(1, [2u8]))\n 0 }}"
    ));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(moves(&o, "store"), ["moving `it` into the `sync` storage locked as `d`"]);
    // a function pointer may move in anything it reaches
    let o = checked(
        "u0 store(fn u0 (&mut Data, &mut [[i64]]) f, &mut [[i64]] from) { lock shared as mut d { f(&mut d, from) } }\n\
         u0 nothing(&mut Data d, &mut [[i64]] from) { }\n\
         u8 main() { mut [[i64]] from = new [[i64]]\n store(nothing, &mut from)\n 0 }",
    );
    let errors = o.errors();
    assert!(errors.iter().any(|e| e.starts_with("the `sync` storage locked as `d` cannot be lent to")), "{errors:?}");
}

/// `store` is given a value by its caller and, inside a `lock` block, hands it to `put` (declared by `items`)
/// together with `lent`, built by `holder` from a link into the locked storage. The caller links into the value
/// over the call if `linked`.
fn lent_behind_a_link(items: &str, holder: &str, lent: &str, linked: bool) -> Out {
    let seen = if linked { "i64 seen = l.id" } else { "" };
    checked(&format!(
        "struct Into(&mut [Item] list)\nstruct Outer(&mut Into inner)\n{items}\n\
         u0 store([Item] y) {{ lock shared as mut d {{ {holder}\n put({lent}, y) }} }}\n\
         u8 main() {{ y := new [Item(1, [2u8])]\n l := &y[0]\n store(y)\n {seen}\n 0 }}"
    ))
}

#[test]
fn a_function_that_finds_locked_storage_behind_a_stored_link_gets_its_values_checked() {
    const HOLDER: &str = "mut h := Into(&mut d.list)";
    let stores = [
        ("u0 put(&mut Into h, [Item] y) { *h.list = y }", HOLDER, "&mut h"),
        ("u0 put(&mut Into h, [Item] y) { for it in y { h.list.push(it) } }", HOLDER, "&mut h"),
        (
            "u0 inner(&mut Into h, [Item] y) { *h.list = y }\nu0 put(&mut Into h, [Item] y) { inner(h, y) }",
            HOLDER,
            "&mut h",
        ),
        (
            "u0 put(&mut Outer o, [Item] y) { *o.inner.list = y }",
            "mut h := Into(&mut d.list)\n mut o := Outer(&mut h)",
            "&mut o",
        ),
    ];
    for (items, holder, lent) in stores {
        let o = lent_behind_a_link(items, holder, lent, true);
        assert!(o.errors().is_empty(), "{items}: {:?}", o.errors());
        assert_eq!(moves(&o, "store"), ["moving `y` into the `sync` storage locked as `d`"], "{items}");
        assert!(!o.all_proven("store", RtKind::IsolationCheck), "the caller links into `y`: {items}");
        // no caller links into the value: the check is proven
        assert!(lent_behind_a_link(items, holder, lent, false).all_proven("store", RtKind::IsolationCheck));
    }
    // a callee that only reads through the holder moves nothing in
    let reads = "u0 put(&mut Into h, [Item] y) { i64 n = h.list.len as i64 }";
    let o = lent_behind_a_link(reads, HOLDER, "&mut h", true);
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(moves(&o, "store").is_empty());
}

/// `main` moves storage between the lists of `shared` and `other` by `moved` (with `items` declared), in one
/// `lock` block on both or in a block on `other` inside the block on `shared`.
fn between_blocks(items: &str, moved: &str, nested: bool) -> Out {
    let blocks = match nested {
        true => format!("lock shared as mut a {{ lock other as mut b {{ {moved} }} }}"),
        false => format!("lock shared as mut a, other as mut b {{ {moved} }}"),
    };
    checked(&format!("sync Data other = Data(new [i64], new [Item], 0)\n{items}\nu8 main() {{ {blocks}\n 0 }}"))
}

#[test]
fn storage_that_moves_between_lock_blocks_is_checked() {
    const SWAPS: &str = "u0 swaps(&mut [Item] x, &mut [Item] y) { swap(x, y) }";
    let into = |a: &str, b: &str| {
        let into = |name: &str| format!("moving `{name}.list` into the `sync` storage locked as");
        [format!("{} `{b}`", into(a)), format!("{} `{a}`", into(b))]
    };
    for (items, moved) in [("", "swap(&mut a.list, &mut b.list)"), (SWAPS, "swaps(&mut a.list, &mut b.list)")] {
        // the blocks release their storage at different times: a link of the outer one would outlive the inner one
        let o = between_blocks(items, moved, true);
        assert!(o.errors().is_empty(), "{moved}: {:?}", o.errors());
        let mut moves = moves(&o, "main");
        moves.sort();
        assert_eq!(moves, into("a", "b"), "{moved}");
        // one block holds both: its links end together
        let o = between_blocks(items, moved, false);
        assert!(o.errors().is_empty(), "{moved}: {:?}", o.errors());
        assert_eq!(self::moves(&o, "main"), [""; 0], "{moved}");
    }
    // a link the callee returns into what it moved is no link of the block that holds the storage now
    let links = "&Item links(&mut [Item] x, &mut [Item] y) { k := &x[0]\n swap(x, y)\n k }";
    let o = between_blocks(links, "i64 id = links(&mut a.list, &mut b.list).id", true);
    let errors = o.errors();
    assert!(errors.iter().any(|e| e.contains("cannot be lent to `links` for writing")), "{errors:?}");
    assert!(between_blocks(links, "i64 id = links(&mut a.list, &mut b.list).id", false).errors().is_empty());
}
