//! Owning indexes (`[[*mut T]] buckets`, `object_invariants::index`): a bucketed array of owners that a structure
//! finds its objects in by key is followed like an index of links, with the keys of its elements, while the
//! operations on it are the ones the window check models.

use super::*;
use crate::passes::hbc::object_invariants::last_proven;

/// A store of entries by key: `buckets` owns them, `recent` links to one of them. `methods` are further methods of
/// `Store` (their lines separated by newlines), `main` the statements of `main` after three puts.
fn store(methods: &str, main: &str) -> String {
    let indented = |text: &str, by: &str| text.lines().map(|l| format!("{by}{}\n", l.trim())).collect::<String>();
    let template = r#"struct Entry(i64 key, i64 value, ?&mut Entry next)
struct Store([[*mut Entry]] buckets, ?&mut Entry recent)
impl Store {
    Self create() {
        mut b := new [[*mut Entry]]
        for _ in 0..8 { b.push(new [*mut Entry]) }
        Store(b, none)
    }
    usize .bucket_of(i64 key) { (key % this.buckets.len as i64) as usize }
    ?&mut Entry mut.find(i64 key) {
        b := this.bucket_of(key)
        for i in 0..this.buckets[b].len {
            if this.buckets[b][i].key == key { return some(&mut *this.buckets[b][i]) }
        }
        none
    }
    u0 mut.put(i64 key, i64 value) {
        if some(e) = this.find(key) {
            e.value = value
            return
        }
        b := this.bucket_of(key)
        this.buckets[b].push(new Entry(key, value, none))
    }
METHODS}
u8 main() {
    mut s := Store::create()
    s.put(1, 10)
    s.put(9, 90)
    s.put(2, 20)
MAIN    0
}
"#;
    template.replace("METHODS", &indented(methods, "    ")).replace("MAIN", &indented(main, "    "))
}

const DISTINCT: &str = "no two elements of a bucket of Store.buckets have the same Entry.key";
const PLACED: &str = "every element of bucket j of Store.buckets has bucket_of(Entry.key) == j";

fn proven(src: &str) -> Vec<String> {
    run(src);
    last_proven()
}

/// A put that only adds a key the bucket of the key does not hold keeps the keys of a bucket distinct, and every
/// key in the bucket `bucket_of` gives.
#[test]
fn an_owning_index_has_distinct_keys_in_their_buckets() {
    let p = proven(&store("", ""));
    assert!(p.iter().any(|c| c == DISTINCT), "{p:#?}");
    assert!(p.iter().any(|c| c == PLACED), "{p:#?}");
}

/// A push that does not look for the key first may add a second entry with it; a push into another bucket than
/// the key's misplaces the entry. (The `put` behind it needs the invariants again: else the broken store would
/// only be destroyed, which breaks nothing.)
#[test]
fn an_owning_index_loses_what_a_push_breaks() {
    let twice = proven(&store("u0 mut.add(i64 key) {\nb := this.bucket_of(key)\nthis.buckets[b].push(new Entry(key, 0, none))\n}", "s.add(1)\ns.put(1, 5)"));
    assert!(!twice.iter().any(|c| c == DISTINCT), "{twice:#?}");
    let first = proven(&store("u0 mut.add(i64 key) {\nif none = this.find(key) { this.buckets[0].push(new Entry(key, 0, none)) }\n}", "s.add(3)\ns.put(3, 5)"));
    assert!(!first.iter().any(|c| c == PLACED), "{first:#?}");
}

/// A replacement in place stores a key into the bucket: a search that found the key absent before it no longer
/// says so (a push of the same key behind it makes two entries with the key), whether the replacement is in the
/// function or in a callee.
#[test]
fn a_replacement_in_place_ends_the_absence_of_its_key() {
    let replace = "if this.buckets[b].len > 0 { this.buckets[b][0] = new Entry(key, 1, none) }";
    let here = format!("u0 mut.twice(i64 key) {{\nif some(_) = this.find(key) {{ return }}\nb := this.bucket_of(key)\n{replace}\nthis.buckets[b].push(new Entry(key, 2, none))\n}}");
    let p = proven(&store(&here, "s.twice(11)\ns.put(11, 5)"));
    assert!(!p.iter().any(|c| c == DISTINCT), "{p:#?}");
    let callee = format!(
        "u0 mut.twice(i64 key) {{\nif some(_) = this.find(key) {{ return }}\nb := this.bucket_of(key)\nthis.renew(key, 2)\nthis.buckets[b].push(new Entry(key, 2, none))\n}}\nu0 mut.renew(i64 key, i64 depth) {{\nif depth > 0 {{\nthis.renew(key, depth - 1)\nreturn\n}}\nb := this.bucket_of(key)\n{replace}\n}}"
    );
    let p = proven(&store(&callee, "s.twice(11)\ns.put(11, 5)"));
    assert!(!p.iter().any(|c| c == DISTINCT), "{p:#?}");
}

/// Popping an entry, or replacing one in its place, destroys it: the check stays while a link may still point to
/// it (`recent`), and the index is followed through both. Once `recent` is cleared, no link can point to it: a link
/// of `recent` points into the buckets of its own store.
#[test]
fn removing_an_entry_that_may_be_linked_keeps_the_check() {
    let pop = |clear: &str| format!("u0 mut.drop_last(i64 key) {{\nb := this.bucket_of(key)\nlast := this.buckets[b].pop()?!\n{clear}last.value = 0\n}}");
    let remember = "u0 mut.remember(i64 key) { this.recent = this.find(key) }";
    let o = run(&store(&format!("{}\n{remember}", pop("")), "s.remember(9)\ns.drop_last(1)"));
    let lifetime = o.verdicts("drop_last", RtKind::LifetimeCheck);
    assert!(lifetime.iter().any(|v| matches!(v, Verdict::Residual(_))), "{lifetime:?}");
    let o = run(&store(&format!("{}\n{remember}", pop("this.recent = none\n")), "s.remember(9)\ns.drop_last(1)"));
    let lifetime = o.verdicts("drop_last", RtKind::LifetimeCheck);
    assert!(!lifetime.is_empty() && !lifetime.iter().any(|v| matches!(v, Verdict::Residual(_))), "{lifetime:?}");
    let replace = "u0 mut.renew(i64 key) {\nb := this.bucket_of(key)\nif this.buckets[b].len > 0 { this.buckets[b][0] = new Entry(key, 0, none) }\n}";
    let o = run(&store(&format!("{replace}\n{remember}"), "s.remember(1)\ns.renew(1)"));
    let lifetime = o.verdicts("renew", RtKind::LifetimeCheck);
    assert!(lifetime.iter().any(|v| matches!(v, Verdict::Residual(_))), "{lifetime:?}");
    assert!(last_proven().iter().any(|c| c == PLACED), "the replacement is followed: {:#?}", last_proven());
}

/// An owning bucket that is lent to a function, or replaced as a whole, is not followed: the index has no
/// invariants then.
#[test]
fn an_owning_index_whose_buckets_are_lent_or_replaced_is_not_followed() {
    let lent = "u0 mut.clear_bucket(i64 key) { empty(&mut this.buckets[this.bucket_of(key)]) }";
    let p = proven(&store(lent, "s.clear_bucket(1)").replace("impl Store {", "u0 empty(&mut [*mut Entry] b) { while some(_) = b.pop() {} }\nimpl Store {"));
    assert!(!p.iter().any(|c| c == DISTINCT), "{p:#?}");
    let replaced = "u0 mut.reset(i64 key) { this.buckets[this.bucket_of(key)] = new [*mut Entry] }";
    let p = proven(&store(replaced, "s.reset(1)"));
    assert!(!p.iter().any(|c| c == DISTINCT), "{p:#?}");
}

/// A list that owns its nodes through `next` and links back through `prev`; `extra` are further methods of `List`,
/// `call` a statement of the loop in `main`.
fn list(extra: &str, call: &str) -> String {
    let template = r#"struct Node(i64 value, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head, ?&mut Node tail)
impl List {
    u0 mut.push_back(i64 value) {
        node := new Node(value, none, this.tail)
        &mut Node new_tail = &mut *node
        if some(t) = this.tail {
            t.next = some(node)
        } else {
            this.head = some(node)
        }
        this.tail = some(new_tail)
    }
    u0 mut.push_front(i64 value) {
        node := new Node(value, none, none)
        ?*mut Node old_head = this.head
        if some(old) = old_head {
            old.prev = some(&mut *node)
            node.next = some(old)
        } else {
            this.tail = some(&mut *node)
        }
        this.head = some(node)
    }
EXTRA}
u8 main() {
    mut a := List(none, none)
    for i in 0..10 {
        a.push_back(i)
        if i % 3 == 0 { a.push_front(i) }
        CALL
    }
    0
}
"#;
    let extra = extra.lines().map(|l| format!("    {}\n", l.trim())).collect::<String>();
    template.replace("EXTRA", &extra).replace("CALL", call)
}

/// A field that a mirror points back through is unique: two nodes whose `prev` links to one node would both be
/// its `next`. (Without the mirror, the loop of `main` loses it.) A write that breaks the mirror loses both.
#[test]
fn a_mirrored_field_is_unique() {
    const UNIQUE: &str = "Node.prev is unique";
    let p = proven(&list("", ""));
    assert!(p.iter().any(|c| c == UNIQUE), "{p:#?}");
    let skew = "u0 mut.skew() {\nif some(t) = this.tail {\nif some(h) = this.head { t.prev = some(&mut *h) }\n}\n}";
    let p = proven(&list(skew, "a.skew()"));
    assert!(!p.iter().any(|c| c == UNIQUE || c.contains("mirrors")), "{p:#?}");
}

/// A table that owns its entries in buckets; `first` links to one of them and every entry may link to another one.
/// `methods` are further methods of `Table`, `call` a statement of the loop of `main` (with `i`).
fn table(methods: &str, call: &str) -> String {
    let template = r#"struct Entry(i64 key, ?&mut Entry next)
struct Table([[*mut Entry]] buckets, ?&mut Entry first)
impl Table {
    Table create() {
        mut b := new [[*mut Entry]]
        for _ in 0..8 { b.push(new [*mut Entry]) }
        Table(b, none)
    }
    usize .bucket_of(i64 key) { (key % this.buckets.len as i64) as usize }
    ?&mut Entry mut.find(i64 key) {
        b := this.bucket_of(key)
        for i in 0..this.buckets[b].len {
            if this.buckets[b][i].key == key { return some(&mut *this.buckets[b][i]) }
        }
        none
    }
    u0 mut.add(i64 key) {
        if some(_) = this.find(key) { return }
        b := this.bucket_of(key)
        this.buckets[b].push(new Entry(key, none))
    }
    u0 mut.chain(i64 from, i64 to) {
        if some(a) = this.find(from) {
            if some(z) = this.find(to) { a.next = some(z) }
        }
    }
    u0 mut.mark(i64 key) { this.first = this.find(key) }
METHODS}
u8 main() {
    mut t := Table::create()
    mut u := Table::create()
    for i in 0..20 {
        t.add(i)
        u.add(i)
        t.chain(i, i / 2)
        t.mark(i / 3)
        CALL
    }
    0
}
"#;
    let methods = methods.lines().map(|l| format!("    {}\n", l.trim())).collect::<String>();
    template.replace("METHODS", &methods).replace("CALL", call)
}

const OWNED_IN: &str = "the target of Table.first is an element of Table.buckets of its holder";
const BESIDE: &str = "the target of Entry.next of an element of Table.buckets is an element of the same Table.buckets";

/// Links found in the table's own buckets stay inside it: the link of the table and those of the entries.
#[test]
fn links_found_in_an_owning_index_point_into_it() {
    let p = proven(&table("", ""));
    assert!(p.iter().any(|c| c == OWNED_IN), "{p:#?}");
    assert!(p.iter().any(|c| c == BESIDE), "{p:#?}");
}

/// A link to an entry of another table, or to an entry that is taken out while it may still be linked, breaks
/// them.
#[test]
fn links_out_of_an_owning_index_are_found() {
    let foreign = "u0 mut.mark_in(&mut Table other, i64 key) { this.first = other.find(key) }";
    let p = proven(&table(foreign, "t.mark_in(&mut u, i)"));
    assert!(!p.iter().any(|c| c == OWNED_IN), "{p:#?}");
    let foreign = "u0 mut.chain_to(&mut Table other, i64 key) {\nif some(a) = this.find(key) { a.next = other.find(key) }\n}";
    let p = proven(&table(foreign, "t.chain_to(&mut u, i)"));
    assert!(!p.iter().any(|c| c == BESIDE), "{p:#?}");
    let pop = "u0 mut.drop_one(i64 key) {\nthis.first = none\nb := this.bucket_of(key)\nif some(e) = this.buckets[b].pop() { e.next = none }\n}";
    let p = proven(&table(pop, "t.drop_one(i)"));
    assert!(!p.iter().any(|c| c == BESIDE), "an entry may still link to the one taken out: {p:#?}");
    assert!(p.iter().any(|c| c == OWNED_IN), "`first` is cleared before: {p:#?}");
    let pop = pop.replace("this.first = none\n", "");
    let p = proven(&table(&pop, "t.drop_one(i)"));
    assert!(!p.iter().any(|c| c == OWNED_IN), "{p:#?}");
}

/// Writes the window check does not follow as stores of a link into the index lose the links into it: a swap of
/// the links of two tables, an entry that leaves one table through a returned owner and enters another, and a
/// write through a raw pointer.
#[test]
fn links_moved_between_tables_are_found() {
    let swap = "u0 mut.swap_first(&mut Table other) { swap(&mut this.first, &mut other.first) }";
    let p = proven(&table(swap, "t.swap_first(&mut u)"));
    assert!(!p.iter().any(|c| c == OWNED_IN), "{p:#?}");
    let moved = "?*mut Entry mut.take(i64 key) {\nb := this.bucket_of(key)\nthis.buckets[b].pop()\n}\nu0 mut.give(*mut Entry e) {\nif some(_) = this.find(e.key) { return }\nb := this.bucket_of(e.key)\nthis.buckets[b].push(e)\n}";
    let p = proven(&table(moved, "if some(e) = t.take(i) { u.give(e) }"));
    assert!(!p.iter().any(|c| c == OWNED_IN || c == BESIDE), "{p:#?}");
    let raw = "u0 mut.poke(&mut Table other, i64 key) {\nslot := &mut this.first\nunsafe {\nq := slot as #mut ?&mut Entry\n*q = other.find(key)\n}\n}";
    let p = proven(&table(raw, "t.poke(&mut u, i)"));
    assert!(!p.iter().any(|c| c == OWNED_IN), "{p:#?}");
}

/// A cache with a recency list over the entries of an owning index (`[[*mut Entry]]`): `get` moves an entry to the
/// front, `evict` unlinks the oldest one, finds it again by its key and destroys it by a swap-remove.
const LRU: &str = r#"use std.io

struct Entry(i64 key, ?&mut Entry newer, ?&mut Entry older)

struct Cache([[*mut Entry]] buckets, ?&mut Entry newest, ?&mut Entry oldest)

impl Cache {
    Cache create() {
        mut b := new [[*mut Entry]]
        for _ in 0..4 { b.push(new [*mut Entry]) }
        Cache(b, none, none)
    }

    usize .bucket_of(i64 key) { (key % this.buckets.len as i64) as usize }

    ?&mut Entry mut.find(i64 key) {
        b := this.bucket_of(key)
        for i in 0..this.buckets[b].len {
            if this.buckets[b][i].key == key { return some(&mut *this.buckets[b][i]) }
        }
        none
    }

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

    u0 mut.evict() {
        mut i64 key = 0
        {
            &mut Entry e = this.oldest?!
            key = e.key
            this.unlink(e)
        }
        b := this.bucket_of(key)
        mut i := 0usize
        while this.buckets[b][i].key != key { i += 1 }
        last := this.buckets[b].pop()?!
        if i < this.buckets[b].len {
            this.buckets[b][i] = last
        }
    }

    u0 mut.put(i64 key) {
        if some(e) = this.find(key) {
            this.unlink(e)
            this.link_front(e)
            return
        }
        entry := new Entry(key, none, none)
        this.link_front(&mut *entry)
        b := this.bucket_of(key)
        this.buckets[b].push(entry)
    }
    ?i64 mut.get(i64 key) {
        if some(e) = this.find(key) {
            this.unlink(e)
            this.link_front(e)
            return some(e.key)
        }
        none
    }
}

u8 main() {
    mut c := Cache::create()
    for k in 0..20 {
        c.put(k % 7)
        if c.get(k % 5) == none { c.evict() }
    }
    io::println("done")
    0
}
"#;

/// The recency links of the cache point into the buckets of their own holder, through moves to the front, puts
/// and evictions.
#[test]
fn an_lru_cache_keeps_its_links_in_its_buckets() {
    run(LRU);
    let p = last_proven();
    for inv in [
        "the target of Cache.newest is an element of Cache.buckets of its holder",
        "the target of Cache.oldest is an element of Cache.buckets of its holder",
        "the target of Entry.newer of an element of Cache.buckets is an element of the same Cache.buckets",
        "the target of Entry.older of an element of Cache.buckets is an element of the same Cache.buckets",
    ] {
        assert!(p.iter().any(|c| c == inv), "{inv}: {p:#?}");
    }
}

/// Those links bound the links into the evicted entry: once it is unlinked, its destruction needs no check.
#[test]
fn an_lru_cache_evicts_without_checks() {
    let o = run(LRU);
    let lifetime = o.verdicts("evict", RtKind::LifetimeCheck);
    assert!(!lifetime.is_empty() && !lifetime.iter().any(|v| matches!(v, Verdict::Residual(_))), "{lifetime:?}");
}
