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
/// it (`recent`), and the index is followed through both.
#[test]
fn removing_an_entry_that_may_be_linked_keeps_the_check() {
    let pop = "u0 mut.drop_last(i64 key) {\nb := this.bucket_of(key)\nlast := this.buckets[b].pop()?!\nthis.recent = none\nlast.value = 0\n}";
    let remember = "u0 mut.remember(i64 key) { this.recent = this.find(key) }";
    let o = run(&store(&format!("{pop}\n{remember}"), "s.remember(9)\ns.drop_last(1)"));
    let lifetime = o.verdicts("drop_last", RtKind::LifetimeCheck);
    assert!(lifetime.iter().any(|v| matches!(v, Verdict::Residual(_))), "{lifetime:?}");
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
