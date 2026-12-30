//! Counting scenarios: the structures the counting rules of hybrid borrow checking are made for, built only from
//! heap objects of types of their own (`Ct*`), so that their links can be counted without a lookup.
//!
//! - **intrusive lists** `CtL` of nodes `CtN` (owning `next`, linking `prev` and `tail`) with the idioms of a
//!   doubly linked list: `ct_push_back` (a copy of the tail link in the new node and in a local while the old
//!   `next` is overwritten: covered links, several deficits of one link, an object a local owns),
//!   `ct_push_front`, `ct_pop_front`, `ct_pop_back`, `ct_append`, `ct_splice` (a cursor), `ct_peek` and `ct_hold`
//!   (copies of the tail link held across destructions, with and without the stored link that covers them),
//!   `ct_keys`/`ct_keys3` (a copy held by different variables on different paths, joined: several carriers),
//!   `ct_adopt`/`ct_adopt_moved` (a new node owned by a local across other destructions, or moved away and
//!   destroyed after all), `ct_peek_clear` (a copy of the tail link held while a callee or a destructor empties
//!   a list, sometimes the same one);
//! - **probes** that break the precondition of one rule in a quarter of their calls (a check must then fail in
//!   every configuration): a new node's copy of the tail link released early, a taken slot filled again by a
//!   callee, through a second name or through a link to a list stored inline in an object, a deficit settled by
//!   a carrier of another path, worklists held across a kill, passed to or moved into a function, written by
//!   element, popped into memory;
//! - **trees with parent links** `CtT`: insertion with rotations and adoption (`none` slots across calls that
//!   write other fields, a predicate `ct_empty`), and a callee that fills a taken slot again (`ct_refill`);
//! - **local worklists** of links (`[&CtT]`, `[&CtG]`, `[?&CtG]`): breadth first by index, depth first by `pop`,
//!   and the negative cases: a worklist held while a node is destroyed (`ct_tree_cut`, `ct_bfs_kill`) or passed
//!   to a function (`ct_bfs_passed`);
//! - **typed writes through links**: boxes `CtB` whose links into nodes and trees are written while slots of
//!   other types are known to be `none` (`ct_take_point`), and the same with a second name of the same list
//!   (`ct_take_relink` called with one list twice);
//! - in an eighth of the programs each, links to a node that is a **local value** (`ct_local_node`) or lies
//!   **inside another object** (`ct_inner`): each takes the node type out of the typed count updates for the
//!   whole program on its own.
//!
//! Kills while links exist (overwritten and popped vertices, a cleared tree or list) must be caught at run time
//! identically in all configurations. Each scenario is a function `i32 ct_runN()` of its own, called from `main`;
//! the scenarios draw from a random stream of their own.

use crate::rng::Rng;

/// The items every program with counting scenarios declares.
pub(super) const COUNTING_HELPERS: &[&str] = &[
    "struct CtN(i32 v, ?*mut CtN next, ?&mut CtN prev)",
    "struct CtL(?*mut CtN head, ?&mut CtN tail, i32 len)",
    "struct CtT(i32 key, ?*mut CtT left, ?*mut CtT right, ?&mut CtT parent)",
    "struct CtG(i32 v, [&CtG] out, ?&CtG best)",
    "struct CtB(i32 v, ?&mut CtN at, ?&mut CtT up)",
    "u0 ct_push_back(&mut CtL l, i32 v) {",
    "    node := new CtN(v, none, l.tail)",
    "    &mut CtN new_tail = &mut *node",
    "    if some(t) = &mut l.tail {",
    "        t.next = some(node)",
    "    } else {",
    "        l.head = some(node)",
    "    }",
    "    l.tail = some(new_tail)",
    "    l.len += 1",
    "}",
    "u0 ct_push_front(&mut CtL l, i32 v) {",
    "    node := new CtN(v, none, none)",
    "    ?*mut CtN old_head = l.head",
    "    if some(old) = old_head {",
    "        old.prev = some(&mut *node)",
    "        node.next = some(old)",
    "    } else {",
    "        l.tail = some(&mut *node)",
    "    }",
    "    l.head = some(node)",
    "    l.len += 1",
    "}",
    "i32 ct_pop_front(&mut CtL l) {",
    "    ?*mut CtN old_head = l.head",
    "    if some(first) = old_head {",
    "        v := first.v",
    "        ?*mut CtN next = first.next",
    "        if some(rest) = next {",
    "            rest.prev = none",
    "            l.head = some(rest)",
    "        } else {",
    "            l.tail = none",
    "        }",
    "        l.len -= 1",
    "        return v",
    "    }",
    "    0",
    "}",
    "i32 ct_pop_back(&mut CtL l) {",
    "    mut ?*mut CtN owner = none",
    "    mut i32 v = 0",
    "    if some(t) = &mut l.tail {",
    "        v = t.v",
    "        if some(p) = &mut t.prev {",
    "            owner = p.next",
    "            l.tail = some(&mut *p)",
    "        } else {",
    "            owner = l.head",
    "            l.tail = none",
    "        }",
    "    } else {",
    "        return 0",
    "    }",
    "    l.len -= 1",
    "    owner = none",
    "    v",
    "}",
    "u0 ct_append(&mut CtL a, &mut CtL b) {",
    "    ?*mut CtN chain = b.head",
    "    ?&mut CtN last = b.tail",
    "    b.tail = none",
    "    if some(c) = chain {",
    "        c.prev = a.tail",
    "        if some(t) = &mut a.tail {",
    "            t.next = some(c)",
    "        } else {",
    "            a.head = some(c)",
    "        }",
    "        a.tail = last",
    "    }",
    "    a.len += b.len",
    "    b.len = 0",
    "}",
    "u0 ct_splice(&mut CtL a, &mut CtL b, i32 k) {",
    "    if k <= 0 || b.len == 0 { return }",
    "    mut i32 taken = 1",
    "    mut ?&mut CtN cut = b.head",
    "    mut u1 more = true",
    "    while more {",
    "        more = false",
    "        if some(c) = &mut cut {",
    "            if taken < k {",
    "                if some(nx) = &mut c.next {",
    "                    cut = some(&mut *nx)",
    "                    taken += 1",
    "                    more = true",
    "                }",
    "            }",
    "        }",
    "    }",
    "    if some(last) = cut {",
    "        ?*mut CtN rest = last.next",
    "        ?*mut CtN chain = b.head",
    "        if some(r) = rest {",
    "            r.prev = none",
    "            b.head = some(r)",
    "        } else {",
    "            b.tail = none",
    "        }",
    "        b.len -= taken",
    "        if some(c) = chain {",
    "            c.prev = a.tail",
    "            if some(t) = &mut a.tail {",
    "                t.next = some(c)",
    "            } else {",
    "                a.head = some(c)",
    "            }",
    "        }",
    "        a.len += taken",
    "        a.tail = some(last)",
    "    }",
    "}",
    "i32 ct_peek(&mut CtL l, u1 cut) {",
    "    mut ?&mut CtN a = l.tail",
    "    mut ?&mut CtN b = l.tail",
    "    mut i32 k = 0",
    "    if cut && l.len == 1 {",
    "        l.tail = none",
    "        a = none",
    "        b = none",
    "        l.head = none",
    "        l.len = 0",
    "    }",
    "    if some(n) = &mut a { k += n.v }",
    "    if some(n) = &mut b { k += n.v }",
    "    k % 1000",
    "}",
    "i32 ct_hold(&mut CtL l, &mut CtL same, u1 drop) {",
    "    mut ?&mut CtN a = l.tail",
    "    mut ?&mut CtN b = l.tail",
    "    if drop { same.tail = none }",
    "    l.head = none",
    "    l.len = 0",
    "    mut i32 k = 0",
    "    if some(n) = &mut a { k += n.v }",
    "    if some(n) = &mut b { k += n.v }",
    "    k % 1000",
    "}",
    "i32 ct_keys(&mut CtN a, &mut CtN b, u1 first) {",
    "    mut ?&mut CtN c1 = none",
    "    mut ?&mut CtN c2 = b.prev",
    "    if first { c1 = a.prev } else { c2 = a.prev }",
    "    mut i32 k = 0",
    "    if some(c) = &mut c1 { k += c.v }",
    "    if some(c) = &mut c2 { k += c.v }",
    "    k % 1000",
    "}",
    "i32 ct_keys3(&mut CtL l, &mut CtN a, &mut CtN b, i32 which) {",
    "    mut ?&mut CtN c1 = a.prev",
    "    mut ?&mut CtN c2 = b.prev",
    "    mut ?&mut CtN c3 = l.tail",
    "    if which == 0 { c1 = l.tail } else if which == 1 { c2 = l.tail } else { c3 = a.prev }",
    "    discard ct_pop_front(l)",
    "    mut i32 k = 0",
    "    if some(c) = &mut c1 { k += c.v }",
    "    if some(c) = &mut c2 { k += c.v * 3 }",
    "    if some(c) = &mut c3 { k += c.v * 7 }",
    "    k % 1000",
    "}",
    "u0 ct_adopt(&mut CtL l, i32 v, u1 early) {",
    "    n := new CtN(v, none, l.tail)",
    "    m := new CtN(v + 1, none, none)",
    "    if early { discard ct_pop_front(l) }",
    "    mut ?*mut CtN gone = some(m)",
    "    gone = none",
    "    if some(t) = &mut l.tail {",
    "        t.next = some(n)",
    "    } else {",
    "        l.head = some(n)",
    "    }",
    "    l.len += 1",
    "    if some(t) = &mut l.head { l.tail = some(&mut *t) }",
    "}",
    "u0 ct_adopt_moved(&mut CtL l, i32 v, u1 lose) {",
    "    n := new CtN(v, none, l.tail)",
    "    mut ?*mut CtN hold = some(n)",
    "    if lose { hold = none }",
    "    l.tail = none",
    "    l.head = none",
    "    l.len = 0",
    "    if some(h) = hold {",
    "        l.head = some(h)",
    "        l.len = 1",
    "    }",
    "}",
    "i32 ct_sum(&CtL l) {",
    "    mut i32 s = 0",
    "    mut ?&CtN cur = l.head",
    "    while some(n) = cur {",
    "        s = (s * 3 + n.v) % 1000",
    "        cur = n.next",
    "    }",
    "    s",
    "}",
    "i32 ct_back(&CtL l) {",
    "    mut i32 s = 0",
    "    mut ?&CtN cur = l.tail",
    "    while some(n) = cur {",
    "        s = (s * 7 + n.v) % 1000",
    "        cur = n.prev",
    "    }",
    "    s",
    "}",
    "u1 ct_empty(&?*mut CtT s) {",
    "    if some(_x) = &*s { false } else { true }",
    "}",
    "u0 ct_adopt_left(&mut CtT n) {",
    "    mut ?&mut CtT c = n.left",
    "    if some(cc) = &mut c { cc.parent = some(n) }",
    "}",
    "u0 ct_adopt_right(&mut CtT n) {",
    "    mut ?&mut CtT c = n.right",
    "    if some(cc) = &mut c { cc.parent = some(n) }",
    "}",
    "u0 ct_refill(&mut CtT n, i32 k) {",
    "    if n.key % 2 == 0 { n.left = some(new CtT(k, none, none, none)) }",
    "}",
    "*mut CtT ct_rot_right(*mut CtT x) {",
    "    ?*mut CtT yo = x.left",
    "    if some(y) = yo {",
    "        x.left = y.right",
    "        ct_adopt_left(&mut *x)",
    "        y.parent = x.parent",
    "        x.parent = some(&mut *y)",
    "        y.right = some(x)",
    "        return y",
    "    }",
    "    x",
    "}",
    "*mut CtT ct_rot_left(*mut CtT x) {",
    "    ?*mut CtT yo = x.right",
    "    if some(y) = yo {",
    "        x.right = y.left",
    "        ct_adopt_right(&mut *x)",
    "        y.parent = x.parent",
    "        x.parent = some(&mut *y)",
    "        y.left = some(x)",
    "        return y",
    "    }",
    "    x",
    "}",
    "*mut CtT ct_insert(?*mut CtT t, i32 key, u1 refill) {",
    "    ?*mut CtT tt = t",
    "    if ct_empty(&tt) {",
    "        return new CtT(key, none, none, none)",
    "    }",
    "    if some(n) = tt {",
    "        mut nn := n",
    "        if key < nn.key {",
    "            nn.left = some(ct_insert(nn.left, key, refill))",
    "            ct_adopt_left(&mut *nn)",
    "            if key % 3 == 0 { nn = ct_rot_right(nn) }",
    "        } else {",
    "            nn.right = some(ct_insert(nn.right, key, refill))",
    "            ct_adopt_right(&mut *nn)",
    "            if refill { ct_refill(&mut *nn, key) }",
    "            if key % 4 == 1 { nn = ct_rot_left(nn) }",
    "        }",
    "        return nn",
    "    }",
    "    new CtT(key, none, none, none)",
    "}",
    "i32 ct_depth(&?*mut CtT s, i32 d) {",
    "    if some(n) = &*s {",
    "        mut i32 up = 0",
    "        if some(p) = &n.parent { up = p.key }",
    "        return (d * n.key + up + ct_depth(&n.left, d + 1) + ct_depth(&n.right, d + 1)) % 1000",
    "    }",
    "    0",
    "}",
    "i32 ct_tree_bfs(&CtT t) {",
    "    mut q := new [&CtT]",
    "    q.push(t)",
    "    mut i := 0usize",
    "    mut i32 s = 0",
    "    while i < q.len {",
    "        x := q[i]",
    "        i += 1",
    "        s = (s + x.key) % 1000",
    "        if some(a) = &x.left { q.push(&*a) }",
    "        if some(b) = &x.right { q.push(&*b) }",
    "    }",
    "    s",
    "}",
    "i32 ct_tree_dfs(&CtT t) {",
    "    mut st := new [&CtT]",
    "    st.push(t)",
    "    mut i32 best = 0",
    "    while some(x) = st.pop() {",
    "        if x.key > best { best = x.key }",
    "        if some(a) = &x.left { st.push(&*a) }",
    "        if some(b) = &x.right { st.push(&*b) }",
    "    }",
    "    best",
    "}",
    "i32 ct_tree_cut(&mut CtT t) {",
    "    mut seen := new [&CtT]",
    "    if some(a) = &t.left { seen.push(&*a) }",
    "    if some(a) = &mut t.left { a.left = none }",
    "    seen.len as i32",
    "}",
    "u0 ct_edge(&mut CtG a, &CtG b) { a.out.push(b) }",
    "i32 ct_bfs(&CtG g) {",
    "    mut q := new [&CtG]",
    "    q.push(g)",
    "    mut i := 0usize",
    "    mut i32 s = 0",
    "    while i < q.len && i < 40 {",
    "        x := q[i]",
    "        i += 1",
    "        s = (s + x.v) % 1000",
    "        for k in 0..x.out.len { q.push(x.out[k]) }",
    "    }",
    "    s",
    "}",
    "i32 ct_dfs(&CtG g) {",
    "    mut st := new [?&CtG]",
    "    st.push(some(g))",
    "    mut i32 s = 0",
    "    mut i32 steps = 0",
    "    while some(o) = st.pop() {",
    "        if some(x) = o {",
    "            s = (s + x.v * 3) % 1000",
    "            steps += 1",
    "            if steps < 40 {",
    "                for k in 0..x.out.len { st.push(some(x.out[k])) }",
    "            }",
    "        }",
    "    }",
    "    s",
    "}",
    "i32 ct_bfs_kill(&mut [*mut CtG] gs, i32 at) {",
    "    mut q := new [&CtG]",
    "    if gs.len > 0 { q.push(&*gs[0]) }",
    "    if gs.len > 1 { q.push(&*gs[1]) }",
    "    if gs.len > 2 { gs[2] = new CtG(at, new [&CtG], none) }",
    "    q.len as i32",
    "}",
    "i32 ct_wl_count(&[&CtG] w) { w.len as i32 }",
    "i32 ct_bfs_passed(&CtG g) {",
    "    mut q := new [&CtG]",
    "    q.push(g)",
    "    for k in 0..g.out.len { q.push(g.out[k]) }",
    "    ct_wl_count(&q)",
    "}",
    "u0 ct_point(&mut CtB b, &mut CtL l) { b.at = l.tail }",
    "u0 ct_point_up(&mut CtB b, &mut ?*mut CtT root) {",
    "    if some(r) = &mut *root { b.up = some(&mut *r) }",
    "}",
    "u0 ct_unpoint(&mut CtB b) {",
    "    b.at = none",
    "    b.up = none",
    "}",
    "i32 ct_bread(&CtB b) {",
    "    mut i32 s = b.v",
    "    if some(n) = &b.at { s = (s + n.v) % 1000 }",
    "    if some(t) = &b.up { s = (s + t.key) % 1000 }",
    "    s",
    "}",
    // a copy of the tail link held while code the body does not see (a callee, a destructor) empties a list,
    // which is the same list when `same` is `l`
    "u0 ct_clear(&mut CtL l) {",
    "    l.tail = none",
    "    l.head = none",
    "    l.len = 0",
    "}",
    "struct CtGuard(&mut CtL l)",
    "impl CtGuard {",
    "    @implicit pub u0 drop(Self self) { ct_clear(self.l) }",
    "}",
    "i32 ct_peek_clear(&mut CtL l, &mut CtL same, u1 guard) {",
    "    mut ?&mut CtN c = l.tail",
    "    if guard {",
    "        _g := CtGuard(same)",
    "    } else {",
    "        ct_clear(same)",
    "    }",
    "    mut i32 k = 0",
    "    if some(n) = &mut c { k = n.v }",
    "    k",
    "}",
    "u0 ct_take_point(&mut CtL l, &mut CtB b, i32 v) {",
    "    ?*mut CtN h = l.head",
    "    b.at = l.tail",
    "    l.head = some(new CtN(v, h, none))",
    "}",
    "u0 ct_take_relink(&mut CtL l, &mut CtL m, i32 v) {",
    "    ?*mut CtN h = l.head",
    "    if some(_x) = &m.head { m.len += 0 } else { m.head = some(new CtN(v, none, none)) }",
    "    l.head = h",
    "}",
    // probes: each breaks the precondition of one rule when `bad` is true (a check must fail), and is harmless
    // otherwise: a new node's copy released early (`ct_adopt_drop`), a taken slot filled again by a callee or
    // its callee (`ct_rebuild`, `ct_rebuild_deep`), through a second name (`ct_store` called with one list twice)
    // or through a link to a list stored inline in an object (`ct_fill_inline`, `ct_store_inline`), a slot behind
    // a link filled by a callee that gets the owner of its object (`ct_work`), a function that only looks like a
    // predicate (`ct_empty_or`), a store where a predicate returned `false` (`ct_regrow`), a deficit
    // settled by a carrier of another path (`ct_keys_kill`), worklists held across a kill, passed to or moved
    // into a function or into a node, written by element, or popped into memory (`ct_wl_*`)
    "u0 ct_adopt_drop(&mut CtL l, u1 bad) {",
    "    n := new CtN(1, none, l.tail)",
    "    mut ?*mut CtN hold = some(n)",
    "    hold = none",
    "    if bad { l.head = none }",
    "    l.tail = none",
    "    l.head = none",
    "    l.len = 0",
    "}",
    "u0 ct_fill(&mut CtT n, &mut CtB b) {",
    "    n.left = some(new CtT(9, none, none, none))",
    "    if some(c) = &mut n.left { b.up = some(&mut *c) }",
    "}",
    "u0 ct_touch(&mut CtT n, &mut CtB b) { ct_fill(n, b) }",
    "u0 ct_rebuild(&mut CtT n, &mut CtB b, u1 bad) {",
    "    ?*mut CtT _old = n.left",
    "    if bad { ct_fill(n, b) }",
    "    n.left = some(new CtT(2, none, none, none))",
    "}",
    "u0 ct_rebuild_deep(&mut CtT n, &mut CtB b, u1 bad) {",
    "    ?*mut CtT _old = n.left",
    "    if bad { ct_touch(n, b) }",
    "    n.left = some(new CtT(2, none, none, none))",
    "}",
    "u0 ct_store(&mut CtL s, &mut CtL same, &mut CtB b) {",
    "    if some(_h) = &s.head { return }",
    "    if some(_h) = &same.head { return }",
    "    same.len += 1",
    "    same.head = some(new CtN(9, none, none))",
    "    if some(c) = &mut same.head { b.at = some(&mut *c) }",
    "    s.head = some(new CtN(2, none, none))",
    "}",
    "i32 ct_keys_kill(&mut CtL l, u1 first, u1 bad) {",
    "    mut i32 k = 0",
    "    if some(h) = &mut l.head {",
    "        if some(n) = &mut h.next {",
    "            if some(m) = &mut n.next { k = ct_keys(&mut *n, &mut *m, first) }",
    "        }",
    "    }",
    "    if bad {",
    "        ?*mut CtN old = l.head",
    "        if some(f) = old { l.head = f.next }",
    "    }",
    "    k",
    "}",
    "i32 ct_wl_hold(&mut [*mut CtG] gs, u1 bad) {",
    "    mut q := new [&CtG]",
    "    if gs.len > 0 { q.push(&*gs[0]) }",
    "    if bad && gs.len > 0 { gs[0] = new CtG(7, new [&CtG], none) }",
    "    mut i32 s = 0",
    "    for k in 0..q.len { s = (s + q[k].v) % 1000 }",
    "    s",
    "}",
    "i32 ct_wl_count_kill(&[&CtG] w, &mut [*mut CtG] gs, u1 bad) {",
    "    if bad && gs.len > 0 { gs[0] = new CtG(8, new [&CtG], none) }",
    "    w.len as i32",
    "}",
    "i32 ct_wl_passed(&mut [*mut CtG] gs, u1 bad) {",
    "    mut q := new [&CtG]",
    "    if gs.len > 0 { q.push(&*gs[0]) }",
    "    mut i32 s = ct_wl_count_kill(&q, gs, bad)",
    "    for k in 0..q.len { s = (s + q[k].v) % 1000 }",
    "    s",
    "}",
    "i32 ct_wl_write(&mut [*mut CtG] gs, u1 bad) {",
    "    mut q := new [&CtG]",
    "    mut i32 s = 0",
    "    if gs.len > 1 {",
    "        q.push(&*gs[0])",
    "        q[0] = &*gs[1]",
    "        if bad { gs[1] = new CtG(6, new [&CtG], none) }",
    "        s = q[0].v",
    "    }",
    "    s",
    "}",
    "u0 ct_wl_best(&mut [*mut CtG] gs) {",
    "    mut q := new [&CtG]",
    "    if gs.len > 1 {",
    "        q.push(&*gs[1])",
    "        gs[0].best = q.pop()",
    "    }",
    "}",
    "struct CtH(i32 k, CtL inner)",
    "u0 ct_fill_inline(&mut CtB b, u1 bad) {",
    "    mut h := new CtH(1, CtL(none, none, 0))",
    "    &mut CtL m = &mut h.inner",
    "    if bad {",
    "        m.head = some(new CtN(9, none, none))",
    "        if some(c) = &mut m.head { b.at = some(&mut *c) }",
    "    }",
    "    h.inner.head = some(new CtN(2, none, none))",
    "}",
    "u0 ct_store_inline(&mut CtL s, &mut CtH h, &mut CtB b) {",
    "    if some(_n) = &s.head { return }",
    "    if some(_n) = &h.inner.head { return }",
    "    h.inner.head = some(new CtN(9, none, none))",
    "    if some(c) = &mut h.inner.head { b.at = some(&mut *c) }",
    "    s.head = some(new CtN(2, none, none))",
    "}",
    "*mut CtN ct_fill_node(mut *mut CtN o, &mut CtB b) {",
    "    if some(_x) = &o.next { return o }",
    "    o.next = some(new CtN(9, none, none))",
    "    if some(c) = &mut o.next { b.at = some(&mut *c) }",
    "    o",
    "}",
    "u0 ct_work(&mut CtN p, &mut CtL l, &mut CtB b) {",
    "    if some(_h) = &p.next { return }",
    "    ?*mut CtN it = l.head",
    "    if some(o) = it { l.head = some(ct_fill_node(o, b)) }",
    "    p.next = some(new CtN(2, none, none))",
    "}",
    "u1 ct_empty_or(&?*mut CtT s, u1 anyway) {",
    "    if anyway { return true }",
    "    if some(_x) = &*s { false } else { true }",
    "}",
    "u0 ct_reset(&mut ?*mut CtT root, u1 anyway) {",
    "    if ct_empty_or(&*root, anyway) { *root = some(new CtT(1, none, none, none)) }",
    "}",
    "u0 ct_regrow(&mut ?*mut CtT root) {",
    "    if ct_empty(&*root) { return }",
    "    *root = some(new CtT(1, none, none, none))",
    "}",
    "u0 ct_wl_adopt(&mut [*mut CtG] gs) {",
    "    mut q := new [&CtG]",
    "    if gs.len > 1 {",
    "        q.push(&*gs[0])",
    "        gs[1].out = q",
    "    }",
    "}",
    "u0 ct_unbest(&mut [*mut CtG] gs) {",
    "    for k in 0..gs.len { gs[k].best = none }",
    "}",
    "i32 ct_wl_take([&CtG] w, &mut [*mut CtG] gs, u1 bad) {",
    "    if bad && gs.len > 0 { gs[0] = new CtG(5, new [&CtG], none) }",
    "    w.len as i32",
    "}",
    "i32 ct_wl_give(&mut [*mut CtG] gs, u1 bad) {",
    "    mut q := new [&CtG]",
    "    if gs.len > 0 { q.push(&*gs[0]) }",
    "    ct_wl_take(q, gs, bad)",
    "}",
];

/// The items of programs whose scenarios also link nodes inside other objects. The node in a `CtW` lies past the
/// first granule of the object (16 bytes), where only the metadata table finds its root.
const INNER_HELPERS: &[&str] = &[
    "struct CtW(i32 k, i64 p1, i64 p2, CtN inner)",
    "u0 ct_inner(&mut CtB b, &mut CtW w) { b.at = some(&mut w.inner) }",
];

/// The items of programs whose scenarios also link nodes that are local values.
const LOCAL_HELPERS: &[&str] = &[
    "i32 ct_local_node(&mut CtB b, i32 v, u1 clear) {",
    "    mut loc := CtN(v, none, none)",
    "    b.at = some(&mut loc)",
    "    s := ct_bread(b)",
    "    if clear { b.at = none }",
    "    s",
    "}",
];

/// The counting scenarios of the program of `seed` (in `percent` of the programs): the extra items and the
/// functions `i32 ct_run1..=ct_runN()`.
pub(super) fn scenarios(seed: u64, percent: usize) -> (Vec<String>, Vec<Vec<String>>) {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E6C_63D0_676A_9A99));
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    if count == 0 {
        return (Vec::new(), Vec::new());
    }
    // each of the two keeps the node type out of the typed count updates on its own
    let mixed = match rng.below(8) {
        0 => Some(Mixed::Inner),
        1 => Some(Mixed::Local),
        _ => None,
    };
    let mut items: Vec<String> = COUNTING_HELPERS.iter().map(|s| s.to_string()).collect();
    let extra = match mixed {
        Some(Mixed::Inner) => INNER_HELPERS,
        Some(Mixed::Local) => LOCAL_HELPERS,
        None => &[],
    };
    items.extend(extra.iter().map(|s| s.to_string()));
    let fns = (1..=count).map(|n| Scenario::new(Rng::new(rng.next_u64()), mixed).run(n)).collect();
    (items, fns)
}

/// The two lists of a scenario, in either order.
fn lists(rng: &mut Rng) -> (&'static str, &'static str) {
    if rng.chance(50) { ("la", "lb") } else { ("lb", "la") }
}

/// The nodes other than heap objects of their own that a program links.
#[derive(Clone, Copy, PartialEq)]
enum Mixed {
    /// nodes inside `CtW` objects ([`INNER_HELPERS`])
    Inner,
    /// nodes that are local values ([`LOCAL_HELPERS`])
    Local,
}

struct Scenario {
    rng: Rng,
    mixed: Option<Mixed>,
    lines: Vec<String>,
}

impl Scenario {
    fn new(rng: Rng, mixed: Option<Mixed>) -> Scenario {
        Scenario { rng, mixed, lines: Vec::new() }
    }

    fn line(&mut self, text: impl AsRef<str>) {
        self.lines.push(format!("    {}", text.as_ref()));
    }

    /// `header {`, the statements `body` (one per line), `}`.
    fn block(&mut self, header: String, body: Vec<String>) {
        self.line(format!("{header} {{"));
        for st in body {
            self.line(format!("    {st}"));
        }
        self.line("}");
    }

    /// Adds the value of `expr` (an `i32`) to the checksum.
    fn add(&mut self, expr: impl AsRef<str>) {
        self.line(format!("cs = (cs + {}) % 1000", expr.as_ref()));
    }

    /// The function `i32 ct_run<n>()`.
    fn run(mut self, n: usize) -> Vec<String> {
        self.line("mut i32 cs = 0");
        // the declaration order decides the order of destruction at the end of the scope
        let mut decls = vec![
            "mut la := CtL(none, none, 0)",
            "mut lb := CtL(none, none, 0)",
            "mut ?*mut CtT root = none",
            "mut gs := new [*mut CtG]",
            "mut bs := new [*mut CtB]",
            "mut hs := new [*mut CtH]",
        ];
        if self.mixed == Some(Mixed::Inner) {
            decls.push("mut ws := new [*mut CtW]");
        }
        for _ in 0..decls.len() {
            let (i, j) = (self.rng.below(decls.len()), self.rng.below(decls.len()));
            decls.swap(i, j);
        }
        for d in decls {
            self.line(d);
        }
        let (na, nb) = (self.rng.range(0, 6), self.rng.range(0, 4));
        self.line(format!("for i in 0..{na} {{ ct_push_back(&mut la, i) }}"));
        self.line(format!("for i in 0..{nb} {{ ct_push_front(&mut lb, i + 10) }}"));
        let (ng, nbx) = (self.rng.range(2, 5), self.rng.range(1, 3));
        self.line(format!("for i in 0..{ng} {{ gs.push(new CtG(i, new [&CtG], none)) }}"));
        self.line(format!("for i in 0..{nbx} {{ bs.push(new CtB(i, none, none)) }}"));
        self.line("hs.push(new CtH(0, CtL(none, none, 0)))");
        if self.mixed == Some(Mixed::Inner) {
            self.line("for i in 0..2 { ws.push(new CtW(i, 0, 0, CtN(i, none, none))) }");
        }
        if self.rng.chance(60) {
            let keys = self.rng.range(2, 9);
            self.line(format!("for i in 0..{keys} {{ root = some(ct_insert(root, (i * 7) % 13, i % 4 == 3)) }}"));
        }
        for _ in 0..self.rng.range(8, 26) {
            self.op(ng, nbx);
        }
        self.add("ct_sum(&la) + ct_back(&la) + ct_sum(&lb) + ct_back(&lb)");
        self.add("ct_depth(&root, 1)");
        self.line("for i in 0..bs.len { cs = (cs + ct_bread(&*bs[i])) % 1000 }");
        // usually the boxes let go of their links before the scope ends
        if self.rng.chance(85) {
            self.line("for i in 0..bs.len { ct_unpoint(&mut *bs[i]) }");
        }
        match self.rng.below(6) {
            0 => self.line("la = CtL(none, none, 0)"),
            1 => self.line("root = none"),
            2 => self.line("gs = new [*mut CtG]"),
            _ => {}
        }
        self.line("cs");
        let mut out = vec![format!("i32 ct_run{n}() {{")];
        out.append(&mut self.lines);
        out.push("}".to_string());
        out
    }

    /// A probe of one rule (see [`COUNTING_HELPERS`]): its precondition is broken in a quarter of the calls.
    fn probe(&mut self, a: &str, b: &str, k: usize) {
        let bad = if self.rng.chance(25) { "true" } else { "false" };
        let flag = if self.rng.chance(50) { "true" } else { "false" };
        match self.rng.below(15) {
            0 => self.line(format!("ct_adopt_drop(&mut {a}, {bad})")),
            10 => self.line(format!("if bs.len > {k} {{ ct_fill_inline(&mut *bs[{k}], {bad}) }}")),
            13 => {
                let body = vec![
                    format!("ct_point_up(&mut *bs[{k}], &mut root)"),
                    match (bad, self.rng.chance(50)) {
                        ("true", true) => "ct_regrow(&mut root)".to_string(),
                        _ => format!("ct_reset(&mut root, {bad})"),
                    },
                    format!("ct_unpoint(&mut *bs[{k}])"),
                ];
                self.block(format!("if bs.len > {k}"), body);
            }
            12 => {
                let owner = if bad == "true" { a } else { b };
                let work = format!("if bs.len > {k} {{ ct_work(&mut *p, &mut {owner}, &mut *bs[{k}]) }}");
                self.block(format!("if some(p) = &mut {a}.tail"), vec![work]);
            }
            11 => {
                let s = if bad == "true" { "hs[0].inner" } else { a };
                let store = format!("ct_store_inline(&mut {s}, &mut *hs[0], &mut *bs[{k}])");
                self.block(format!("if bs.len > {k} && hs.len > 0"), vec![store]);
            }
            1 => {
                let f = if self.rng.chance(50) { "ct_rebuild" } else { "ct_rebuild_deep" };
                let rebuild = format!("if bs.len > {k} {{ {f}(&mut *r, &mut *bs[{k}], {bad}) }}");
                self.block("if some(r) = &mut root".to_string(), vec![rebuild]);
            }
            2 => {
                let same = if bad == "true" { a } else { b };
                self.line(format!("if bs.len > {k} {{ ct_store(&mut {a}, &mut {same}, &mut *bs[{k}]) }}"));
            }
            3 => self.add(format!("ct_keys_kill(&mut {a}, {flag}, {bad})")),
            4 => self.add(format!("ct_wl_hold(&mut gs, {bad})")),
            5 => self.add(format!("ct_wl_passed(&mut gs, {bad})")),
            6 => self.add(format!("ct_wl_write(&mut gs, {bad})")),
            7 => self.add(format!("ct_wl_give(&mut gs, {bad})")),
            8 => self.line("ct_wl_best(&mut gs)"),
            14 => self.line("ct_wl_adopt(&mut gs)"),
            _ => self.line("ct_unbest(&mut gs)"),
        }
    }

    /// One statement of a scenario with `ng` vertices and `nb` boxes at the start.
    fn op(&mut self, ng: usize, nb: usize) {
        let (a, b) = lists(&mut self.rng);
        let v = self.rng.below(50);
        let flag = if self.rng.chance(50) { "true" } else { "false" };
        let (i, j) = (self.rng.below(ng + 1), self.rng.below(ng + 1));
        let k = self.rng.below(nb + 1);
        let kinds = 38 + if self.mixed.is_some() { 3 } else { 0 };
        match self.rng.below(kinds) {
            // lists
            0..=3 => self.line(format!("ct_push_back(&mut {a}, {v})")),
            4 | 5 => self.line(format!("ct_push_front(&mut {a}, {v})")),
            6 => self.add(format!("ct_pop_front(&mut {a})")),
            7 => self.add(format!("ct_pop_back(&mut {a})")),
            8 => self.line(format!("ct_append(&mut {a}, &mut {b})")),
            9 => self.line(format!("ct_splice(&mut {a}, &mut {b}, {})", 1 + v % 4)),
            10 => self.add(format!("ct_peek(&mut {a}, {flag})")),
            11 => self.line(format!("ct_adopt(&mut {a}, {v}, {flag})")),
            12 if self.rng.chance(40) => {
                // a node moved away from its owner: destroyed after all (with a link into the list) only rarely
                let lose = if self.rng.chance(85) { "true" } else { "false" };
                self.line(format!("ct_adopt_moved(&mut {a}, {v}, {lose})"));
            }
            13 => {
                let keys = format!("cs = (cs + ct_keys(&mut *h, &mut *n, {flag})) % 1000");
                let inner = format!("if some(n) = &mut h.next {{ {keys} }}");
                self.block(format!("if some(h) = &mut {a}.head"), vec![inner]);
            }
            14 => {
                let keys = format!("cs = (cs + ct_keys3(&mut {a}, &mut *h, &mut *n, {})) % 1000", v % 3);
                let inner = vec![
                    format!("if some(h) = &mut {b}.head {{"),
                    format!("    if some(n) = &mut h.next {{ {keys} }}"),
                    "}".to_string(),
                ];
                self.block(format!("if {a}.len > 1"), inner);
            }
            // a copy of the tail link while a callee or a destructor empties the same list (caught) or the other
            34 | 37 => {
                let same = if self.rng.chance(25) { a } else { b };
                self.add(format!("ct_peek_clear(&mut {a}, &mut {same}, {flag})"));
            }
            35 | 36 => self.probe(a, b, k),
            // copies of the tail link while the list is emptied: always caught (rarely)
            15 if self.rng.chance(20) => {
                let same = if self.rng.chance(50) { a } else { b };
                self.add(format!("ct_hold(&mut {a}, &mut {same}, {flag})"));
            }
            16 => self.block(
                format!("if bs.len > {k}"),
                vec![format!("ct_take_point(&mut {a}, &mut *bs[{k}], {v})"), format!("ct_unpoint(&mut *bs[{k}])")],
            ),
            17 => {
                let m = if self.rng.chance(50) { a } else { b };
                self.line(format!("ct_take_relink(&mut {a}, &mut {m}, {v})"));
            }
            // trees
            18 | 19 => self.line(format!("root = some(ct_insert(root, {}, {flag}))", v % 17)),
            20 => self.add("ct_depth(&root, 1)"),
            21 => self.line("if some(r) = &root { cs = (cs + ct_tree_bfs(&*r) + ct_tree_dfs(&*r)) % 1000 }"),
            22 => self.line("if some(r) = &mut root { cs = (cs + ct_tree_cut(&mut *r)) % 1000 }"),
            // graphs and worklists
            23 => self.line(format!("gs.push(new CtG({v}, new [&CtG], none))")),
            24 | 25 => self.line(format!("if gs.len > {i} && gs.len > {j} {{ ct_edge(&mut *gs[{i}], &*gs[{j}]) }}")),
            26 => self.line(format!("if gs.len > {i} {{ cs = (cs + ct_bfs(&*gs[{i}]) + ct_dfs(&*gs[{i}])) % 1000 }}")),
            27 => self.line(format!("if gs.len > {i} {{ cs = (cs + ct_bfs_passed(&*gs[{i}])) % 1000 }}")),
            // kills of vertices that may have incoming edges
            28 if self.rng.chance(30) => self.add(format!("ct_bfs_kill(&mut gs, {v})")),
            29 if self.rng.chance(40) => match self.rng.below(2) {
                0 => self.line(format!("if gs.len > {i} {{ gs[{i}] = new CtG({v}, new [&CtG], none) }}")),
                _ => self.line("if gs.len > 0 { discard gs.pop() }"),
            },
            // boxes linking into the lists and the tree
            // a box that keeps its link makes kills of the list or tree fail: mostly it lets go right away
            30 | 31 => {
                let call = if self.rng.chance(50) { format!("ct_point(&mut *bs[{k}], &mut {a})") } else {
                    format!("ct_point_up(&mut *bs[{k}], &mut root)")
                };
                let mut body = vec![call];
                if self.rng.chance(70) {
                    body.push(format!("cs = (cs + ct_bread(&*bs[{k}])) % 1000"));
                    body.push(format!("ct_unpoint(&mut *bs[{k}])"));
                }
                self.block(format!("if bs.len > {k}"), body);
            }
            32 => self.line(format!("if bs.len > {k} {{ ct_unpoint(&mut *bs[{k}]) }}")),
            33 => self.line(format!("if bs.len > {k} {{ cs = (cs + ct_bread(&*bs[{k}])) % 1000 }}")),
            // nodes that are no heap objects of their own
            // nodes inside other objects, or local values (one of the two per program)
            38..=40 if self.mixed == Some(Mixed::Local) => {
                let clear = if self.rng.chance(85) { "true" } else { "false" };
                let read = format!("cs = (cs + ct_local_node(&mut *bs[{k}], {v}, {clear})) % 1000");
                self.block(format!("if bs.len > {k}"), vec![read]);
            }
            38 | 39 => {
                let w = v % 2;
                let link = format!("ct_inner(&mut *bs[{k}], &mut *ws[{w}])");
                self.block(format!("if bs.len > {k} && ws.len > {w}"), vec![link]);
            }
            40 => {
                let w = v % 2;
                let renew = format!("ws[{w}] = new CtW({v}, 0, 0, CtN({v}, none, none))");
                self.block(format!("if ws.len > {w}"), vec![renew]);
            }
            _ => self.add(format!("ct_sum(&{a})")),
        }
    }
}
