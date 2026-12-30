//! Mirrored links (`hbc::mirrors`): heap objects that are only ever built by `new` and reached through owners and
//! links, with link fields that a field of their target can mirror — a pair of links (`FmE.newer` / `older`), a
//! symmetric partner (`FmP.mate`), back links of an owner field (`FmN.prev` and `peer` of `next`) and of two owner
//! fields (`FmT.parent` of `left` and `right`). The helpers keep the mirrors (a doubly linked chain, adopted
//! children, relinks through chains of calls that receive one link: pinned windows) or break them on purpose:
//! half-set pairs, copied and stale links, self links, owners moved without their back link. Kills happen while
//! such links exist (they must fail identically with and without the ownership walk along mirrors) and after they
//! were cleared; chains are appended to other chains and to themselves (the ownership check walks back links where
//! they are mirrored).
//!
//! Each scenario is a function `i32 fm_runN()` of its own, called from `main`.

use super::Gen;
use crate::rng::Rng;

/// The items every program with mirror scenarios declares.
const MIRROR_HELPERS: &[&str] = &[
    "struct FmE(i32 v, ?&mut FmE newer, ?&mut FmE older)",
    "struct FmP(i32 v, ?&mut FmP mate)",
    "struct FmN(i32 v, ?*mut FmN next, ?&mut FmN prev, ?&mut FmN peer)",
    "struct FmT(i32 key, ?*mut FmT left, ?*mut FmT right, ?&mut FmT parent)",
    "u0 fm_pair(&mut FmE a, &mut FmE b) {",
    "    a.newer = some(b)",
    "    b.older = some(a)",
    "}",
    "u0 fm_half(&mut FmE a, &mut FmE b) { a.newer = some(b) }",
    "u0 fm_back(&mut FmE a, &mut FmE b) { b.older = some(a) }",
    "u0 fm_steal(&mut FmE a, &mut FmE b) { a.newer = b.newer }",
    "u0 fm_unlink(&mut FmE e) {",
    "    if some(o) = e.older { o.newer = e.newer }",
    "    if some(n) = e.newer { n.older = e.older }",
    "    e.newer = none",
    "    e.older = none",
    "}",
    // a relink of `e` behind `m` as two calls that receive the same link (a pinned window), and a window around
    // calls with windows of their own
    "u0 fm_link_after(&mut FmE e, &mut FmE m) {",
    "    e.older = some(m)",
    "    e.newer = m.newer",
    "    if some(n) = m.newer { n.older = some(e) }",
    "    m.newer = some(e)",
    "}",
    "u0 fm_move(&mut FmE e, &mut FmE m) {",
    "    fm_unlink(e)",
    "    fm_link_after(e, m)",
    "}",
    "u0 fm_move_twice(&mut FmE e, &mut FmE m) {",
    "    fm_move(e, m)",
    "    fm_move(e, m)",
    "}",
    "u0 fm_clear(&mut FmE e) {",
    "    e.newer = none",
    "    e.older = none",
    "}",
    "i32 fm_sum(&FmE e) {",
    "    mut i32 s = e.v",
    "    if some(n) = e.newer { s = (s + n.v * 3) % 1000 }",
    "    if some(o) = e.older { s = (s + o.v * 7) % 1000 }",
    "    s",
    "}",
    "u0 fm_mate(&mut FmP a, &mut FmP b) {",
    "    a.mate = some(b)",
    "    b.mate = some(a)",
    "}",
    "u0 fm_crush(&mut FmP a, &mut FmP b) { a.mate = some(b) }",
    "u0 fm_part(&mut FmP a) {",
    "    if some(m) = a.mate { m.mate = none }",
    "    a.mate = none",
    "}",
    "u0 fm_push(&mut FmN h, i32 v) {",
    "    mut n := new FmN(v, none, none, none)",
    "    mut ?*mut FmN rest = h.next",
    "    if some(mut r) = rest {",
    "        r.prev = some(&mut *n)",
    "        n.next = some(r)",
    "    }",
    "    n.prev = some(h)",
    "    h.next = some(n)",
    "}",
    "u0 fm_push_stale(&mut FmN h, i32 v) {",
    "    mut n := new FmN(v, none, none, none)",
    "    mut ?*mut FmN rest = h.next",
    "    if some(mut r) = rest { n.next = some(r) }",
    "    h.next = some(n)",
    "}",
    "u0 fm_drop_tail(&mut FmN h) { h.next = none }",
    "u0 fm_skip(&mut FmN h, u1 fix) {",
    "    mut ?*mut FmN victim = h.next",
    "    if some(mut x) = victim {",
    "        mut ?*mut FmN rest = x.next",
    "        if some(mut r) = rest {",
    "            if fix { r.prev = some(h) }",
    "            h.next = some(r)",
    "        }",
    "    }",
    "}",
    "u0 fm_peer(&mut FmN a, &mut FmN b) { a.peer = some(b) }",
    "u0 fm_unpeer(&mut FmN a) {",
    "    a.peer = none",
    "    if some(n) = &mut a.next { n.peer = none }",
    "}",
    "&mut FmN fm_last(&mut FmN h) {",
    "    mut &mut FmN t = h",
    "    mut i32 steps = 0",
    "    mut u1 more = true",
    "    while more {",
    "        more = false",
    "        if some(n) = &mut t.next {",
    "            if steps < 50 {",
    "                t = &mut *n",
    "                steps += 1",
    "                more = true",
    "            }",
    "        }",
    "    }",
    "    t",
    "}",
    "u0 fm_append(&mut FmN h, mut *mut FmN chain, u1 fix) {",
    "    t := fm_last(h)",
    "    if fix { chain.prev = some(t) }",
    "    t.next = some(chain)",
    "}",
    "i32 fm_len(&FmN h) {",
    "    mut i32 n = 1",
    "    mut ?&FmN cur = h.next",
    "    while some(c) = cur {",
    "        n += 1",
    "        if some(p) = c.prev { n += p.v % 3 }",
    "        cur = c.next",
    "    }",
    "    n",
    "}",
    "u0 fm_adopt(&mut FmT n) {",
    "    mut ?&mut FmT l = n.left",
    "    if some(c) = &mut l { c.parent = some(n) }",
    "    mut ?&mut FmT r = n.right",
    "    if some(c) = &mut r { c.parent = some(n) }",
    "}",
    "*mut FmT fm_rot(mut *mut FmT x) {",
    "    mut ?*mut FmT yo = x.left",
    "    if some(mut y) = yo {",
    "        x.left = y.right",
    "        fm_adopt(&mut *x)",
    "        y.parent = x.parent",
    "        x.parent = some(&mut *y)",
    "        y.right = some(x)",
    "        return y",
    "    }",
    "    x",
    "}",
    "*mut FmT fm_insert(?*mut FmT t, i32 key, u1 adopt) {",
    "    mut ?*mut FmT tt = t",
    "    if some(mut n) = tt {",
    "        if key < n.key {",
    "            n.left = some(fm_insert(n.left, key, adopt))",
    "        } else {",
    "            n.right = some(fm_insert(n.right, key, adopt))",
    "        }",
    "        if adopt { fm_adopt(&mut *n) }",
    "        if key % 3 == 0 { n = fm_rot(n) }",
    "        return n",
    "    }",
    "    new FmT(key, none, none, none)",
    "}",
    "?*mut FmT fm_remove(?*mut FmT t, i32 key, u1 clear) {",
    "    mut ?*mut FmT tt = t",
    "    if some(mut n) = tt {",
    "        if key < n.key {",
    "            n.left = fm_remove(n.left, key, clear)",
    "            return some(n)",
    "        }",
    "        if key > n.key {",
    "            n.right = fm_remove(n.right, key, clear)",
    "            return some(n)",
    "        }",
    "        mut ?*mut FmT child = n.left",
    "        if some(mut r) = n.right {",
    "            if clear { r.parent = none }",
    "            mut ?*mut FmT rest = child",
    "            child = some(r)",
    "            if some(mut l) = rest {",
    "                if clear { l.parent = none }",
    "            }",
    "        } else {",
    "            mut ?&mut FmT c = child",
    "            if clear { if some(cc) = &mut c { cc.parent = none } }",
    "        }",
    "        return child",
    "    }",
    "    none",
    "}",
    "i32 fm_depth(&?*mut FmT t) {",
    "    if some(n) = &*t {",
    "        mut i32 d = 1 + fm_depth(&n.left) + fm_depth(&n.right)",
    "        if some(p) = n.parent { d += p.key % 2 }",
    "        return d",
    "    }",
    "    0",
    "}",
];

impl Gen {
    /// The declarations of the mirror items.
    pub(super) fn mirror_items(&self) -> Vec<String> {
        MIRROR_HELPERS.iter().map(|s| s.to_string()).collect()
    }

    /// The functions `i32 fm_run<n>()` of the mirror scenarios of the program (in `percent` of the programs). They
    /// are drawn from a generator of their own, derived from the seed, so that the rest of a program does not
    /// depend on whether it has mirror scenarios.
    pub(super) fn mirror_scenarios(&mut self, percent: usize) -> Vec<Vec<String>> {
        let own = Rng::new(self.seed.wrapping_mul(0xD6E8_FEB8_6659_FD93));
        let outer = std::mem::replace(&mut self.rng, own);
        let count = if self.rng.chance(percent) { self.rng.range(1, 2) } else { 0 };
        let scenarios = (1..=count).map(|n| self.mirror_scenario(n)).collect();
        self.rng = outer;
        scenarios
    }

    /// The function `i32 fm_run<n>()` of one scenario (see the module documentation).
    fn mirror_scenario(&mut self, n: usize) -> Vec<String> {
        let mut out = vec![format!("i32 fm_run{n}() {{"), "    mut i32 cs = 0".to_string()];
        let (ne, np, nn) = (self.rng.range(2, 5), self.rng.range(2, 4), self.rng.range(2, 4));
        // the declaration order decides the order of destruction at the end of the scope
        let mut decls = vec![
            "    mut es := new [*mut FmE]".to_string(),
            "    mut ps := new [*mut FmP]".to_string(),
            "    mut ns := new [*mut FmN]".to_string(),
            "    mut ?*mut FmT root = none".to_string(),
        ];
        decls.rotate_left(self.rng.below(4));
        out.append(&mut decls);
        out.push(format!("    for i in 0..{ne} {{ es.push(new FmE(i, none, none)) }}"));
        out.push(format!("    for i in 0..{np} {{ ps.push(new FmP(i + 20, none)) }}"));
        out.push(format!("    for i in 0..{nn} {{ ns.push(new FmN(i + 40, none, none, none)) }}"));
        for _ in 0..self.rng.range(6, 22) {
            let op = self.mirror_op(ne, np, nn);
            out.push(format!("    {op}"));
        }
        out.push("    for i in 0..es.len { cs = (cs + fm_sum(&*es[i])) % 1000 }".to_string());
        out.push("    for i in 0..ns.len { cs = (cs + fm_len(&*ns[i])) % 1000 }".to_string());
        out.push("    cs = (cs + fm_depth(&root)) % 1000".to_string());
        // sometimes the links between the objects are cleared before the scope ends, sometimes a whole array dies
        // early while the others may link into it (they cannot: links stay inside one array)
        match self.rng.below(6) {
            0 => out.push("    for k in 0..es.len { fm_clear(&mut *es[k]) }".to_string()),
            1 => out.push("    es = new [*mut FmE]".to_string()),
            2 => out.push("    ns = new [*mut FmN]".to_string()),
            3 => out.push("    root = none".to_string()),
            _ => {}
        }
        out.push("    cs".to_string());
        out.push("}".to_string());
        out
    }

    /// One statement of a mirror scenario.
    fn mirror_op(&mut self, ne: usize, np: usize, nn: usize) -> String {
        let (i, j) = (self.rng.below(ne), self.rng.below(ne));
        let (p, q) = (self.rng.below(np), self.rng.below(np));
        let (a, b) = (self.rng.below(nn), self.rng.below(nn));
        let key = self.rng.below(16);
        let flag = if self.rng.chance(70) { "true" } else { "false" };
        let two = |xs: &str, f: &str, i: usize, j: usize| {
            format!("if {xs}.len > {i} && {xs}.len > {j} {{ {f}(&mut *{xs}[{i}], &mut *{xs}[{j}]) }}")
        };
        let one = |xs: &str, call: String, i: usize| format!("if {xs}.len > {i} {{ {call} }}");
        match self.rng.below(32) {
            // pairs of links: kept, half set, copied, unlinked, cleared
            0..=2 => two("es", "fm_pair", i, j),
            3 => two("es", "fm_half", i, j),
            4 => two("es", "fm_back", i, j),
            5 => two("es", "fm_steal", i, j),
            6 | 7 => one("es", format!("fm_unlink(&mut *es[{i}])"), i),
            8 => one("es", format!("fm_clear(&mut *es[{i}])"), i),
            9 => one("es", format!("cs = (cs + fm_sum(&*es[{i}])) % 1000"), i),
            // kills of an entry that may be linked
            10 => one("es", format!("es[{i}] = new FmE({}, none, none)", 100 + i), i),
            11 => "if es.len > 0 { discard es.pop() }".to_string(),
            // symmetric partners
            12 => two("ps", "fm_mate", p, q),
            13 => two("ps", "fm_crush", p, q),
            14 => one("ps", format!("fm_part(&mut *ps[{p}])"), p),
            15 => one("ps", format!("ps[{p}] = new FmP({}, none)", 120 + p), p),
            // chains: back links kept or left stale, nodes dropped, chains appended (also to themselves)
            16 | 17 => one("ns", format!("fm_push(&mut *ns[{a}], {key})"), a),
            18 => one("ns", format!("fm_push_stale(&mut *ns[{a}], {key})"), a),
            19 => one("ns", format!("fm_skip(&mut *ns[{a}], {flag})"), a),
            20 => one("ns", format!("fm_drop_tail(&mut *ns[{a}])"), a),
            21 => two("ns", "fm_peer", a, b),
            22 => one("ns", format!("fm_unpeer(&mut *ns[{a}])"), a),
            23 => format!("if ns.len > {a} + 1 {{ if some(h) = ns.pop() {{ fm_append(&mut *ns[{a}], h, {flag}) }} }}"),
            24 => one("ns", format!("ns[{a}] = new FmN({}, none, none, none)", 140 + a), a),
            25 => one("ns", format!("cs = (cs + fm_len(&*ns[{a}])) % 1000"), a),
            // a tree with parent links: adopted or not, rotated, nodes removed with or without clearing
            26 | 27 => format!("root = some(fm_insert(root, {key}, {flag}))"),
            28 => format!("root = fm_remove(root, {key}, {flag})"),
            // pinned windows over relinks of one entry
            30 => two("es", "fm_move", i, j),
            31 => two("es", "fm_move_twice", i, j),
            _ => "cs = (cs + fm_depth(&root)) % 1000".to_string(),
        }
    }
}
