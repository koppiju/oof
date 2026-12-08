#!/usr/bin/env python3
"""Generates a large, realistic oof program to measure how the compile time scales with the program size.

usage: gen_program.py <out-dir> <modules> <functions-per-module>

The program is a directory with `main.oof` and the modules `m0.oof` .. `m<N-1>.oof` (imported as `src.mK`); build it
with `oofc build <out-dir>/main.oof` (or `oofc check`, `--time-passes`). Every module declares a few types (a copy
struct with derived `Eq`/`Fmt`, an error enum, a record with a growable array and an optional, a store with a `Map`
and a `Deque`, an intrusive list of nodes threaded by links and owned by a buffer of owners, a `sync` counter) and
`M` functions that cycle through eight shapes: lookups that fail with an error, a generic maximum, loops over arrays
with index arithmetic, optionals, f-strings and `Fmt`, the intrusive list, lock blocks in spawned contexts, and calls
into two earlier modules (so the call graph spans the whole program). `main` runs every module once.

The output depends only on the arguments (no randomness), so two runs give the same program. Sizes: one module
with `M` functions is about `12 * M + 70` lines, e.g. `40 × 25` ≈ 15 k lines, `100 × 40` ≈ 55 k lines.
"""
import os
import sys

HEADER = """\
// module m{k} of a generated scaling program ({n} modules × {m} functions)
use std.collections::{{ Deque, Map }}
use std.thread
{imports}
/// A point of module {k}.
@copy
@impl(Eq, Fmt)
pub struct P{k}(i64 x, i64 y)

/// The errors of module {k}.
@copy
@impl(Fmt)
pub enum E{k}(NotFound(u32 id), Overflow, Empty)

/// A record: an id, a name, values and maybe an anchor point.
@impl(Fmt)
pub struct Rec{k}(u32 id, [char] name, [i64] vals, ?P{k} anchor)

/// A node of an intrusive list: owned by `Chain{k}.nodes`, threaded by links.
struct Node{k}(i64 v, ?&mut Node{k} next)

/// An intrusive list: the nodes are owned by a buffer of owners, the list order is made of links.
pub struct Chain{k}([*mut Node{k}] nodes, ?&mut Node{k} head, i64 n)

impl Chain{k} {{
    pub Chain{k} create() {{ Chain{k}(new [*mut Node{k}], none, 0) }}

    pub u0 mut.add(i64 v) {{
        node := new Node{k}(v, this.head)
        this.head = some(&mut *node)
        this.nodes.push(node)
        this.n += 1
    }}

    pub i64 .sum() {{
        mut i64 s = 0
        mut ?&Node{k} cur = this.head
        while some(e) = cur {{
            s += e.v
            cur = e.next
        }}
        s
    }}
}}

/// The state of module {k}: records by id, a queue of points, a running total.
pub struct Store{k}(Map[u32, Rec{k}] recs, Deque[P{k}] queue, i64 total)

impl Store{k} {{
    pub Store{k} create() {{ Store{k}(Map[u32, Rec{k}](), Deque[P{k}](), 0) }}

    pub u0 mut.put(u32 id, i64 v) {{
        mut vals := new [i64]
        for i in 0..(id % 5 + 1) {{ vals.push(v + i as i64) }}
        discard this.recs.insert(id, Rec{k}(id, f"rec{{id}}", vals, some(P{k}(v, -v))))
        this.queue.push_back(P{k}(id as i64, v))
        this.total += v
    }}

    pub i64 .value(u32 id) !E{k} {{
        r := this.recs.get(&id) else {{ oof::NotFound(id) }}
        if r.vals.len == 0 {{ oof::Empty }}
        mut i64 s = 0
        for &x in r.vals {{ s += *x }}
        s
    }}
}}

sync i64 counter{k} = 0

i64 bump{k}(i64 n) {{
    for _ in 0..n {{
        lock counter{k} as mut c {{ c += 1 }}
    }}
    n
}}
"""

# The function shapes; `{k}`/`{j}` are the module and function index, `{dep}` the function called in another module.
SHAPES = [
    """\
pub i64 lookup_{k}_{j}(&Store{k} s, u32 id) !E{k} {{
    v := s.value(id)!
    if v > 1000000 {{ oof::Overflow }}
    w := s.value(id + 1) catch e {{
        match e {{
            E{k}::NotFound(_) => 0,
            _ => 1,
        }}
    }}
    v + w + {j}
}}
""",
    """\
pub T largest_{k}_{j}[T: Ord + Copy]([]T xs, T start) {{
    mut best := start
    for &x in xs {{
        if *x > best {{ best = *x }}
    }}
    best
}}
""",
    """\
pub i64 mix_{k}_{j}(i64 seed) {{
    mut [i64] a = new [i64]
    for i in 0..16 {{ a.push((seed * 31 + i as i64 * {j}) % 1009) }}
    mut i64 acc = 0
    for i in 1..a.len {{
        if a[i] > a[i - 1] {{ acc += a[i] - a[i - 1] }} else {{ acc -= 1 }}
    }}
    while acc > 5000 {{ acc /= 2 }}
    acc + largest_{k}_{jg}(&a, 0)
}}
""",
    """\
pub ?P{k} near_{k}_{j}(&Store{k} s, i64 limit) {{
    for &p in s.queue {{
        if p.x + p.y > limit {{ return some(*p) }}
    }}
    r := s.recs.get(&{j}u32) else return none
    r.anchor
}}
""",
    """\
pub [char] show_{k}_{j}(&Store{k} s, u32 id) {{
    mut [char] out = new [char]
    if some(r) = s.recs.get(&id) {{
        out = f"{{r}} / {{r.vals.len}} values"
    }} else {{
        e := E{k}::NotFound(id)
        out = f"missing: {{e}}"
    }}
    p := near_{k}_{jn}(s, {j}) else P{k}(0, 0)
    f"{{out}} near {{p}} ({{p == P{k}(0, 0)}})"
}}
""",
    """\
pub i64 chain_{k}_{j}(i64 n) {{
    mut c := Chain{k}::create()
    for i in 0..n {{ c.add(i * {j} + 1) }}
    c.sum() + c.n
}}
""",
    """\
pub i64 par_{k}_{j}(i64 n) {{
    workers := for _ in 0..2 {{
        thread::spawn {{ bump{k}(n) }}
    }}
    mut i64 started = 0
    for w in workers {{ started += w->join() }}
    lock counter{k} as c {{ started += c % 7 }}
    started
}}
""",
    """\
pub i64 call_{k}_{j}(i64 seed) {{
    {mut}i64 r = mix_{k}_{jm}(seed)
{deps}    r
}}
""",
]


def shape_index(j):
    return j % len(SHAPES)


def latest(j, shape):
    """The index of the last function before `j` of the given shape (its own index if there is none)."""
    for i in range(j, -1, -1):
        if shape_index(i) == shape:
            return i
    return j


def deps_of(k):
    """The earlier modules that module k calls: its predecessor and the one at half its index."""
    return sorted({d for d in (k - 1, k // 2) if 0 <= d < k})


def function(k, j, m):
    shape = shape_index(j)
    deps = ""
    if shape == 7:
        for d in deps_of(k):
            target = latest(min(j, m - 1), 2)
            if shape_index(target) == 2:
                deps += f"    r += m{d}::mix_{d}_{target}(r % 97)\n"
    return SHAPES[shape].format(k=k, j=j, jg=latest(j, 1), jn=latest(j, 3), jm=latest(j, 2), deps=deps, mut="mut " if deps else "")


def run_function(k, m):
    lines = [f"/// Runs every function of module {k} once and returns a checksum.",
             f"pub i64 run_{k}(i64 seed) {{",
             f"    mut s := Store{k}::create()",
             f"    for i in 0..8u32 {{ s.put(i, seed + i as i64) }}",
             "    mut i64 sum = 0"]
    for j in range(m):
        shape = shape_index(j)
        call = {
            0: f"(lookup_{k}_{j}(&s, {j % 8}u32) catch 0)",
            1: f"largest_{k}_{j}(&[seed, {j}], 0)",
            2: f"mix_{k}_{j}(seed)",
            3: f"(near_{k}_{j}(&s, {j}) else P{k}(1, 1)).x",
            4: f"show_{k}_{j}(&s, {j % 10}u32).len as i64",
            5: f"chain_{k}_{j}({j % 6 + 2})",
            6: f"par_{k}_{j}(3)",
            7: f"call_{k}_{j}(seed)",
        }[shape]
        lines.append(f"    sum = (sum + {call}) % 1000003")
    lines += ["    sum + s.total", "}", ""]
    return "\n".join(lines)


def module(k, n, m):
    imports = "".join(f"use src.m{d}\n" for d in deps_of(k))
    parts = [HEADER.format(k=k, n=n, m=m, imports=imports)]
    parts += [function(k, j, m) for j in range(m)]
    parts.append(run_function(k, m))
    return "\n".join(parts)


def main_module(n):
    lines = ["// the entry of a generated scaling program", "use std.io"]
    lines += [f"use src.m{k}" for k in range(n)]
    lines += ["", "u8 main() {", "    mut i64 total = 0"]
    lines += [f"    total = (total + m{k}::run_{k}(total % 13)) % 1000003" for k in range(n)]
    lines += ['    io::println(f"checksum {total}")', "    0", "}", ""]
    return "\n".join(lines)


def generate(out, n, m):
    os.makedirs(out, exist_ok=True)
    for k in range(n):
        with open(os.path.join(out, f"m{k}.oof"), "w") as f:
            f.write(module(k, n, m))
    with open(os.path.join(out, "main.oof"), "w") as f:
        f.write(main_module(n))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    generate(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
