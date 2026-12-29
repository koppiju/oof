"""Element ranges: what is known about the elements of fixed arrays and slices (constant elements, ranges of
elements read through slices and callees) and when a write must end it.

  array_flow    fixed arrays of constants, views (slices) into them that are redirected, swapped and re-sliced,
                elements read directly, through views and through callees (`get`, `least`, `last`, ...), and used as
                divisors, table indices and addends that may overflow; writes and reassignments in between.
  fixed_slices  slices of fixed arrays (local, field, nested field, slices of slices): an element is tested, then
                written through a slice, an element link, a callee or a raw address kept by a callee, then used as
                a divisor, an index or an addend.
  nested_lengths arrays of growable arrays (a struct field, a local fixed or growable array) read through a second
                view (a link returned by a callee, a slice, a raw pointer cast to another type); the lengths are
                tested through one view, an inner array is replaced through the other (or by a callee), and the
                element is read through the first view.
"""
from ..builder import nested, unsafe_block


ARRAY_FLOW_ITEMS = '''u32 opaque(u32 k) { k % 4 }
u32 get([]u32 s, usize i) { s[i] }
u32 getl(&[u32; 4] s, usize i) { s[i] }
u32 get2([]u32 s, []u32 o, usize i) { if i > 1 { s[i] } else { o[i] } }
u32 getm(mut []u32 s, []u32 o, usize i) {
    if i > 1 { s = o }
    s[i]
}
u32 getr([]u32 s, []u32 o, usize i) {
    mut r := s[i]
    if i == 3 { r = o[i] }
    r
}
u32 least([]u32 s) {
    mut r := s[0]
    for x in s { if x < r { r = x } }
    r
}
u32 last([]u32 s, usize i) {
    mut r := s[0]
    mut j := 0usize
    while j <= i {
        r = s[j]
        j += 1
    }
    r
}
u0 wr([]mut u32 s, usize i, u32 v) { s[i] = v }
u0 wl(&mut [u32; 4] s, usize i, u32 v) { s[i] = v }
u0 redirect(&mut []u32 a, []u32 b) { *a = b }
[u32; 4] mk(u32 v) { [v; 4] }
u32 three() { 3 }
u32 small(u32 k) { if k > 5 { 1 } else { 2 } }
u32 maybe0(u32 k) { if k > 5 { 0 } else { 2 } }'''

CONSTS = [0, 1, 2, 3, 5, 7, 300, 4000000000]
ARRAYS, VIEWS = ['a', 'b', 'c'], ['v', 'w']


class _ArrayFlow:
    def __init__(self, b):
        self.b = b

    def literal(self):
        b = self.b
        if b.chance(0.3):
            return f'[{b.choice(CONSTS)}u32; 4]'
        return '[' + ', '.join(f'{b.choice(CONSTS)}u32' if j == 0 else str(b.choice(CONSTS)) for j in range(4)) + ']'

    def index(self):
        return self.b.choice(['i', '0', '1', '2', '3', 'i'])

    def source(self):
        b = self.b
        A, B, V, W = b.choice(ARRAYS), b.choice(ARRAYS), b.choice(VIEWS), b.choice(VIEWS)
        return b.choice([
            f'{A}[{self.index()}]', f'{A}[{self.index()}]', f'{V}[{self.index()}]', f'get({V}, i)', f'get({A}[..], i)',
            f'getl(&{A}, i)', f'get2({V}, {W}, i)', f'getm({V}, {W}, i)', f'getr({A}[..], {B}[..], i)',
            f'least({V})', f'last({A}[..], i)', 'three()', 'small(k)', 'maybe0(k)', f'get({A}[1..], 0)',
            f'getm({A}[..], {B}[..], i)'])

    def sink(self):
        use = self.b.randint(0, 3)
        x = f'x = {self.source()}'
        return [x, ['acc = acc +% (1000 / x)\nio::println(f"d {acc}")',
                    'acc = acc +% (x + 4294967000)\nio::println(f"o {acc}")',
                    'acc = acc +% tbl[x as usize]\nio::println(f"b {acc}")',
                    'acc = acc +% (x * 1000000)\nio::println(f"m {acc}")'][use]]

    def mutate(self):
        b = self.b
        A, B, V, W, c = b.choice(ARRAYS), b.choice(ARRAYS), b.choice(VIEWS), b.choice(VIEWS), b.choice(CONSTS)
        return b.choice([
            f'{A} = {self.literal()}', f'{A} = {self.literal()}', f'{A} = {self.literal()}',
            f'{A}[{self.index()}] = {c}', f'wr({A}[..], i, {c})', f'wl(&mut {A}, i, {c})', f'swap(&mut {A}, &mut {B})',
            f'{A} = mk({c})', f'{A} = {B}', f'{V} = {A}[..]', f'{V} = {A}[..]', f'{V} = {A}[1..]', f'{V} = {W}',
            f'redirect(&mut {V}, {A}[..])', f'swap(&mut {V}, &mut {W})', 'i = opaque(k) as usize', 'k += 1',
            f'{V} = {V}[1..]'])

    def statements(self, count, depth):
        b, out = self.b, []
        for _ in range(count):
            q = b.rng.random()
            if q < 0.45:
                out += self.sink()
            elif q < 0.85 or depth > 1:
                out.append(self.mutate())
            elif q < 0.93:
                out += [f'if opaque(k) == {b.randint(0, 3)} {{'] + self.statements(b.randint(1, 3), depth + 1) + ['}']
            else:
                out += ['j = 0', 'while j < 2 {'] + self.statements(b.randint(1, 3), depth + 1) + ['j += 1', '}']
        return out


def array_flow(b):
    b.item('array_flow', ARRAY_FLOW_ITEMS)
    flow = _ArrayFlow(b)
    name = b.fresh('af')
    body = ['tbl := [1u32, 2, 3, 4, 5, 6, 7, 8]', f'mut a := {flow.literal()}', f'mut b := {flow.literal()}',
            f'mut c := {flow.literal()}', 'mut v := a[..]', 'mut w := b[..]', 'mut i := 0usize',
            f'mut k := {b.randint(0, 7)}u32', 'mut j := 0u32', 'mut x := 1u32', 'mut acc := 0u32']
    body += flow.statements(b.randint(6, 15), 0)
    body.append('io::println(f"end {acc} {x} {i} {j} {k} {v.len} {w.len} {a[0]} {b[0]} {c[0]}")')
    b.function(f'u0 {name}()', body)
    b.main.append(f'{name}()')


def fixed_slices(b):
    name = b.fresh('fs')
    ty = b.choice(['u32', 'u8', 'i64', 'usize'])
    holder = b.choice(['local', 'local', 'field', 'nested'])
    if holder != 'local':
        b.item('S' + ty, f'struct S{ty}([{ty}; 4] arr, {ty} k)')
    if holder == 'local':
        decl, base = f'mut a := [5{ty}, 1, 2, 3]', 'a'
    elif holder == 'field':
        decl, base = f'mut s := S{ty}([5{ty}, 1, 2, 3], 9)', 's.arr'
    else:
        b.item('W' + ty, f'struct W{ty}(S{ty} s, u8 t)')
        decl, base = f'mut w := W{ty}(S{ty}([5{ty}, 1, 2, 3], 9), 1)', 'w.s.arr'
    idx = b.choice([0, 1])
    # a slice that reaches element `idx`, and the index of the element in the slice
    sexpr, sidx = b.choice([(f'{base}[..]', idx), (f'{base}[{idx}..]', 0), (f'{base}[..][{idx}..]', 0),
                            (f'{base}[..3][{idx}..]', 0), (f'{base}[0..4]', idx)])
    big = '250' if ty == 'u8' else '100000'
    b.item('zero' + ty, f'u0 zero{ty}([]mut {ty} s, usize i) {{ s[i] = 0 }}')
    b.item('big' + ty, f'u0 big{ty}([]mut {ty} s, usize i) {{ s[i] = {big} }}')
    b.item('zl' + ty, f'u0 zl{ty}(&mut {ty} e) {{ *e = 0 }}')
    b.item('KEPT', '@tls mut usize KEPT = 0')
    b.item('keep' + ty, f'u0 keep{ty}([]mut {ty} s) {{ KEPT = (s as #mut {ty}) as usize }}')
    b.item('poke' + ty, f'u0 poke{ty}(usize k, {ty} v) {{ unsafe {{\n'
                        f'    p := KEPT as #mut {ty}\n    *(p + k) = v\n}} }}')
    b.item('sum' + ty, f'{ty} sum{ty}([]{ty} s) {{\n    mut {ty} t = 0\n    for x in s {{ t = t + x % 3 }}\n    t\n}}')
    use = b.choice(['div', 'div', 'index', 'over', 'sum'])
    bad = '0' if use == 'div' else big
    element_write = f'{{ e := &mut {base}[{idx}]\n    *e = {bad} }}'
    writer = b.choice([
        f'zero{ty}({sexpr}, {sidx})' if bad == '0' else f'big{ty}({sexpr}, {sidx})',
        f'{{ []mut {ty} t = {sexpr}\n    t[{sidx}] = {bad} }}',
        element_write,
        f'zl{ty}(&mut {base}[{idx}])' if bad == '0' else element_write,
        f'{{ []mut {ty} t = {sexpr}\n    []mut {ty} u = t[..]\n    u[{sidx}] = {bad} }}',
        f'keep{ty}({sexpr})\npoke{ty}({sidx}, {bad})',
        f'keep{ty}({base}[..])\npoke{ty}({idx}, {bad})'])
    guarded = nested(writer)
    el = f'{base}[{idx}]'
    if use == 'div':
        lines = [decl, f'if {el} != 0 {{', *guarded, f'    return 10 / {el}', '}', '0']
    elif use == 'index':
        lines = [decl, f'if ({el} as usize) < 8 {{', *guarded, '    v := [1u32, 2, 3, 4, 5, 6, 7, 8]',
                 f'    return (v[{el} as usize] as {ty})', '}', '0']
    elif use == 'over':
        lines = [decl, writer, f'{el} + 10']
    else:
        lines = [decl, f'n := {base}[..].len', writer, f'mut {ty} t = 0', f'for i in 0..n {{ t = t + {base}[i] % 7 }}',
                 f't + sum{ty}({base}[..]) + {el} / ({el} + 1)']
    b.function(f'{ty} {name}()', lines)
    b.print_call(name)


NESTED_ITEMS = '''struct NS([[u64]] m)
struct NA([[u64]] m)
struct NB([[i64]] m)
&mut [[u64]] nid(&mut [[u64]] w) { w }
u0 nzap([]mut [u64] s) { s[0] = new [7u64] }'''
NESTED_INIT = 'new [1u64, 2, 3], new [1u64]'


def nested_lengths(b):
    b.item('nested', NESTED_ITEMS)
    name = b.fresh('nl')
    storage = b.choice(['field', 'fixed', 'growable', 'raw'])
    if storage == 'raw':
        decl, base = [f'mut s := NA(new [{NESTED_INIT}])', 'rp := (&mut s as #mut NA) as #mut NB'], 's.m'
        view, cast = '(*rp).m', ' as u64'
        writes = ['s = NA(new [new [7u64]])', 's.m[0] = new [7u64]', 's.m = new [new [7u64]]', 'nzap(s.m[..])']
    else:
        decl, base = {'field': ([f'mut s := NS(new [{NESTED_INIT}])'], 's.m'),
                      'fixed': ([f'mut arr := [{NESTED_INIT}]'], 'arr'),
                      'growable': ([f'mut v := new [{NESTED_INIT}]'], 'v')}[storage]
        reader = b.choice(['slice', 'slice'] + (['link'] if storage != 'fixed' else []))
        if reader == 'link':
            decl = decl + [f'r := nid(&mut {base})']
            view = 'r'
        else:
            decl = decl + [f'[]mut [u64] r = {base}[..]']
            view = 'r'
        cast = ''
        writes = [f'{base}[0] = new [7u64]', f'nzap({base}[..])', f'{view}[0] = new [7u64]']
        if reader == 'slice':
            writes.append(f'nzap({view})')
        writes += {'field': ['s = NS(new [new [7u64]])', 's.m = new [new [7u64]]'],
                   'fixed': ['arr = [new [7u64], new [7u64]]'], 'growable': ['v = new [new [7u64]]']}[storage]
    tested, used = b.choice([(view, view), (view, view), (base, view), (view, base)])
    body = decl + [f'if i < {tested}.len {{', f'    if j < {tested}[i].len {{', f'        {b.choice(writes)}',
                   f'        return {used}[i][j]{cast}', '    }', '}', '0']
    if storage == 'raw':
        body = decl + unsafe_block('\n'.join(body[2:-1])) + ['0']
    b.function(f'u64 {name}(usize i, usize j)', body)
    for i, j in b.choice([[(0, 2)], [(0, 2), (1, 0)], [(0, 0), (0, 2)]]):
        b.print_call(name, f'{i}, {j}')


SHAPES = {'array_flow': array_flow, 'fixed_slices': fixed_slices, 'nested_lengths': nested_lengths}
