"""Shared-mutable storage: one piece of `sync` storage, links to it (`&sync T`, `&mut sync T`) stored where the
analyses must follow them, and the end of the storage while some of them may still be held.

Every scenario declares the storage, takes a random sequence of steps that store links to it (in `sync` globals
behind locks, in a heap holder, in an array of links; read-only links made of writable ones by a function result
`ro(..)`, an assignment or an argument, in some scenarios the only read-only links; links handed to a task that is
joined at once), clear them again or not, and lock and grow the storage; then it ends the storage (overwrite, a move
into a callee, a pop, or the end of the scope) and reads or clears the holders. Many programs must fail a lifetime check; both builds must fail the same one. Some programs also call small
unrelated functions over other types (a checked box, a `sync` token, an intrusive list), which make the analyses of
those types differ from the scenario's.

  local_storage   a local `sync Cell`, linked directly (`&c`, `&mut c`) and locked by name; ends with the scope.
  heap_owner      an owner `*mut sync Cell`, overwritten by a new object or moved into a callee.
  read_only_owner an owner `*sync Cell`: read-only links only.
  field_owner     an owner `*mut sync Cell` in a field of a boxed struct; the field or the whole box is overwritten.
  array_owner     an owner in a growable array `[*mut sync Cell]`, popped or overwritten in place.
  optional_owner  an owner in an optional `?*mut sync Cell`, linked only through `if some(x) = &opt`; set to `none`
                  or to a new object.

A program holds a single scenario: the `Cell` type of the scenario (with or without an owner field) is declared once.
"""
from dataclasses import dataclass
from functools import partial

# the type of the storage, its link holders (two `sync` globals and a heap struct) and the functions over them
PRELUDE = '''struct Leaf(i64 x)
struct Cell(i64 v, [i64] items{leaf_field})
struct Outer(*mut sync Cell inner, i64 n)
sync ?&sync Cell stash_r = none
sync ?&mut sync Cell stash_w = none
struct H(?&sync Cell r, ?&mut sync Cell w)
u0 keep_r(&sync Cell l) {{ lock stash_r as mut s {{ s = some(l) }} }}
u0 keep_w(&mut sync Cell l) {{ lock stash_w as mut s {{ s = some(l) }} }}
u0 clear_r() {{ lock stash_r as mut s {{ s = none }} }}
u0 clear_w() {{ lock stash_w as mut s {{ s = none }} }}
u0 hold_r(&mut H h, &sync Cell l) {{ h.r = some(l) }}
u0 hold_w(&mut H h, &mut sync Cell l) {{ h.w = some(l) }}
u0 stash_to_h(&mut H h) {{
    mut ?&sync Cell got = none
    lock stash_r as s {{ got = s }}
    h.r = got
}}
u0 h_to_stash(&H h) {{ if some(l) = h.r {{ keep_r(l) }} }}
&sync Cell ro(&mut sync Cell l) {{ l }}
u0 drop_owner(*mut sync Cell p) {{ }}
u0 drop_ro(*sync Cell p) {{ }}
i64 read(&sync Cell l) {{
    mut i64 r = 0
    lock *l as v {{ r = v.v + v.items.len as i64 }}
    r
}}
u0 grow(&mut sync Cell l, i64 n) {{ lock *l as mut v {{ for i in 0..n {{ v.items.push(i) }} }} }}
i64 peek_r() {{
    mut ?&sync Cell got = none
    lock stash_r as s {{ got = s }}
    mut i64 r = -1
    if some(l) = got {{ r = read(l) }}
    r
}}
i64 peek_w() {{
    mut ?&mut sync Cell got = none
    lock stash_w as s {{ got = s }}
    mut i64 r = -1
    if some(l) = got {{
        grow(l, 3)
        r = read(l)
    }}
    r
}}'''

# unrelated functions, each with the call that `main` makes of it
NOISE = {
    'noise_box': '''struct B(i64 v)
struct HB(?&B seen)
u0 look_b(&mut HB h, &B b) { h.seen = some(b) }
i64 noise_box() {
    mut b := new B(1)
    hb := new HB(none)
    look_b(&mut *hb, &*b)
    hb.seen = none
    b = new B(2)
    b.v
}''',
    'noise_token': '''struct Tok(i64 id)
sync ?&sync Tok tstash = none
u0 keep_t(&sync Tok l) { lock tstash as mut s { s = some(l) } }
u0 clear_t() { lock tstash as mut s { s = none } }
i64 noise_token() {
    sync Tok t = Tok(3)
    keep_t(&t)
    clear_t()
    mut *mut sync Tok p = new Tok(4)
    keep_t(&*p)
    clear_t()
    p = new Tok(5)
    mut i64 r = 0
    lock *p as v { r = v.id }
    r
}''',
    'noise_list': '''struct Node(i64 v, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head, ?&mut Node tail)
impl List {
    u0 mut.push(i64 v) {
        node := new Node(v, none, this.tail)
        &mut Node t = &mut *node
        if some(old) = this.tail { old.next = some(node) } else { this.head = some(node) }
        this.tail = some(t)
    }
    i64 .sum_back() {
        mut i64 s = 0
        mut ?&Node cur = this.tail
        while some(n) = cur {
            s += n.v
            cur = n.prev
        }
        s
    }
}
i64 noise_list() {
    mut a := List(none, none)
    for i in 0..5 { a.push(i as i64) }
    a.sum_back()
}''',
}

# the statements that clear one holder
CLEARS = ['clear_r()', 'clear_w()', 'h.r = none', 'h.w = none', 'if links.len > 0 { discard links.pop() }']
# every holder cleared, before a tidy scenario ends the storage
CLEAR_ALL = ['clear_r()', 'clear_w()', 'h.r = none', 'h.w = none', 'while links.len > 0 { discard links.pop() }']
# the declarations of the holders in the scenario function
HOLDERS = ['h := new H(none, none)', 'mut [&sync Cell] links = new [&sync Cell]']


@dataclass
class Storage:
    """One piece of shared-mutable storage: its declaration, the expressions of a read-only and of a writable link
    to it (None if it has none; an optional is linked only through a pattern), and the statements that end it."""
    decl: str
    read: str
    write: str
    ends: list


def storage(shape, cell):
    """The storage of `shape`; `cell(k)` is a `Cell` value made of the number `k`."""
    if shape == 'local_storage':
        return Storage(f'sync Cell c = {cell(41)}', '&c', '&mut c', [])
    if shape == 'heap_owner':
        return Storage(f'mut *mut sync Cell p = new {cell(1)}', '&*p', '&mut *p',
                       [f'p = new {cell(7)}', 'drop_owner(p)'])
    if shape == 'read_only_owner':
        return Storage(f'mut *sync Cell p = new {cell(2)}', '&*p', None, [f'p = new {cell(8)}', 'drop_ro(p)'])
    if shape == 'field_owner':
        return Storage(f'mut o := new Outer(new {cell(3)}, 1)', '&*o.inner', '&mut *o.inner',
                       [f'o.inner = new {cell(9)}', f'o = new Outer(new {cell(10)}, 2)'])
    if shape == 'array_owner':
        return Storage(f'mut [*mut sync Cell] a = new [*mut sync Cell]\na.push(new {cell(4)})', '&*a[0]', '&mut *a[0]',
                       ['discard a.pop()', f'a[0] = new {cell(11)}'])
    if shape == 'optional_owner':
        return Storage(f'mut ?*mut sync Cell opt = some(new {cell(5)})', None, None,
                       ['opt = none', f'opt = some(new {cell(12)})'])
    raise ValueError(shape)


class Scenario:
    """The steps of one scenario over the storage `st`; all randomness goes through the builder `b`.

    In a `converted` scenario every read-only link to the storage is made of a writable one, so that no `&sync Cell`
    is taken of a place: an analysis that sees only those places misses the links."""

    def __init__(self, b, shape, st):
        self.b = b
        self.shape = shape
        self.st = st
        self.converted = st.write is not None and b.chance(0.4)

    def read_link(self):
        """The expression of a read-only link to the storage (not for an optional)."""
        if self.converted:
            return f'ro({self.st.write})'
        return self.st.read

    def with_read(self, call):
        """A statement applying `call` (a format with one `{}`) to a read-only link to the storage."""
        if self.st.read is None:
            return f'if some(x) = &opt {{ {call.format("&*x")} }}'
        return call.format(self.read_link())

    def store(self):
        """A statement that stores a link to the storage in a holder, or moves a link between holders."""
        b, st = self.b, self.st
        choices = [lambda: self.with_read('keep_r({})'), lambda: self.with_read('hold_r(&mut *h, {})'),
                   lambda: self.with_read('links.push({})'), lambda: 'stash_to_h(&mut *h)',
                   lambda: 'h_to_stash(&*h)']
        if st.read:
            choices.append(self.named_read)
        if st.write:
            choices += [lambda: f'keep_w({st.write})', lambda: f'hold_w(&mut *h, {st.write})',
                        lambda: f'keep_r(ro({st.write}))', lambda: f'hold_r(&mut *h, ro({st.write}))',
                        lambda: f'keep_r({st.write})', lambda: f'links.push({st.write})']
        return b.choice(choices)()

    def named_read(self):
        """A read-only link in a local variable (in a `converted` scenario assigned from a writable one), then stored
        or read."""
        name = self.b.fresh('lr')
        use = self.b.choice([f'keep_r({name})', f'hold_r(&mut *h, {name})', f'total += read({name})'])
        if self.converted:
            return f'&mut sync Cell w{name} = {self.st.write}\n&sync Cell {name} = w{name}\n{use}'
        return f'&sync Cell {name} = {self.read_link()}\n{use}'

    def use(self):
        """A statement that reads the storage through a held link or locks and grows it."""
        b, st = self.b, self.st
        choices = [lambda: 'total += peek_r()', lambda: 'total += peek_w()',
                   lambda: self.with_read('total += read({})')]
        if st.write:
            choices += [lambda: f'grow({st.write}, 2)', self.task]
        if self.shape == 'local_storage':
            choices.append(lambda: 'lock c as mut v { v.items.push(9) }')
        return b.choice(choices)()

    def task(self):
        """A writable link handed to a task that grows the storage, joined at once."""
        link, task = self.b.fresh('lw'), self.b.fresh('t')
        return f'&mut sync Cell {link} = {self.st.write}\n{task} := thread::spawn grow({link}, 4)\n{task}->join()'

    def after_end(self):
        """A statement after the end of the storage: a holder read or cleared."""
        return self.b.choice(CLEARS + ['total += peek_r()', 'total += peek_w()', 'stash_to_h(&mut *h)',
                                       'h_to_stash(&*h)'])

    def body(self):
        """The statements of the scenario function, which returns the sum of what it read."""
        b, st = self.b, self.st
        step_kinds = [self.store] * 5 + [lambda: b.choice(CLEARS)] * 2 + [self.use] * 2
        steps = [b.choice(step_kinds)() for _ in range(b.randint(1, 6))]
        if b.chance(0.5):
            steps += CLEAR_ALL
        end = b.choice(st.ends + [None]) if st.ends else None
        after = [self.after_end() for _ in range(b.randint(0, 3))] if end else []
        # holders declared before the storage outlive it at the end of the scope
        decls = HOLDERS + [st.decl] if b.chance(0.5) else [st.decl] + HOLDERS
        return ['mut i64 total = 0', *decls, *steps, *([end] if end else []), *after, 'total']


def cell_constructor(with_leaf):
    """`cell(k)`: a `Cell` value made of the number `k`, with an owner field if `with_leaf`."""
    if with_leaf:
        return lambda k: f'Cell({k}, new [{k}, {k + 1}], some(new Leaf({k})))'
    return lambda k: f'Cell({k}, new [{k}, {k + 1}])'


def scenario(b, shape):
    """Adds one scenario over storage of `shape`: its function and the lines of `main` that call it."""
    with_leaf = b.chance(0.3)
    b.uses.add('std.thread')
    b.item('sync_prelude', PRELUDE.format(leaf_field=', ?*mut Leaf leaf' if with_leaf else ''))
    name = b.fresh('sc')
    b.function(f'i64 {name}()', Scenario(b, shape, storage(shape, cell_constructor(with_leaf))).body())
    b.main += main_lines(b, name)


def main_lines(b, name):
    """The lines of `main` that call the scenario function `name` and some of the unrelated functions (before or
    after it), read or clear the stashes it may have left behind, and print the sum of what they returned."""
    total = f'{name}_t'
    noise = [n for n in NOISE if b.chance(0.5)]
    for n in noise:
        b.item(n, NOISE[n])
    calls = [f'{total} += {n}()' for n in noise]
    noise_first = b.chance(0.5)
    peeks = [b.choice([f'{total} += peek_r()', f'{total} += peek_w()', 'clear_r()', 'clear_w()'])
             for _ in range(b.randint(0, 2))]
    return [f'mut i64 {total} = 0', *(calls if noise_first else []), f'{total} += {name}()', *peeks,
            *([] if noise_first else calls), f'io::println(f"{name} {{{total}}}")']


SHAPES = {name: partial(scenario, shape=name) for name in ['local_storage', 'heap_owner', 'read_only_owner',
                                                           'field_owner', 'array_owner', 'optional_owner']}
