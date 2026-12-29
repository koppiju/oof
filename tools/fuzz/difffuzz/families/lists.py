"""The list scenarios of the object-invariant family (`box_moves`, `inline_parts`, `linked_overwrite`; see
`object_invariants.py`): a doubly linked list whose `tail` links into its own nodes, kept in variables, boxes,
holder fields and inline parts of other structs.
"""
import itertools


LIST_ITEMS = '''struct Node(i64 value, ?*mut Node next, ?&mut Node prev)

struct List(?*mut Node head, ?&mut Node tail, i64 len)

impl List {
    List empty() { List(none, none, 0) }

    u0 mut.push_back(i64 value) {
        node := new Node(value, none, this.tail)
        &mut Node new_tail = &mut *node
        if some(t) = this.tail {
            t.next = some(node)
        } else {
            this.head = some(node)
        }
        this.tail = some(new_tail)
        this.len += 1
    }

    i64 .backward() {
        mut i64 h = 0
        mut ?&Node cur = this.tail
        while some(n) = cur {
            h = h * 10 + n.value
            cur = n.prev
        }
        h
    }
}

u0 nop(i64 v) { io::println(f"{v}") }
i64 opaque(i64 v) { v }
u0 settail(&mut List l, ?&mut Node t) { l.tail = t }
?&mut Node gettail(&mut List l) { l.tail }
u0 pophead(&mut List l) {
    ?*mut Node _h = l.head
    l.head = none
}'''

FIELDS = ('head', 'tail', 'len')


def field(place, name):
    """The field `name` of the place `place` (`*b` is written `b.f`: the box is dereferenced implicitly)."""
    return (place[1:] if place[0] == '*' else place) + '.' + name


def _check_lists(places):
    """Statements that read every list in `places` and break its tail link before it is destroyed."""
    lines = []
    for p in places:
        lines += [f'if some(t) = {field(p, "tail")} {{ x += t.value }}', f'x += {field(p, "backward")}()',
                  f'{field(p, "tail")} = none']
    return lines


class _ListOps:
    """The operations that leave the initialisation of every list as it is (shared by the list shapes)."""

    def __init__(self, b, full_lists):
        self.b = b
        self.full_lists = full_lists
        self.value = 1

    def push(self, place):
        self.value += 1
        return f'{field(place, "push_back")}({self.value})'

    def tail_source(self):
        lists = self.full_lists()
        if lists and self.b.chance(0.6):
            return field(self.b.choice(lists), 'tail')
        return self.b.choice(['none', 'keep'])

    def common(self, kind, y, z):
        """`kind` applied to the full lists `y` and `z`, or None if `kind` is not a common operation."""
        b = self.b
        if kind == 'park' and y != z:
            lines = [f'{field(z, "tail")} = {field(y, "tail")}']
            if b.chance(0.6):
                lines.append(f'{field(y, "tail")} = none')
            return lines
        if kind == 'tailnone':
            return [f'{field(y, "tail")} = none']
        if kind == 'pop':
            return ['{', f'    ?*mut Node _h = {field(y, "head")}', f'    {field(y, "head")} = none', '}']
        if kind == 'keep':
            return [f'keep = {field(y, "tail")}']
        if kind == 'unkeep':
            return [f'{field(y, "tail")} = keep'] + (['keep = none'] if b.chance(0.5) else [])
        if kind == 'read':
            return [f'if some(t) = {field(y, "tail")} {{ x += t.value }}']
        if kind == 'push':
            return [self.push(y)]
        if kind == 'settail' and y != z:
            return [f'settail(&mut {y}, {field(z, "tail")})']
        if kind == 'gettail':
            return [f'keep = gettail(&mut {y})']
        if kind == 'pophead':
            return [f'pophead(&mut {y})']
        if kind == 'nop':
            return ['nop(1)']
        return None


def box_moves(b):
    b.item('List', LIST_ITEMS)
    b.item('Keep', 'struct Keep(?&mut List r, i64 k)')
    b.item('Holder', 'struct Holder(*mut List inner, i64 k)')
    b.item('takebox', 'List takebox(*mut List b) { *b }')
    b.item('rebox', '*mut List rebox(List l) { new l }')
    nv, nb = b.randint(1, 2), b.randint(1, 2)
    places = [f'v{i}' for i in range(nv)] + [f'*b{i}' for i in range(nb)] + ['*hv.inner', '*hb.inner']
    init = {p: set(FIELDS) for p in places}
    gone = set()   # boxes whose owner was moved away

    def full(p):
        return p not in gone and len(init[p]) == 3

    def fulls():
        return [p for p in places if full(p)]

    def live():
        return [p for p in places if p not in gone]

    ops = _ListOps(b, fulls)
    out = [f'mut v{i} := List::empty()' for i in range(nv)] + [f'mut b{i} := new List::empty()' for i in range(nb)]
    out += ['mut hv := Holder(new List::empty(), 1)', 'mut hb := new Holder(new List::empty(), 2)',
            'kp := new Keep(none, 0)', 'mut ?&mut Node keep = none', 'mut i64 x = 0', 'c := opaque(1)']
    for p in places:
        out += [ops.push(p) for _ in range(b.randint(0, 3))]

    def neutral():
        lists = fulls()
        if not lists:
            return ['nop(2)']
        kind = b.choice(['park', 'tailnone', 'pop', 'pop', 'link', 'wlink', 'wlink', 'unlink', 'nop', 'keep', 'unkeep',
                         'read', 'push', 'settail', 'gettail', 'pophead', 'swapmove'])
        y, z = b.choice(lists), b.choice(lists)
        lines = ops.common(kind, y, z)
        if lines is not None:
            return lines
        if kind == 'link':
            return [f'kp.r = some(&mut {y})']
        if kind == 'wlink':
            src = field(z, 'tail') if b.chance(0.6) else b.choice(['none', 'keep'])
            return [f'if some(r) = kp.r {{ r.tail = {src} }}']
        if kind == 'unlink':
            return ['kp.r = none']
        if kind == 'swapmove' and y != z and y[0] != '*':
            if z[0] != '*' or b.chance(0.1):
                tmp = b.fresh('tmp')
                return [f'{tmp} := {y}', f'{y} = {z}', f'{z} = {tmp}']
            return ['nop(3)']
        return ['nop(4)']

    for _ in range(b.randint(4, 14)):
        kind = b.choice(['move'] * 3 + ['refill'] * 2 + ['rebox'] * 2 + ['take', 'hmove', 'hrefill'] + ['cond'] * 2
                        + ['neutral'] * 8)
        lists = fulls()
        if kind == 'move' and lists:
            y = b.choice(lists)
            targets = [p for p in live() if p != y and (p[0] != '*' or b.chance(0.08))]
            if targets:
                x = b.choice(targets)
                out.append(f'{x} = {y}')
                init[y], init[x] = set(), set(FIELDS)
        elif kind == 'rebox' and lists:
            y = b.choice(lists)
            boxes = [p for p in places if p[0] == '*' and p != y and (p in gone or len(init[p]) in (0, 3))
                     and not (p in gone and p == '*hb.inner')]
            if boxes:
                box = b.choice(boxes)
                out.append(f'{box[1:]} = ' + b.choice([f'new {y}', f'rebox({y})']))
                init[y], init[box] = set(), set(FIELDS)
                gone.discard(box)
        elif kind == 'take':
            boxes = [p for p in lists if p.startswith('*b')]
            variables = [p for p in live() if p[0] != '*']
            if boxes and variables:
                box, v = b.choice(boxes), b.choice(variables)
                out.append(f'{v} = takebox({box[1:]})')
                gone.add(box)
                init[v] = set(FIELDS)
        elif kind == 'hmove' and full('*hb.inner') and '*hv.inner' not in gone:
            out.append('hv = *hb')
            gone.add('*hb.inner')
            init['*hv.inner'] = set(FIELDS)
        elif kind == 'hrefill' and '*hb.inner' in gone and lists:
            y = b.choice(lists)
            if y != '*hb.inner':
                out.append(f'*hb = Holder(new {y}, 3)')
                init[y] = set()
                gone.discard('*hb.inner')
                init['*hb.inner'] = set(FIELDS)
        elif kind == 'refill':
            candidates = live()
            if candidates:
                x, f = b.choice(candidates), b.choice(FIELDS)
                if f not in init[x]:
                    value = '0' if f == 'len' else b.choice(['none', 'none', 'keep']) if f == 'tail' else 'none'
                    out.append(f'{field(x, f)} = {value}')
                    init[x].add(f)
        elif kind == 'cond':
            out.append(f'if c == {b.choice([0, 1, 1])} {{')
            for _ in range(b.randint(1, 3)):
                out += ['    ' + s for s in neutral()]
            if b.chance(0.4):
                out.append('} else {')
                for _ in range(b.randint(1, 2)):
                    out += ['    ' + s for s in neutral()]
            out.append('}')
        else:
            out += neutral()
    out += ['if some(t) = keep { x += t.value }', 'keep = none',
            'if some(r) = kp.r { if some(t) = r.tail { x += t.value } }', 'kp.r = none']
    out += _check_lists(fulls())
    name = b.fresh('bm')
    b.function(f'i64 {name}()', out + ['x'])
    b.print_call(name)


OUTER = 'struct Outer(List inner, i64 k)'
INLINE_ITEMS = '''struct Deep(Outer o, List side, i64 z)
struct OHolder(*mut Outer ob, i64 k)
struct KeepL(?&mut List r, i64 k)
struct KeepO(?&mut Outer r, i64 k)
i64 big(i64 v) {
    mut i64 s = v
    if s > 100 { s -= 3 } else { s += 1 }
    if s > 200 { s -= 5 } else { s += 2 }
    if s > 300 { s -= 7 } else { s += 3 }
    if s > 400 { s -= 9 } else { s += 4 }
    if s > 500 { s -= 11 } else { s += 5 }
    if s > 600 { s -= 13 } else { s += 6 }
    if s > 700 { s -= 15 } else { s += 7 }
    if s > 800 { s -= 17 } else { s += 8 }
    if s > 900 { s -= 19 } else { s += 9 }
    if s > 1000 { s -= 21 } else { s += 10 }
    s - v
}
Outer wrap(List l) { Outer(l, 5) }
Outer wrapbig(List l, i64 v) { Outer(l, big(v)) }
List idl(List l) { l }
u0 storel(&mut KeepL kp, List v) { if some(r) = kp.r { *r = v } }
u0 storeo(&mut KeepO kp, Outer v) { if some(r) = kp.r { *r = v } }
u0 storein(&mut KeepO kp, List v) { if some(r) = kp.r { r.inner = v } }'''

TYPES = {'List': [('head', None), ('tail', None), ('len', None)],
         'Outer': [('inner', 'List'), ('k', None)],
         'Deep': [('o', 'Outer'), ('side', 'List'), ('z', None)]}


def leaves(place, ty):
    out = []
    for name, sub in TYPES[ty]:
        q = field(place, name)
        out += leaves(q, sub) if sub else [q]
    return out


def struct_places(place, ty):
    """`place` and every struct place inside it, with their types."""
    out = [(place, ty)]
    for name, sub in TYPES[ty]:
        if sub:
            out += struct_places(field(place, name), sub)
    return out


def root(place):
    return (place[1:] if place[0] == '*' else place).split('.')[0]


def overlap(a, b):
    a, b = a.lstrip('*'), b.lstrip('*')
    return a == b or a.startswith(b + '.') or b.startswith(a + '.')


class _InlineParts:
    """One function of the `inline_parts` shape. With `boxed_holder`, a boxed holder `hb` is also moved out and
    refilled, and moves stay between whole variables (the perimeter of the object-invariant inference)."""

    def __init__(self, b, boxed_holder):
        self.b = b
        self.boxed_holder = boxed_holder
        self.roots = [('l0', 'List'), ('l1', 'List'), ('o0', 'Outer'), ('o1', 'Outer'), ('d0', 'Deep'),
                      ('*bl0', 'List'), ('*bo0', 'Outer'), ('*bd0', 'Deep'), ('*hv.ob', 'Outer')]
        if boxed_holder:
            self.roots.append(('*hb.ob', 'Outer'))
        if b.chance(0.5):
            self.roots.append(('d1', 'Deep'))
        self.is_root = {p for p, _ in self.roots}
        self.places = [sp for p, t in self.roots for sp in struct_places(p, t)]
        self.init = {leaf: True for p, t in self.roots for leaf in leaves(p, t)}
        self.gone = set()
        self.linked = {'kl': None, 'ko': None, 'loc': None, 'locw': None}
        self.ops = _ListOps(b, lambda: self.fulls('List'))

    def full(self, p, t):
        return root(p) not in self.gone and all(self.init[leaf] for leaf in leaves(p, t))

    def empty(self, p, t):
        return root(p) not in self.gone and not any(self.init[leaf] for leaf in leaves(p, t))

    def fulls(self, ty=None):
        return [p for p, t in self.places if (ty is None or t == ty) and self.full(p, t)]

    def set_init(self, p, t, value):
        for leaf in leaves(p, t):
            self.init[leaf] = value

    def make(self, ty):
        if ty == 'List':
            return 'List::empty()'
        if ty == 'Outer':
            return f'Outer(List::empty(), {self.b.randint(1, 9)})'
        return 'Deep(Outer(List::empty(), 1), List::empty(), 2)'

    def pinned(self, p):
        """Whether `p`'s storage (or its container) is linked: moving out of it fails a check legitimately."""
        return any(q is not None and root(q) == root(p) for k, q in self.linked.items() if k != 'locw')

    def source_ok(self, p):
        return not self.pinned(p) or self.b.chance(0.08)

    def sources(self, ty, avoid=None):
        return [p for p in self.fulls(ty) if self.source_ok(p) and (avoid is None or not overlap(p, avoid))
                and (not self.boxed_holder or p in self.is_root)]

    def declarations(self):
        out = []
        for p, t in self.roots:
            if p == '*hv.ob':
                out.append('mut hv := OHolder(new Outer(List::empty(), 1), 1)')
            elif p == '*hb.ob':
                out.append('mut hb := new OHolder(new Outer(List::empty(), 2), 2)')
            elif p[0] == '*':
                out.append(f'mut {p[1:]} := new {self.make(t)}')
            else:
                out.append(f'mut {p} := {self.make(t)}')
        out += ['kl := new KeepL(none, 0)', 'ko := new KeepO(none, 0)', 'mut ?&mut Node keep = none', 'mut i64 x = 0',
                'c := opaque(1)']
        for p, t in self.places:
            if t == 'List':
                out += [self.ops.push(p) for _ in range(self.b.randint(0, 2))]
        return out

    def neutral(self):
        b = self.b
        lists = self.fulls('List')
        if not lists:
            return ['nop(2)']
        kind = b.choice(['park', 'park', 'tailnone', 'pop', 'pop', 'keep', 'unkeep', 'read', 'push', 'settail',
                         'gettail', 'pophead', 'wl', 'wl', 'wo', 'wo', 'rl', 'ro', 'popl', 'popo', 'nop', 'big', 'wloc',
                         'wloc', 'rloc'])
        y, z = b.choice(lists), b.choice(lists)
        lines = self.ops.common(kind, y, z)
        if lines is not None:
            return lines
        src = self.ops.tail_source
        locw = self.linked['locw']
        return {
            'wl': lambda: [f'if some(r) = kl.r {{ r.tail = {src()} }}'],
            'wo': lambda: [f'if some(r) = ko.r {{ r.inner.tail = {src()} }}'],
            'rl': lambda: ['if some(r) = kl.r { if some(t) = r.tail { x += t.value } }'],
            'ro': lambda: ['if some(r) = ko.r { if some(t) = r.inner.tail { x += t.value } }'],
            'popl': lambda: ['if some(r) = kl.r { pophead(r) }'],
            'popo': lambda: ['if some(r) = ko.r { pophead(&mut r.inner) }'],
            'big': lambda: ['x += big(x)'],
            'wloc': lambda: [f'{locw}.tail = {src()}'] if locw else ['nop(1)'],
            'rloc': lambda: [f'if some(t) = {locw}.tail {{ x += t.value }}'] if locw else ['nop(1)'],
        }.get(kind, lambda: ['nop(1)'])()

    def move(self):
        b = self.b
        ty = b.choice(['List', 'List', 'Outer', 'Outer', 'Deep'])
        sources = self.sources(ty)
        if not sources:
            return []
        y = b.choice(sources)
        targets = [p for p, t in self.places if t == ty and not overlap(p, y)
                   and (not self.boxed_holder or (p in self.is_root and p[0] != '*'))]
        if not targets:
            return []
        d = b.choice(targets)
        self.set_init(y, ty, False)
        self.set_init(d, ty, True)
        return [f'{d} = {y}']

    def construct(self):
        b = self.b
        ty = b.choice(['List', 'Outer', 'Outer', 'Outer', 'Deep'])
        d = b.choice([p for p, t in self.places if t == ty
                      and (not self.boxed_holder or (p in self.is_root and p[0] != '*'))])
        inner = {'List': 'List', 'Outer': 'List', 'Deep': 'Outer'}[ty]
        sources = self.sources(inner, d)
        if ty == 'List':
            if sources and b.chance(0.5):
                y = b.choice(sources)
                self.set_init(y, 'List', False)
                e = f'idl({y})'
            else:
                e = 'List::empty()'
        elif sources and b.chance(0.8):
            y = b.choice(sources)
            self.set_init(y, inner, False)
            e = b.choice([f'Outer({y}, 7)', f'wrap({y})', f'wrapbig({y}, x)']) if ty == 'Outer' else \
                f'Deep({y}, List::empty(), 3)'
        else:
            e = self.make(ty)
        self.set_init(d, ty, True)
        return [f'{d} = {e}']

    def rebox(self):
        b = self.b
        boxes = [(p, t) for p, t in self.roots if p[0] == '*' and p != '*hb.ob'
                 and (self.full(p, t) or self.empty(p, t)) and self.source_ok(p)]
        if not boxes:
            return []
        box, ty = b.choice(boxes)
        sources = self.sources(ty, box)
        if sources and b.chance(0.8):
            e = b.choice(sources)
            self.set_init(e, ty, False)
        else:
            e = self.make(ty)
        self.set_init(box, ty, True)
        return [f'{box[1:]} = new {e}']

    def refill(self):
        """Refills one missing leaf, mostly together with the other missing fields of its list."""
        b = self.b
        missing = [leaf for leaf in self.init if not self.init[leaf] and root(leaf) not in self.gone]
        if not missing:
            return []
        leaf = b.choice(missing)
        name = leaf.split('.')[-1]
        self.init[leaf] = True
        out = [f'{leaf} = ' + {'head': 'none', 'tail': b.choice(['none', 'none', 'keep']), 'len': '0'}.get(name, '1')]
        if name in FIELDS and b.chance(0.8):
            base = leaf.rsplit('.', 1)[0]
            for other in FIELDS:
                if not self.init[f'{base}.{other}']:
                    self.init[f'{base}.{other}'] = True
                    out.append(f'{base}.{other} = ' + ('0' if other == 'len' else 'none'))
        return out

    def link(self, holder, ty):
        lists = self.fulls(ty)
        if not lists:
            return []
        y = self.b.choice(lists)
        self.linked[holder] = y
        return [f'{holder}.r = some(&mut {y})']

    def store(self, kind):
        """A whole store through the link of `kl` or `ko` (`storel`, `storein`, `storeo`)."""
        b = self.b
        target = self.linked['kl' if kind == 'storel' else 'ko']
        if not target:
            return []
        lists = self.sources('List', target)
        if kind == 'storeo':
            outers = self.sources('Outer', target)
            if outers and b.chance(0.5):
                y = b.choice(outers)
                self.set_init(y, 'Outer', False)
                return [f'storeo(&mut *ko, {y})']
            if lists:
                y = b.choice(lists)
                self.set_init(y, 'List', False)
                return ['storeo(&mut *ko, ' + b.choice([f'Outer({y}, 8)', f'wrap({y})']) + ')']
            return [f'storeo(&mut *ko, {self.make("Outer")})']
        call = 'storel(&mut *kl' if kind == 'storel' else 'storein(&mut *ko'
        if lists and b.chance(0.8):
            y = b.choice(lists)
            self.set_init(y, 'List', False)
            return [f'{call}, {y})']
        return [f'{call}, List::empty())']

    def holder_move(self):
        if 'hb' in self.gone or 'hv' in self.gone or not self.full('*hb.ob', 'Outer'):
            return []
        if not (self.full('*hv.ob', 'Outer') or self.empty('*hv.ob', 'Outer')):
            return []
        if self.pinned('*hb.ob') and self.b.chance(0.9):
            return []
        for a, c in zip(leaves('*hv.ob', 'Outer'), leaves('*hb.ob', 'Outer')):
            self.init[a] = self.init[c]
        self.gone.add('hb')
        return ['hv = *hb']

    def holder_refill(self):
        if 'hb' not in self.gone:
            return []
        sources = self.sources('Outer')
        if sources and self.b.chance(0.8):
            e = self.b.choice(sources)
            self.set_init(e, 'Outer', False)
        else:
            e = self.make('Outer')
        self.gone.discard('hb')
        self.set_init('*hb.ob', 'Outer', True)
        return [f'*hb = OHolder(new {e}, 3)']

    def branch(self):
        b = self.b
        out = [f'if c == {b.choice([0, 1, 1])} {{']
        for _ in range(b.randint(1, 3)):
            out += ['    ' + s for s in self.neutral()]
        if b.chance(0.4):
            out.append('} else {')
            for _ in range(b.randint(1, 2)):
                out += ['    ' + s for s in self.neutral()]
        return out + ['}']

    def mutate(self):
        b = self.b
        extra = ['hmove'] * 3 + ['hrefill'] * 3 if self.boxed_holder else \
            ['storel', 'storel', 'storeo', 'storeo', 'storein', 'storein', 'emptyl', 'emptyo']
        kind = b.choice(['move'] * 5 + ['cons'] * 4 + ['rebox'] * 2 + ['refill'] * 4
                        + ['linkl', 'linkl', 'linko', 'linko', 'unlinkl', 'unlinko', 'cond', 'cond'] + extra
                        + ['neutral'] * 10)
        if kind == 'unlinkl' or kind == 'unlinko':
            self.linked['kl' if kind == 'unlinkl' else 'ko'] = None
            return [f'{"kl" if kind == "unlinkl" else "ko"}.r = none']
        return {
            'move': self.move, 'cons': self.construct, 'rebox': self.rebox, 'refill': self.refill,
            'linkl': lambda: self.link('kl', 'List'), 'linko': lambda: self.link('ko', 'Outer'),
            'storel': lambda: self.store('storel'), 'storein': lambda: self.store('storein'),
            'storeo': lambda: self.store('storeo'),
            'emptyl': lambda: ['if some(r) = kl.r { *r = List::empty() }'],
            'emptyo': lambda: [f'if some(r) = ko.r {{ *r = {self.make("Outer")} }}'],
            'hmove': self.holder_move, 'hrefill': self.holder_refill, 'cond': self.branch,
        }.get(kind, self.neutral)()

    def local_link_block(self):
        """A block with a local link into a list (maybe an inline one) or an outer, a few mutations (which may
        overwrite its target), then a write or read through the link."""
        b = self.b
        ty = b.choice(['List', 'List', 'Outer'])
        targets = self.fulls(ty)
        if not targets:
            return []
        y = b.choice(targets)
        self.linked['loc'], self.linked['locw'] = y, 'rr' if ty == 'List' else 'rr.inner'
        out = [f'&mut {ty} rr = &mut {y}']
        for _ in range(b.randint(1, 4)):
            out += self.mutate()
        q = b.rng.random()
        if q < 0.6:
            out.append(f'{self.linked["locw"]}.tail = {self.ops.tail_source()}')
        elif q < 0.8:
            out.append(f'if some(t) = {self.linked["locw"]}.tail {{ x += t.value }}')
        elif self.boxed_holder:
            out.append(f'{self.linked["locw"]}.tail = none')
        else:
            out.append(f'*rr = {self.make(ty)}')
        for _ in range(b.randint(0, 2)):
            out += self.neutral()
        self.linked['loc'] = self.linked['locw'] = None
        return ['{'] + ['    ' + s for s in out] + ['}']

    def body(self):
        out = self.declarations()
        block_chance = 0.3 if self.boxed_holder else 0.22
        for _ in range(self.b.randint(5, 16)):
            if self.b.chance(block_chance) and not self.linked['loc']:
                out += self.local_link_block()
            else:
                out += self.mutate()
        out += ['if some(t) = keep { x += t.value }', 'keep = none',
                'if some(r) = kl.r { if some(t) = r.tail { x += t.value } }', 'kl.r = none',
                'if some(r) = ko.r { if some(t) = r.inner.tail { x += t.value } }', 'ko.r = none']
        return out + _check_lists(self.fulls('List'))


def inline_parts(b):
    b.item('List', LIST_ITEMS)
    b.item('Outer', OUTER)
    b.item('Inline', INLINE_ITEMS)
    name = b.fresh('ip')
    b.function(f'i64 {name}()', _InlineParts(b, boxed_holder=b.chance(0.5)).body() + ['x'])
    b.print_call(name)


# storage kinds of `linked_overwrite`: declaration, the place of the list, the container and its constructor
STORAGES = {
    'var': ('mut a := List::empty()', 'a', None, None),
    'box': ('mut ab := new List::empty()', '*ab', None, None),
    'varin': ('mut a := Outer(List::empty(), 1)', 'a.inner', 'a', 'Outer({}, 2)'),
    'boxin': ('mut ab := new Outer(List::empty(), 1)', 'ab.inner', '*ab', 'Outer({}, 2)'),
    'varown': ('mut a := Holder(new List::empty(), 1)', '*a.inner', 'a', 'Holder(new {}, 2)'),
    'boxown': ('mut ab := new Holder(new List::empty(), 1)', '*ab.inner', '*ab', 'Holder(new {}, 2)'),
}
OVERWRITES = ['direct', 'temp', 'replace', 'cdirect', 'ctemp', 'creplace', 'fields', 'outin']
LINKED_OVERWRITES = [c for c in itertools.product(STORAGES, ['local', 'heap', 'field_local', 'field_heap'],
                                                  ['old', 'new'], OVERWRITES, [0, 1, 2, 3])
                     if not (c[3].startswith('c') and STORAGES[c[0]][2] is None)]


def linked_overwrite(b):
    # only the items it needs: helpers that write the same types through links would hide holes from it
    b.item('List', LIST_ITEMS)
    b.item('Outer', OUTER)
    b.item('Holder', 'struct Holder(*mut List inner, i64 k)')
    b.item('Keep', 'struct Keep(?&mut List r, i64 k)')
    b.item('KeepT', 'struct KeepT(?&mut ?&mut Node r, i64 k)')
    storage, link, fresh_node, overwrite, call = b.choice(LINKED_OVERWRITES)
    decl, place, container, ctor = STORAGES[storage]
    out = [decl, f'{field(place, "push_back")}(1)', 'mut b := List::empty()', 'mut i64 x = 0']
    if link == 'heap':
        out.append('kp := new Keep(none, 0)')
    if link == 'field_heap':
        out.append('kt := new KeepT(none, 0)')
    if fresh_node == 'old':
        out += ['b.push_back(7)', '?&mut Node keep = b.tail', 'b.tail = none']
    else:
        out += ['node := new Node(7, none, none)', '?&mut Node keep = some(&mut *node)', 'b.head = some(node)',
                'b.len = 1']
    if call == 1:
        out.append('nop(1)')
    out.append({'local': f'&mut List r = &mut {place}', 'heap': f'kp.r = some(&mut {place})',
                'field_local': f'&mut ?&mut Node rt = &mut {field(place, "tail")}',
                'field_heap': f'kt.r = some(&mut {field(place, "tail")})'}[link])
    if call == 2:
        out.append('nop(2)')
    out += {'direct': [f'{place} = b'], 'temp': ['tmpv := b', f'{place} = tmpv'],
            'replace': [f'old := replace(&mut {place}, b)'],
            'cdirect': [f'{container} = ' + (ctor or '').format('b')],
            'ctemp': ['c := ' + (ctor or '').format('b'), f'{container} = c'],
            'creplace': ['c := ' + (ctor or '').format('b'), f'oldc := replace(&mut {container}, c)'],
            'fields': [f'gone := {place}', f'{field(place, "head")} = b.head', f'{field(place, "tail")} = none',
                       f'{field(place, "len")} = 1'],
            'outin': [f'gone := {place}', f'{place} = b']}[overwrite]
    if call == 3:
        out.append('nop(3)')
    out += {'local': ['r.tail = keep'], 'heap': ['if some(r) = kp.r { r.tail = keep }', 'kp.r = none'],
            'field_local': ['*rt = keep'], 'field_heap': ['if some(rt) = kt.r { *rt = keep }', 'kt.r = none']}[link]
    out += ['{', f'    ?*mut Node _h = {field(place, "head")}', f'    {field(place, "head")} = none', '}',
            f'if some(t) = {field(place, "tail")} {{ x = t.value }}', f'{field(place, "tail")} = none',
            f'{field(place, "len")} = 0', f'io::println(f"{{x}} {{{field(place, "backward")}()}}")']
    name = b.fresh('lo')
    b.function(f'@allow(unused_variable)\nu0 {name}()', out)
    b.main.append(f'{name}()')
