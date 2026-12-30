"""Shifts and links: facts about a value (a test, a range, a length) that must end when the value changes through a
route the fact does not name.

  held_links       values reached through links whose target a callee hides (`ids(&b)`), held in structs, copied
                   and wrapped in optionals; tested, then shifted in place (`b -= 1`, `x = x + k`), overwritten or
                   resized through another route, then used as a divisor, an index or a subtrahend.
  condition_copies tests copied into `u1` variables, negated and combined, with disturbances of the tested values
                   (direct writes, writes through links, callees) before the guarded operation.
"""
import re

from ..builder import int_lit, INT_RANGE

ROOTS_U8 = ['b', 's.n', 'GB', 'arr[0]', 'arr[1]']
ROOTS_USIZE = ['i', 's.i', 'GI']

HELD_LINK_ITEMS = [
    ('ids', '&u8 ids(&u8 p) { p }'),
    ('idm', '&mut u8 idm(&mut u8 p) { p }'),
    ('idu', '&usize idu(&usize p) { p }'),
    ('idum', '&mut usize idum(&mut usize p) { p }'),
    ('idv', '&[u8] idv(&[u8] p) { p }'),
    ('idvm', '&mut [u8] idvm(&mut [u8] p) { p }'),
    ('idA', '&[u8; 2] idA(&[u8; 2] p) { p }'),
    ('S', 'struct S(u8 n, usize i, u8 m)'),
    ('H', 'struct H(&u8 l, &usize u)'),
    ('H2', 'struct H2(&u8 l)'),
    ('idS', '&S idS(&S p) { p }'),
    ('idSm', '&mut S idSm(&mut S p) { p }'),
]


class _HeldLinks:
    """One function of the `held_links` shape: links to its roots, then one to three test-disturb-use patterns."""

    def __init__(self, b):
        self.b = b
        self.readers = {r: [r] for r in ROOTS_U8 + ROOTS_USIZE}
        self.writers = {r: [r] for r in ROOTS_U8 + ROOTS_USIZE}
        self.lengths, self.sequences, self.resizers = ['v.len'], ['v'], ['v']
        self.tests = 0

    def links(self):
        b, rd, wr = self.b, self.readers, self.writers
        lines = []
        for k in range(1, b.randint(2, 5) + 1):
            n = f'l{k}'
            kind = b.choice(['s8', 's8', 'm8', 'su', 'su', 'mu', 'S', 'Sm', 'v', 'v', 'vm', 'd8', 'dm8', 'du', 'dmu',
                             'cp', 'H', 'A', 'opt'])
            if kind in ('s8', 'd8', 'm8', 'dm8', 'cp', 'opt'):
                t = b.choice(ROOTS_U8)
                if kind == 'cp':
                    lines += [f'{n} := ids(&{t})', f'{n}c := {n}']
                    rd[t].append(f'*{n}c')
                elif kind == 'opt':
                    lines += [f'{n}o := H2(ids(&{t}))', f'{n} := {n}o.l']
                    rd[t] += [f'*{n}', f'*{n}o.l']
                else:
                    lines.append(f'{n} := ' + {'s8': f'ids(&{t})', 'd8': f'&{t}', 'm8': f'idm(&mut {t})',
                                               'dm8': f'&mut {t}'}[kind])
                    rd[t].append(f'*{n}')
                    if kind in ('m8', 'dm8'):
                        wr[t].append(f'*{n}')
            elif kind in ('su', 'du', 'mu', 'dmu'):
                t = b.choice(ROOTS_USIZE)
                lines.append(f'{n} := ' + {'su': f'idu(&{t})', 'du': f'&{t}', 'mu': f'idum(&mut {t})',
                                           'dmu': f'&mut {t}'}[kind])
                rd[t].append(f'*{n}')
                if kind in ('mu', 'dmu'):
                    wr[t].append(f'*{n}')
            elif kind in ('S', 'Sm'):
                lines.append(f'{n} := idS(&s)' if kind == 'S' else f'{n} := idSm(&mut s)')
                rd['s.n'].append(f'{n}.n')
                rd['s.i'].append(f'{n}.i')
                if kind == 'Sm':
                    wr['s.n'].append(f'{n}.n')
                    wr['s.i'].append(f'{n}.i')
            elif kind in ('v', 'vm'):
                lines.append(f'{n} := idv(&v)' if kind == 'v' else f'{n} := idvm(&mut v)')
                self.lengths.append(f'{n}.len')
                self.sequences.append(f'(*{n})')
                if kind == 'vm':
                    self.resizers.append(n)
            elif kind == 'H':
                t, u = b.choice(['b', 's.n', 'GB']), b.choice(ROOTS_USIZE)
                lines.append(f'{n} := H(ids(&{t}), idu(&{u}))')
                rd[t].append(f'*{n}.l')
                rd[u].append(f'*{n}.u')
            else:
                lines.append(f'{n} := idA(&arr)')
                rd['arr[0]'].append(f'(*{n})[0]')
                rd['arr[1]'].append(f'(*{n})[1]')
        return lines

    def disturb(self, root):
        """Statements that change `root` (or resize `v`), maybe through a link, maybe in a loop or a branch."""
        b = self.b
        if root == 'v':
            t = b.choice(self.resizers)
            return [b.choice([f'discard {t}.pop()', f'discard {t}.pop()', f'{t}.push(9)',
                              f'while some(x) = {t}.pop() {{ discard x }}'])]
        x, k, reader = b.choice(self.writers[root]), b.randint(1, 2), self.readers[root]
        options = [f'{x} -= {k}', f'{x} = {x} - {k}', f'{x} += {k}', f'{x} = {x} + {k}', f'{x} = {k} + {x}', f'{x} = 0',
                   f'{x} = {b.choice(reader)} + 1', f'{x} = {b.choice(reader)} - 1', f'{x} *= 0',
                   f'{x} = {b.choice(reader)}']
        if root.startswith('s.'):
            options.append('s = S(0, 0, 0)')
        if root.startswith('arr'):
            options += ['arr = [0, 0]', 'arr[z] -= 1', 'arr[z] = 0', 'arr[z] += 5']
        lines = [b.choice(options)]
        if b.chance(0.25):
            lines += self.disturb(root)
        if b.chance(0.15):
            lines = ['for _ in 0..1 {'] + lines + ['}']
        elif b.chance(0.1):
            lines = ['if a > 0 {'] + lines + ['}']
        return lines

    def pick_u8(self):
        root = self.b.choice(ROOTS_U8)
        return root, self.b.choice(self.readers[root])

    def pick_usize(self):
        root = self.b.choice(ROOTS_USIZE)
        return root, self.b.choice(self.readers[root])

    def pattern(self):
        b, rd = self.b, self.readers
        q = b.rng.random()
        if q < 0.3:
            root, e = self.pick_u8()
            e2, k = b.choice(rd[root]), b.randint(0, 1)
            use = f'acc = a / ({e2} - {k})' if k else f'acc = a / {e2}'
            style = b.rng.random()
            if style < 0.6:
                return [f'if {e} > {k} {{'] + self.disturb(root) + [use, '}']
            if style < 0.8:
                self.tests += 1
                t = f't{self.tests}'
                return [f'{t} := {e} > {k}'] + self.disturb(root) + [f'if {t} {{ {use} }}']
            return [f'while fuel > 0 && {e} > {k} {{', 'fuel -= 1'] + self.disturb(root) + [use, '}']
        if q < 0.5:
            root, e = self.pick_usize()
            e2, seq, n = b.choice(rd[root]), b.choice(self.sequences), b.choice(self.lengths)
            return [f'if {e} < {n} {{'] + self.disturb(b.choice([root, root, 'v'])) + [f'acc = {seq}[{e2}]', '}']
        if q < 0.6:
            n, n2, seq = b.choice(self.lengths), b.choice(self.lengths), b.choice(self.sequences)
            return [f'if {n} > 0 {{'] + self.disturb('v') + [f'acc = {seq}[{n2} - 1]', '}']
        if q < 0.85:
            if q < 0.7:
                e, e2, root = b.choice(self.lengths), b.choice(self.lengths), 'v'
            else:
                root, e = b.choice([self.pick_u8, self.pick_usize])()
                e2 = b.choice(rd[root])
            return [f'if {e} == {e2} {{'] + self.disturb(root) + [
                f'if {e} < {e2} {{ acc = 1 }} else {{ if {e2} < {e} {{ acc = 2 }} '
                f'else {{ acc = a / (({e} - {e2}) as u8) }} }}',
                '}']
        root, e = self.pick_usize()
        e2, k = b.choice(rd[root]), b.randint(1, 2)
        return [f'if {e} >= {k} {{'] + self.disturb(root) + [f'i = {e2} - {k}', '}']


def held_links(b):
    for key, text in HELD_LINK_ITEMS:
        b.item(key, text)
    b.item('GB', f'@tls mut u8 GB = {b.randint(1, 3)}')
    b.item('GI', f'@tls mut usize GI = {b.randint(0, 1)}')
    shape = _HeldLinks(b)
    body = ['mut u8 acc = 0', 'mut u8 fuel = 3', 'mut [u8; 2] arr = [x0, x1]', 'mut [u8] v := [1u8, 2]']
    body += shape.links()
    for _ in range(b.randint(1, 3)):
        body += shape.pattern()
    name = b.fresh('held')
    b.function(f'@allow(unused_variable)\nu8 {name}(u8 a, mut u8 b, mut usize i, mut S s, usize z, u8 x0, u8 x1)',
               body + ['acc'])
    args = [b.randint(1, 3), b.randint(0, 1), f'S({b.randint(1, 3)}, {b.randint(0, 1)}, 1)', b.randint(0, 1),
            b.randint(1, 3), b.randint(1, 3)]
    b.print_call(name, '7, ' + ', '.join(map(str, args)))


def _edge(b, ty):
    lo, hi = INT_RANGE[ty]
    return b.choice([lo, hi, 0, 1, 2, 3, 7, -1, hi - 1, lo + 1, 9, 10, 100, 255, 256, 65535, 65536])


def condition_copies(b):
    name = b.fresh('cf')
    ty = b.choice(['i64', 'u64', 'usize', 'i32', 'u8'])
    signed = ty.startswith('i')
    kind = b.choice(['div', 'rem', 'index', 'sub', 'div', 'index'])
    if kind in ('div', 'rem'):
        test = b.choice(['b != 0', 'b > 0', '0 != b', 'b >= 1', 'b < 0' if signed else 'b > 2', 'b == 0', 'b != 1'])
    elif kind == 'index':
        test = b.choice(['i < xs.len', 'i + 1 <= xs.len', 'xs.len > i', 'i <= xs.len', 'i < 3', 'xs.len != 0'])
    else:
        test = b.choice(['b <= a', 'a >= b', 'b < a', 'a > b', 'b != a', 'b <= 3'])
    body = []
    # read the tested values through links whose target a callee hides, then write them directly
    via_links = b.chance(0.35)
    if via_links:
        b.item('ids' + ty, f'&{ty} ids{ty}(&{ty} p) {{ p }}')
        b.item('idxs', '&[]i64 idxs(&[]i64 p) { p }')
        b.item('idu', '&usize idu(&usize p) { p }')
        body += [b.choice([f'lb := ids{ty}(&b)', 'lb := &b']), b.choice(['lv := idxs(&xs)', 'lv := &xs']),
                 b.choice(['li := idu(&i)', 'li := &i'])]
        test = re.sub(r'\bxs\.len\b', '(*lv).len', test)
        test = re.sub(r'\bb\b', '*lb', test)
        test = re.sub(r'\bi\b', '*li', test)
    body.append(f'mut u1 t = {test}')
    names = ['t']
    for _ in range(b.randint(0, 3)):
        n, src = b.fresh('c'), b.choice(names)
        body.append(b.choice([f'mut {n} := {src}', f'mut {n} := !{src}', f'mut {n} := {src} && a != 5',
                              f'mut {n} := {src} || a == 4', f'mut u1 {n} = {src}']))
        names.append(n)
    for _ in range(b.randint(0, 2)):
        body.append(b.choice(['b = b - 1', 'b = 0', 'i = i + 1', 'rb := &mut b\n*rb = 0', 'ri := &mut i\n*ri = *ri + 5',
                              f'zero{ty}(&mut b)', 'bumpi(&mut i)', f'{b.choice(names)} = true',
                              f'{b.choice(names)} = a > 2', 'xs = xs[..xs.len / 2]', 'b = a']))
    cond = b.choice(names)
    cond = b.choice([cond, f'!{cond}', f'!!{cond}', f'{cond} && a > 0', f'a > 0 && {cond}', f'{cond} || a == 9'])
    if via_links:
        use = {'div': 'a / *lb', 'rem': 'a % *lb', 'index': f'((*lv)[*li] as {ty})', 'sub': 'a - *lb'}[kind]
        # a direct write the links do not name
        pos = b.randint(len(body) - b.randint(0, 2), len(body))
        body.insert(max(pos, 4), b.choice(['b = 0', 'b = b - 1', 'xs = xs[..0]', 'i = i + 9', 'xs = xs[1..]',
                                           'b = 0\ni = 100']))
    else:
        use = {'div': 'a / b', 'rem': 'a % b', 'index': f'(xs[i] as {ty})', 'sub': 'a - b'}[kind]
    if b.chance(0.5):
        body += [f'if {cond} {{ return {use} }}', 'a']
    else:
        body += [f'if !({cond}) {{ return a }}', use]
    text = '\n'.join(body)
    if f'zero{ty}(' in text:
        b.item('zero' + ty, f'u0 zero{ty}(&mut {ty} x) {{ *x = 0 }}')
    if 'bumpi(' in text:
        b.item('bumpi', 'u0 bumpi(&mut usize x) { *x = *x + 7 }')
    b.function(f'{ty} {name}(mut {ty} a, mut {ty} b, mut []i64 xs, mut usize i)', body)
    for _ in range(b.randint(2, 5)):
        a, bb = int_lit(_edge(b, ty), ty), int_lit(_edge(b, ty), ty)
        i, n = b.choice([0, 1, 2, 3, 4, 5, 100]), b.choice([0, 1, 3, 5])
        array = '[' + ', '.join(f'{k * 3 + 1}i64' for k in range(n)) + ']' if n else 'new [i64]'
        v = b.fresh('v')
        b.main += [f'{v} := {array}', f'io::println(f"{name} {{{name}({a}, {bb}, {v}[..], {i})}}")']


SHAPES = {'held_links': held_links, 'condition_copies': condition_copies}
