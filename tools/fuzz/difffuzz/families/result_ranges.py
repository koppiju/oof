"""Result ranges: what is known about the result of a call (the range a function returns, `min`/`max`/`clamp`,
optional results with defaults) and the operations that rely on it.

  call_results   small functions of random integer types (loops, struct fields, early returns, optional results)
                 whose results are used as divisors, remainders, table indices and in additions that may overflow.
  known_results  `max`, `min`, `clamp` and `saturating_pow` (and user-defined look-alikes) on edge values of signed
                 and unsigned types, used as divisors, indices and subtrahends, maybe after a disturbance.
  poked_results  a function returns a local (or reads an element of a constant array) that a callee zeroed through a
                 raw pointer made of a shared link (the routes of the raw-pointer family); the result is the
                 argument of a precondition `d >= 1` or a divisor.
"""
from ..builder import int_lit, INT_RANGE, unsafe_block
from .raw_pointers import write_route

TYPES = ['u8', 'i8', 'u32', 'i32', 'i64', 'u64', 'usize', 'i16']


class _CallResults:
    def __init__(self, b):
        self.b = b
        self.functions = []   # (name, type, number of parameters, whether the result is optional)

    def const(self, ty):
        b = self.b
        pool = [0, 1, 2, 3, 5, 7, 10, 100, 127]
        if ty[0] == 'i':
            pool += [-1, -2, -5, -100, -127]
        if ty in ('u32', 'i32', 'i64', 'u64', 'usize'):
            pool += [255, 256, 65535, 1000000]
        if ty in ('i64', 'u64', 'usize'):
            pool.append(4294967296)
        c = b.choice(pool)
        return f'({c}{ty})' if c >= 0 else f'(0{ty} - {-c}{ty})'

    def expr(self, ty, names, depth):
        b = self.b
        q = b.rng.random()
        if depth > 3 or q < 0.25:
            return b.choice(names) if names and b.chance(0.6) else self.const(ty)
        if q < 0.45:
            op = b.choice(['+', '-', '/', '%', '+%', '-%', '*%', '&', '|', '^', '+%', '&', '%', '-%', '&'])
            return f'({self.expr(ty, names, depth + 1)} {op} {self.expr(ty, names, depth + 1)})'
        if q < 0.55:
            return f'{self.expr(ty, names, depth + 1)}.{b.choice(["min", "max"])}({self.expr(ty, names, depth + 1)})'
        if q < 0.62:
            return f'{self.expr(ty, names, depth + 1)}.clamp({self.const(ty)}, {self.const(ty)})'
        if q < 0.72:
            cmp = b.choice(['<', '<=', '==', '!=', '>'])
            return (f'(if {self.expr(ty, names, depth + 1)} {cmp} {self.expr(ty, names, depth + 1)} '
                    f'{{ {self.expr(ty, names, depth + 1)} }} else {{ {self.expr(ty, names, depth + 1)} }})')
        if q < 0.92 and self.functions:
            name, fty, count, optional = b.choice(self.functions)
            args = ', '.join(self.expr(fty, [], 3) if b.chance(0.5) else self.cast(fty, ty, names, depth + 1)
                             for _ in range(count))
            call = f'{name}({args})'
            if optional:
                call = f'({call} else {self.const(fty)})'
            return call if fty == ty else f'({call} as {ty})'
        return f'({self.expr(b.choice(TYPES), [], depth + 1)} as {ty})'

    def cast(self, to, ty, names, depth):
        e = self.expr(ty, names, depth)
        return e if to == ty else f'({e} as {to})'

    def function(self):
        b = self.b
        ty, count, optional = b.choice(TYPES), b.randint(0, 2), b.chance(0.2)
        params = [f'p{j}' for j in range(count)]
        name = b.fresh('f')
        signature = ', '.join(f'{ty} {p}' for p in params)
        kind = b.randint(0, 4)
        if optional:
            body = [f'if {self.expr(ty, params, 2)} > {self.const(ty)} {{ some({self.expr(ty, params, 1)}) }} '
                    f'else {{ none }}']
            b.function(f'?{ty} {name}({signature})', body)
        elif kind == 0:
            b.function(f'{ty} {name}({signature})', [
                f'mut r := {self.expr(ty, params, 1)}', 'mut j := 0u32',
                f'while j < {b.randint(1, 4)} {{\n    r = {self.expr(ty, params + ["r"], 2)}\n    j += 1\n}}', 'r'])
        elif kind == 1 and ty == 'i32':
            b.function(f'{ty} {name}({signature})', [
                f'mut s := RS({self.expr("i32", params, 2)}, {self.const("u8")})',
                f'if RG > 2 {{ s.f = {self.expr("i32", params, 2)} }}', 's.f'])
        elif kind == 2 and count > 0:
            b.function(f'{ty} {name}({signature})', [
                f'if p0 == {self.const(ty)} {{ return {self.expr(ty, params, 2)} }}', self.expr(ty, params, 1)])
        else:
            b.function(f'{ty} {name}({signature})', [self.expr(ty, params, 0)])
        self.functions.append((name, ty, count, optional))

    def uses(self):
        b = self.b
        lines = ['tbl := [1u32, 2, 3, 4, 5, 6, 7, 8]', 'mut acc := 0u64', 'mut k := 0u32', 'k += 0']
        for n in range(b.randint(4, 9)):
            name, ty, count, optional = b.choice(self.functions)
            args = ', '.join(b.choice([self.const(ty), f'(k as {ty})', self.const(ty)]) for _ in range(count))
            call = f'{name}({args})'
            if optional:
                call = f'({call} else {self.const(ty)})'
            x = f'x{n}'
            lines.append(f'{ty} {x} = {call}')
            lines.append(b.choice([
                f'acc = acc +% ((({self.const(ty)} / {x}) as i64) as u64)',
                f'acc = acc +% ((({self.const(ty)} % {x}) as i64) as u64)',
                f'acc = acc +% (tbl[{x} as usize] as u64)',
                f'acc = acc +% ((({x} + {self.const(ty)}) as i64) as u64)',
                f'acc = acc +% ((({x} * {self.const(ty)} - {self.const(ty)}) as i64) as u64)']))
            lines.append(f'io::println(f"{{acc}} {{{x}}}")')
            if b.chance(0.2):
                lines.append('RG = RG - 1')
        return lines + ['io::println(f"end {acc}")']


def call_results(b):
    b.item('RS', 'struct RS(i32 f, u8 g)')
    b.item('RG', '@tls mut i32 RG = 3')
    calls = _CallResults(b)
    for _ in range(b.randint(3, 6)):
        calls.function()
    name = b.fresh('cr')
    b.function(f'u0 {name}()', calls.uses())
    b.main.append(f'{name}()')


def _edge(b, ty):
    lo, hi = INT_RANGE[ty]
    return b.choice([lo, hi, 0, 1, 2, 3, 7, -1, hi - 1, lo + 1, 9, 10, 100, 255, 256, 65535, 65536])


def known_results(b):
    name = b.fresh('kr')
    ty = b.choice(['i64', 'i32', 'u64', 'u32', 'usize', 'i8', 'u8'])
    signed = ty.startswith('i')
    lookalike = b.chance(0.25)
    if lookalike:
        b.item('mymax' + ty, f'{ty} mymax{ty}({ty} x, {ty} y) {{ if x > y {{ x }} else {{ y + 1 }} }}')
    maker = b.choice([
        'a.max(b)', 'a.min(b)', 'b.max(1)', 'b.min(a)', 'b.clamp(1, 9)', 'a.clamp(b, b)', 'b.clamp(0, 5)',
        'b.saturating_pow(e)', 'a.max(b).min(c)', f'{int_lit(2, ty)}.saturating_pow(e)', 'c.max(b).max(1)',
        f'mymax{ty}(a, b)' if lookalike else 'b.max(a)', '(b.max(1) - 1)', 'b.max(0)'])
    uses = ['a / m', 'a % m', f'(xs[m as usize] as {ty})', 'c - m', 'm - a', 'a / (m - 1)', 'm + 1', 'm * 2',
            f'(xs[(m - 1) as usize] as {ty})', 'c / m.min(1)']
    body = [f'mut m := {maker}']
    if b.chance(0.3):
        body.append(b.choice(['mm := m - 1' if not signed else 'mm := 0 - m', 'b = 0', 'a = b']))
    if b.chance(0.3):
        body += [b.choice(['if m > 0 {', 'if m != 0 {', 'if m < 3 {', 'if b > 0 {']), f'    return {b.choice(uses)}',
                 '}', 'a']
    else:
        body.append(b.choice(uses))
    b.function(f'@allow(unused_variable)\n{ty} {name}(mut {ty} a, mut {ty} b, {ty} c, u32 e, []i64 xs)', body)
    for _ in range(b.randint(2, 5)):
        a, bb, c = (int_lit(_edge(b, ty), ty) for _ in range(3))
        e = b.choice([0, 1, 2, 3, 31, 63, 64, 100])
        b.main.append(f'io::println(f"{name} {{{name}({a}, {bb}, {c}, {e}, [1i64, 2, 3, 4, 5][..])}}")')


def poked_results(b):
    b.item('chk', 'u32 chk(u32 d: d >= 1) { 100 / d }')
    name, poke = b.fresh('pr'), b.fresh('poke')
    pointee = b.choice(['u32', '[u32; 3]'])
    route = write_route(b, 'u32', 'p', pointee, '0')
    b.function(f'u0 {poke}(&{pointee} p)', unsafe_block(route))
    use = b.choice(['chk({})', '100 / {}'])
    if pointee == 'u32':
        one = b.fresh('one')
        b.function(f'u32 {one}()', ['x := 1u32', f'{poke}(&x)', 'x'])
        b.function(f'u32 {name}()', [use.format(f'{one}()')])
    else:
        b.function(f'u32 {name}()', ['a := [1u32, 2, 3]', f'{poke}(&a)', use.format('a[0]')])
    b.print_call(name)


SHAPES = {'call_results': call_results, 'known_results': known_results, 'poked_results': poked_results}
