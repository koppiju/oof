#!/usr/bin/env python3
"""Compares every floating point operation with constant arguments against the same operation at run time.

    floats.py --oofc compiler/target/release/oofc
    floats.py --oofc PATH --values 2000 --seed 7 --cflags "-O3 -march=native"

The optimizer computes operations with constant arguments, the processor and the C library the others. The compiler
relies on both giving the same result (see `compiler/src/passes/09_c_parts/user_flags.rs`). The generated programs call
each operation with random arguments in both ways and print the bits of the result at run time, which the interpreter must
print as well. They also apply the operations to arrays in loops, where the optimizer uses vector instructions (with
`--cflags=-O2` or higher), and compare each element with the operation on its own. Exits with 1 if there is a
difference. `--run-with wine` runs the programs of another system
(`--cflags=--target=x86_64-w64-mingw32`).
"""
import argparse
import os
import random
import struct
import subprocess
import sys
import tempfile

UNARY = ('sin cos tan exp exp2 ln log2 log10 sqrt floor ceil trunc round round_even abs signum to_degrees '
         'to_radians').split()
BINARY = 'min max minimum maximum pow copy_sign hypot'.split()
OPERATORS = '+ - * / %'.split()
COMPARISONS = '< <= > >= == !='.split()
INTEGERS = {f'{sign}{bits}': (bits, sign == 'i') for sign in 'iu' for bits in (8, 16, 32, 64)}

SPECIAL = [0.0, -0.0, 1.0, -1.0, 2.0, 0.5, -0.5, 1.5, 2.5, -2.5, 10.0, 0.1, 3.0, 1e15, 4503599627370497.5, 0.49999999999999994,
           float('inf'), float('-inf'), float('nan')]
LIMITS = {'f64': [5e-324, -5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, 2.0 ** 63, 2.0 ** 64],
          'f32': [2.0 ** -149, -2.0 ** -149, 2.0 ** -126, struct.unpack('f', b'\xff\xff\x7f\x7f')[0], 2.0 ** 63, 2.0 ** 64]}

HEADER = '''use std.io::{ println }
use cix.hint::{ black_box }

u64 bits_f64(f64 x) { if x.is_nan() { 1 } else { unsafe *(&x as #f64 as #u64) } }
u64 bits_f32(f32 x) { if x.is_nan() { 1 } else { unsafe *(&x as #f32 as #u32) as u64 } }
u0 same([]char what, u64 fixed, u64 computed) {
    if fixed != computed { println(f"DIFFERS {what}: {fixed}, but {computed} on its own at run time") }
    println(f"{what} {computed}")
}
'''

# The operations on the elements `{x}`, `{y}` and `{z}` of arrays, each with the type of its result (`T` for that of the
# elements, `F` for the other floating point type).
MAPS = [(f'{{x}}.{f}()', 'T') for f in UNARY] + [(f'{{x}}.{f}({{y}})', 'T') for f in BINARY] + [
    *((f'{{x}} {op} {{y}}', 'T') for op in OPERATORS), *((f'{{x}} {op} {{y}}', 'u1') for op in COMPARISONS),
    *((f'{{x}} as {name}', name) for name in INTEGERS), *((f'({{x}} as {name}) as T', 'T') for name in INTEGERS),
    ('{x} as F', 'F'), ('({x} as F) as T', 'T'), ('-{x}', 'T'), ('{x}.is_nan()', 'u1'), ('{x}.powi(3)', 'T'),
    ('{x}.fma({y}, {z})', 'T'), ('{x}.lerp({y}, {z})', 'T'), ('{x} * {y} + {z}', 'T'), ('{x}.min({y}).max({z})', 'T'),
    ('{x}.clamp(-1.0, 1.0)', 'T'), ('if {x} < {y} { {x} } else { {y} }', 'T'), ('if {x} >= {y} { {y} } else { {z} }', 'T'),
    ('if {x} == {y} { {x} } else { {z} }', 'T'),
    ('if {x} < 0.0 { -{x} } else { {x} }', 'T'), ('(1.0T).copy_sign({x}) < 0.0', 'u1'),
]
# The operations that combine all elements `{x}` of an array with a value `{m}`, each with its first value and type.
EXTREMES = ('min', 'max', 'minimum', 'maximum')
FOLDS = [
    *((f'{{m}}.{f}({{x}})', first, 'T') for f in EXTREMES for first in ('{x}', '0.0T', '(-0.0T)')),
    *((f'{{x}}.{f}({{m}})', '{x}', 'T') for f in EXTREMES),
    ('{m} + {x}', '(-0.0T)', 'T'), ('{m} - {x}', '0.0T', 'T'), ('{m} * {x}', '1.0T', 'T'), ('{m} + {x} * {x}', '0.0T', 'T'),
    ('{m} + {x}.abs()', '0.0T', 'T'),
    ('if {x} < {m} { {x} } else { {m} }', '{x}', 'T'),
    ('if {x} > {m} { {x} } else { {m} }', '{x}', 'T'),
    ('{m} +% ({x} < 1.0) as u32', '0u32', 'u32'), ('{m} | ({x}.is_nan() as u8)', '0u8', 'u8'),
]


def narrow(x, ty):
    """`x` rounded to the type `ty`."""
    if ty == 'f64':
        return x
    try:
        return struct.unpack('f', struct.pack('f', x))[0]
    except OverflowError:
        return float('inf') if x > 0 else float('-inf')


def random_value(rng, ty):
    kind = rng.randrange(10)
    if kind <= 1:
        return narrow(rng.choice(SPECIAL + LIMITS[ty]), ty)
    if kind == 4:
        return struct.unpack('d', rng.randbytes(8))[0] if ty == 'f64' else struct.unpack('f', rng.randbytes(4))[0]
    if kind == 2:
        return float(rng.randint(-20, 20))
    if kind == 3:
        return narrow(rng.randint(-40, 40) / 2 + rng.choice([0.0, 1e-9, -1e-9]), ty)
    return narrow(rng.uniform(-1, 1) * 10 ** rng.randint(-3, 3), ty)


def literal(x, ty):
    if x != x:
        return f'(0.0{ty} / 0.0)'
    if x in (float('inf'), float('-inf')):
        return f'({"-" if x < 0 else ""}1.0{ty} / 0.0)'
    text = repr(x).replace('e+', 'e')
    return f'({text}{ty})'


class Program:
    """A program whose functions `partN` compare calls with constant and with run-time arguments."""

    def __init__(self):
        self.lines = []
        self.loops = []

    def compare(self, what, result, call, arguments):
        """`call` formats the operation from its arguments, written in oof; `result` is the type of its value."""
        fixed = call(*arguments)
        computed = call(*(f'black_box({a})' for a in arguments))
        bits = {'f64': 'bits_f64({})', 'f32': 'bits_f32({})', 'u1': '({}) as u64'}.get(result, '({}) as u64')
        self.lines.append(f'    same("{what} {len(self.lines)}", {bits.format(fixed)}, {bits.format(computed)})')

    def compare_loop(self, ty, operation, result, first, arrays):
        """Applies `operation` in a loop, to every element (`first` is None) or to combine all, starting with `first`."""
        k, n = len(self.loops), len(arrays[0])
        bits = {'f64': 'bits_f64({})', 'f32': 'bits_f32({})'}.get(result, '({}) as u64')

        def apply(value, m='m'):
            """The operation on the elements at `i`, each formatted by `value`."""
            names = {name: value.format(f'{array}[i]') for name, array in (('{x}', 'a'), ('{y}', 'b'), ('{z}', 'c'))}
            text = operation
            for name, element in {**names, '{m}': m}.items():
                text = text.replace(name, element)
            return text

        slices = f'[]{ty} a, []{ty} b, []{ty} c'
        literals = ''.join(f'    [{ty}; {n}] {name} = [{", ".join(xs)}]\n' for name, xs in zip('abc', arrays))
        hidden = ''.join(f'    h{name} := for i in 0..{n} {{ black_box({name}[i]) }}\n' for name in 'abc')
        what = operation.replace('"', '').replace('{', '').replace('}', '')
        if first is None:
            zero = {'f64': '0.0f64', 'f32': '0.0f32', 'u1': 'false'}.get(result, f'0{result}')
            self.loops.append(
                f'u0 map{k}([]mut {result} out, {slices}) {{\n'
                f'    for i in 0..out.len.min(a.len).min(b.len).min(c.len) {{ out[i] = {apply("{}")} }}\n}}\n'
                f'u0 loop{k}() {{\n{literals}{hidden}'
                f'    mut fixed := [{zero}; {n}]\n    mut looped := [{zero}; {n}]\n'
                f'    map{k}(&mut fixed, a, b, c)\n    map{k}(&mut looped, ha, hb, hc)\n'
                f'    for i in 0..{n} {{\n        {result} single = {apply("black_box({})")}\n'
                f'        same("{ty} constant loop {what}", {bits.format("fixed[i]")}, {bits.format("single")})\n'
                f'        same("{ty} loop {what}", {bits.format("looped[i]")}, {bits.format("single")})\n    }}\n}}\n')
            return
        first = first.replace('{x}', 'a[0]')
        self.loops.append(
            f'{result} fold{k}({slices}) {{\n    mut {result} m = {first}\n'
            f'    for i in 0..a.len {{ m = {apply("{}")} }}\n    m\n}}\n'
            f'u0 loop{k}() {{\n{literals}{hidden}    mut {result} m = {first}\n'
            f'    for i in 0..{n} {{ m = {apply("black_box({})", "black_box(m)")} }}\n'
            f'    same("{ty} constant loop {what}", {bits.format(f"fold{k}(a, b, c)")}, {bits.format("m")})\n'
            f'    same("{ty} loop {what}", {bits.format(f"fold{k}(ha, hb, hc)")}, {bits.format("m")})\n}}\n')

    def text(self):
        parts = [self.lines[i:i + 100] for i in range(0, len(self.lines), 100)]
        functions = [f'u0 part{i}() {{\n' + '\n'.join(lines) + '\n}\n' for i, lines in enumerate(parts)]
        calls = ''.join(f'    part{i}()\n' for i in range(len(parts)))
        calls += ''.join(f'    loop{i}()\n' for i in range(len(self.loops)))
        return HEADER + '\n' + '\n'.join(functions + self.loops) + f'\nu8 main() {{\n{calls}    0\n}}\n'


def program(rng, ty, values):
    p = Program()

    def draw(n):
        if n > 1 and rng.randrange(5) == 0:
            return [literal(rng.choice([0.0, -0.0, float('nan')]), ty) for _ in range(n)]
        return [literal(random_value(rng, ty), ty) for _ in range(n)]

    for _ in range(values):
        for f in UNARY:
            p.compare(f'{ty}.{f}', ty, lambda a, f=f: f'{a}.{f}()', draw(1))
        for f in BINARY:
            p.compare(f'{ty}.{f}', ty, lambda a, b, f=f: f'{a}.{f}({b})', draw(2))
        for op in OPERATORS:
            p.compare(f'{ty} {op}', ty, lambda a, b, op=op: f'({a} {op} {b})', draw(2))
        for op in COMPARISONS:
            p.compare(f'{ty} {op}', 'u1', lambda a, b, op=op: f'({a} {op} {b})', draw(2))
        p.compare(f'{ty}.fma', ty, lambda a, b, c: f'{a}.fma({b}, {c})', draw(3))
        p.compare(f'{ty}.lerp', ty, lambda a, b, c: f'{a}.lerp({b}, {c})', draw(3))
        p.compare(f'{ty} * +', ty, lambda a, b, c: f'({a} * {b} + {c})', draw(3))
        n = rng.choice([rng.randint(-12, 12), rng.randint(-2 ** 31 + 1, 2 ** 31 - 1)])
        p.compare(f'{ty}.powi', ty, lambda a, n: f'{a}.powi({n})', draw(1) + [f'({n}i32)'])
        other = 'f32' if ty == 'f64' else 'f64'
        p.compare(f'{ty} as {other}', other, lambda a: f'({a} as {other})', draw(1))
        for name, (bits, signed) in INTEGERS.items():
            p.compare(f'{ty} as {name}', name, lambda a, name=name: f'({a} as {name})', draw(1))
            low, high = (-2 ** (bits - 1) + 1, 2 ** (bits - 1) - 1) if signed else (0, 2 ** bits - 1)
            k = rng.choice([rng.randint(low, high), high, high - rng.randrange(100)])
            p.compare(f'{name} as {ty}', ty, lambda a: f'({a} as {ty})', [f'({k}{name})'])
    return p.text()


def loops(rng, ty, rounds):
    """The program that applies every operation of `MAPS` and `FOLDS` to arrays, `rounds` times (those of `FOLDS`,
    which have one result for a whole array, more often)."""
    p = Program()
    other = 'f32' if ty == 'f64' else 'f64'
    nan, inf = float('nan'), float('inf')

    def array(n):
        """Mostly zeros of both signs, NaN and infinities, which operations on whole vectors could confuse."""
        values = rng.choice([[0.0, -0.0], [0.0, 0.0, 0.0, 0.0, -0.0], [0.0, -0.0, nan], [nan, nan, nan, 1.0],
                             [0.0, -0.0, 1.0, -1.0, nan, inf, -inf], None])
        return [literal(rng.choice(values) if values else random_value(rng, ty), ty) for _ in range(n)]

    def typed(text):
        return text.replace('T', ty).replace('F', other)

    for _ in range(rounds):
        for operation, first, result in [(o, None, r) for o, r in MAPS] + 6 * FOLDS:
            n = rng.choice([2, 4, 7, 8, 16, 19, 33, 40])
            p.compare_loop(ty, typed(operation), typed(result), first and typed(first), [array(n) for _ in 'abc'])
    return p.text()


def run(command, env, timeout):
    done = subprocess.run(command, capture_output=True, env=env, timeout=timeout)
    return done.returncode, done.stdout.decode(errors='replace').replace('\r\n', '\n'), done.stderr.decode(errors='replace')


def judge(args, env, source, work):
    """The differences found by the program `source`, as lines."""
    path, exe = os.path.join(work, 'floats.oof'), os.path.join(work, 'floats.exe')
    with open(path, 'w') as f:
        f.write(source)
    code, _, errors = run([args.oofc, 'build', path, '-o', exe], env, 1800)
    if code != 0:
        sys.exit(f'the program does not compile:\n{errors[:4000]}')
    code, native, errors = run([*args.run_with.split(), exe], env, 600)
    if code != 0:
        sys.exit(f'the program failed with {code}:\n{errors[:4000]}')
    differences = [line for line in native.splitlines() if line.startswith('DIFFERS')]
    results = [line for line in native.splitlines() if not line.startswith('DIFFERS')]
    if not args.no_interpreter:
        _, interpreted, errors = run([args.oofc, 'run', path, '--interpret'], env, 1800)
        others = [line for line in interpreted.splitlines() if not line.startswith('DIFFERS')]
        if len(others) != len(results):
            sys.exit(f'the interpreter printed {len(others)} results instead of {len(results)}:\n{errors[:4000]}')
        differences += [f'DIFFERS natively {a}, interpreted {b}' for a, b in zip(results, others) if a != b]
    print(f'{len(results)} operations, {len(differences)} differences')
    return differences


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--oofc', required=True, help='the compiler under test')
    p.add_argument('--values', type=int, default=60, help='random arguments per operation and type (default 60)')
    p.add_argument('--loops', type=int, default=3, help='arrays per operation and type (default 3)')
    p.add_argument('--seed', type=int, default=1, help='the seed of the arguments (default 1)')
    p.add_argument('--cflags', default='', help='added to OOFC_CFLAGS')
    p.add_argument('--run-with', default='', help='a command that runs the programs, e.g. wine')
    p.add_argument('--no-interpreter', action='store_true', help='only compare constants with run time')
    args = p.parse_args()
    args.oofc = os.path.abspath(args.oofc)
    env = dict(os.environ, OOFC_CFLAGS=f'{os.environ.get("OOFC_CFLAGS", "")} {args.cflags}'.strip())
    rng = random.Random(args.seed)
    differences = []
    with tempfile.TemporaryDirectory() as work:
        for ty in ('f64', 'f32'):
            if args.values:
                differences += judge(args, env, program(rng, ty, args.values), work)
            if args.loops:
                differences += judge(args, env, loops(rng, ty, args.loops), work)
    for line in differences[:200]:
        print(line)
    return 1 if differences else 0


if __name__ == '__main__':
    sys.exit(main())
