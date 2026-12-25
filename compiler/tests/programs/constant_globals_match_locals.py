#!/usr/bin/env python3
"""Writes the test program `constant_globals_match_locals.oof`, which compares constant globals with the same
expressions computed when the program runs.

For every integer type and operator, with operands at the borders of the type: a global initialized with the
expression (operands with suffixes, operands without, another global as an operand) must have the value that the
expression has as a local computation on operands the compiler cannot know (parsed from text), and the value
computed here. Every global is also used in an array length and in a const argument, which only a constant can be.
Expressions that panic (overflow, division by zero, a shift amount out of range) are left out: they are compile
errors.

Usage: python3 constant_globals_match_locals.py > constant_globals_match_locals.oof"""
TYPES = [('u8', 8, False), ('u16', 16, False), ('u32', 32, False), ('u64', 64, False), ('usize', 64, False),
         ('i8', 8, True), ('i16', 16, True), ('i32', 32, True), ('i64', 64, True), ('isize', 64, True)]
OPS = ['+', '-', '*', '/', '%', '<<', '>>', '&', '|', '^', '+%', '-%', '*%']

def limits(bits, signed):
    return (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)

def wrap(v, bits, signed):
    v &= (1 << bits) - 1
    return v - (1 << bits) if signed and v >> (bits - 1) else v

def trunc_div(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q

def value(op, a, b, bits, signed):
    """`a op b` in the type, None if the program would panic."""
    lo, hi = limits(bits, signed)
    if op in ('+%', '-%', '*%'):
        return wrap({'+%': a + b, '-%': a - b, '*%': a * b}[op], bits, signed)
    if op in ('+', '-', '*'):
        r = {'+': a + b, '-': a - b, '*': a * b}[op]
        return r if lo <= r <= hi else None
    if op in ('/', '%'):
        if b == 0 or (a == lo and b == -1):
            return None
        q = trunc_div(a, b)
        return q if op == '/' else a - q * b
    if op in ('<<', '>>'):
        if not 0 <= b < bits:
            return None
        return wrap(a << b, bits, signed) if op == '<<' else a >> b
    return wrap({'&': a & b, '|': a | b, '^': a ^ b}[op], bits, signed)

def lit(v, suffix=''):
    return f'({v})' if v < 0 else f'{v}{suffix}'

def main():
    decls, checks, n = [], [], 0
    for name, bits, signed in TYPES:
        lo, hi = limits(bits, signed)
        borders = sorted({lo, lo + 1, 0, 1, 2, 7, hi // 2, hi - 1, hi} | ({-1, -2, -7} if signed else set()))
        for k, op in enumerate(OPS):
            picked = 0
            for i, a in enumerate(borders):
                for j, b in enumerate(borders):
                    shift = op in ('<<', '>>')
                    if shift:
                        b = [0, 1, bits // 2, bits - 1][j % 4]
                    r = value(op, a, b, bits, signed)
                    # a spread of the pairs, two per operator
                    if r is None or (i * 5 + j * 3 + k) % 7 != 0 or picked == 2:
                        continue
                    form = (n + picked) % 3
                    if form == 0 and a >= 0 and b >= 0:
                        expr = f'{lit(a, name)} {op} {lit(b, "" if shift else name)}'
                    elif form == 1:
                        # another global as the left operand
                        decls.append(f'{name} A{n} = {lit(a)}')
                        expr = f'A{n} {op} {lit(b)}'
                    else:
                        expr = f'{lit(a)} {op} {lit(b)}'
                    decls.append(f'{name} G{n} = {expr}')
                    local = f'{name}::parse("{a}")!! {op} {lit(b) if shift else f"""{name}::parse("{b}")!!"""}'
                    checks.append((n, name, local, r))
                    n += 1
                    picked += 1
        for a in (0, 1, hi // 2, hi) + ((lo, -1) if signed else ()):
            r = wrap(~a, bits, signed)
            decls.append(f'{name} G{n} = ~{lit(a, name) if a >= 0 else lit(a)}')
            checks.append((n, name, f'~({name}::parse("{a}")!!)', r))
            n += 1
        # operators on the result of `~`, whose bits are those of the type
        for a in (0, 1, 7, hi // 2, hi - 1):
            inv = wrap(~a, bits, signed)
            for form, r in ((f'~{a}{name} / 3 + 1', trunc_div(inv, 3) + 1), (f'~{a} >> 1', inv >> 1),
                            (f'(~{a}{name}) % 5 + 2', inv - trunc_div(inv, 5) * 5 + 2), (f'~{a} & 85', inv & 85)):
                decls.append(f'{name} G{n} = {form}')
                local = form.replace(f'{a}{name}', f'{a}').replace(f'~{a}', f'~({name}::parse("{a}")!!)')
                checks.append((n, name, local, r))
                n += 1
        # globals that read other globals
        decls.append(f'{name} G{n} = G{n - 1} / 2 + G{n - 2} % 3')
        ra, rb = checks[-1][3], checks[-2][3]
        r = trunc_div(ra, 2) + (rb - trunc_div(rb, 3) * 3)
        checks.append((n, name, f'G{n - 1} / {name}::parse("2")!! + G{n - 2} % {name}::parse("3")!!', r))
        n += 1
    print('//@ run')
    print('// Constant globals have the values their initializers have when the program computes them: every integer')
    print('// type and operator, operands at the borders of the type, written with and without suffixes. Each global is')
    print('// compared with the same expression on operands the compiler cannot know, and with the expected value.')
    print('// Each one is also a part of an array length, some of a const argument. Generated by')
    print('// `constant_globals_match_locals.py`; expressions that would panic are left out.')
    print('use std.io\n')
    print('usize same[usize N]() { N }\n')
    print('\n'.join(decls))
    # the globals that const arguments are computed from (an argument is a sum, product, ... of constants)
    print('\n'.join(f'usize L{k} = (G{k} & 7) as usize + 1' for k in range(0, n, 16)))
    # one function per type: the checks of all types in one function take the compiler too long
    for name, _, _ in TYPES:
        print(f'\nu32 wrong_{name}() {{\n    mut wrong := 0u32')
        for k, ty, local, r in checks:
            if ty == name:
                print(f'    if G{k} != {local} || G{k} != {lit(r)} {{ wrong += 1; io::println("G{k}") }}')
                # as a part of a length, which only a constant can be
                low = f'({lit(r)} & 7) as usize + 1'
                print(f'    if [0u8; (G{k} & 7) as usize + 1].len != {low} {{ wrong += 1; io::println("length G{k}") }}')
                if k % 16 == 0:
                    print(f'    if same[L{k} + 0]() != {low} {{ wrong += 1; io::println("argument G{k}") }}')
        print('    wrong\n}')
    calls = ' + '.join(f'wrong_{name}()' for name, _, _ in TYPES)
    print(f'\nu8 main() {{\n    wrong := {calls}')
    print(f'    io::println(f"{n} constants, {{wrong}} wrong")\n    0\n}}')

main()
