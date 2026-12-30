"""Raw pointers: shared links turned into write access behind the analyses' back, and the facts that must end.

  shared_to_write a value (local, field, element, `@tls` global) is tested or known, then written through a raw
                  pointer made of a shared link: `as #T as #mut T`, a pointer-to-pointer slot, `mem::copy` of pointer
                  bits, `&mut *q` of a `#T`, ptr -> `usize` -> ptr, an address kept in a `@tls` global, foreign code
                  that hands the pointer back writable (`ex_unconst`, `ex_endp*`, `memchr`, `strtol`), the bits of
                  the link read with `volatile::read` or `atomic::load`; in a callee or inline. Then the value is
                  used as an addend, divisor, index or precondition argument.
  length_word     the length word of a growable array overwritten through a pointer made of a shared link to it,
                  then the last element or a loop up to the old length.
  typed_views     a raw pointer of another type to a local (`&mut x as #mut u32 as #mut i32`): a value read
                  through it is tested, the local is written directly or by a callee given a link to it, then the
                  value read through the pointer is a precondition argument, an index or a divisor.
"""
from ..builder import unsafe_block

# foreign functions the routes may call, with their declarations (`exlib/hand_back.c` defines the `ex_` ones)
FOREIGN = [('ex_unconst', '#mut u8 ex_unconst(#u8 p)'),
           ('ex_endp(', 'i32 ex_endp(#u8 s, #mut #mut u8 end)'),
           ('ex_endp_int', 'i32 ex_endp_int(#u8 s, #mut usize out)'),
           ('ex_endp_addr', 'i32 ex_endp_addr(#u8 s, usize out)'),
           ('memchr', '#mut u8 memchr(#u8 s, i32 c, usize n)'),
           ('strtol', 'i64 strtol(#u8 s, #mut #mut u8 end, i32 base)')]


def write_route(b, ty, link, pointee, value):
    """Statements (inside `unsafe`) that write `value` to the first `ty` of the `pointee` that the shared link `link`
    points to."""
    raw = f'{link} as #{ty}' if pointee == ty else f'({link} as #{pointee} as #{ty})'
    routes = [
        f'q := {raw} as #mut {ty}\n*q = {value}',
        f'mut r := {raw}\nq := &mut r as #mut #{ty} as #mut #mut {ty}\nw := *q\n*w = {value}',
        f'q := {raw}\nm := &mut *q\n*m = {value}',
        f'src := {raw}\nmut dst := 0usize as #mut {ty}\n'
        f'mem::copy(&mut dst as #mut #mut {ty} as #mut u8, &src as ##{ty} as #u8, 8)\n*dst = {value}',
        f'a := ({raw}) as usize\n*(a as #mut {ty}) = {value}',
        f'KEEP = ({raw}) as usize\nw := KEEP as #mut {ty}\n*w = {value}',
        f'w := ex_unconst({raw} as #u8) as #mut {ty}\n*w = {value}',
        f'mut e := 0usize as #mut u8\ndiscard ex_endp({raw} as #u8, &mut e as #mut #mut u8)\n'
        f'*(e as #mut {ty}) = {value}',
        f'mut usize e = 0\ndiscard ex_endp_int({raw} as #u8, &mut e as #mut usize)\n*(e as #mut {ty}) = {value}',
        f'mut e := 0usize as #mut u8\nslot := &mut e as #mut #mut u8 as usize\n'
        f'discard ex_endp_addr({raw} as #u8, slot)\n*(e as #mut {ty}) = {value}',
        f'w := memchr({raw} as #u8, *({raw} as #u8) as i32, 1)\n*(w as #mut {ty}) = {value}',
        # the bits of the link itself, read through a pointer to the variable that holds it
        f'l := {link}\naddr := volatile::read(&l as #&{pointee} as #usize)\n*(addr as #mut {ty}) = {value}',
        f'l := {link}\naddr := atomic::load(&l as #&{pointee} as #usize, Ordering::SeqCst)\n'
        f'*(addr as #mut {ty}) = {value}',
    ]
    if ty == 'u8':
        routes.append(f'mut e := 0usize as #mut u8\ndiscard strtol({raw}, &mut e as #mut #mut u8, 10)\n*e = {value}')
    route = b.choice(routes)
    for marker, module in [('mem::copy', 'cix.mem'), ('volatile::', 'cix.volatile'), ('atomic::', 'cix.atomic'),
                           ('Ordering::', 'cix.atomic::{Ordering}')]:
        if marker in route:
            b.uses.add(module)
    if 'KEEP' in route:
        b.item('KEEP', '@tls mut usize KEEP = 0')
    for name, declaration in FOREIGN:
        if name in route:
            b.externs.add(declaration)
    return route


BAD_VALUES = {
    'over': {'u8': '250', 'u32': '4294967295', 'i32': '2147483647', 'usize': '18446744073709551615'},
    'div': {'u8': '0', 'u32': '0', 'i32': '0', 'usize': '0'},
    'index': {'u8': '200', 'u32': '100000', 'i32': '100000', 'usize': '100000'},
}
BAD_VALUES['pre'] = BAD_VALUES['index']


def shared_to_write(b):
    name, poke = b.fresh('sr'), b.fresh('poke')
    ty = b.choice(['u8', 'u8', 'u32', 'usize', 'i32'])
    target = b.choice(['local', 'local', 'field', 'elem', 'global'])
    use = b.choice(['over', 'div', 'index', 'pre'])
    value = BAD_VALUES[use][ty]
    start = '0' if use == 'over' or b.chance(0.3) else '1'
    if target == 'local':
        decl, place, src = f'x := {start}{ty}', 'x', '&x'
    elif target == 'field':
        b.item('C' + ty, f'struct C{ty}({ty} x, {ty} y)')
        decl, place, src = f'c := C{ty}({start}, 2)', 'c.x', b.choice(['&c.x', '&c'])
    elif target == 'elem':
        decl, place, src = f'a := [{start}{ty}, 2, 3]', 'a[0]', b.choice(['&a[0]', '&a'])
    else:
        g = b.fresh('X')
        b.item(g, f'@tls mut {ty} {g} = {start}')
        decl, place, src = None, g, f'&{g}'
    # given the whole (`&C` / `&[T; 3]`), the route writes its first field or element
    pointee = {'&c': 'C' + ty, '&a': f'[{ty}; 3]'}.get(src, ty)
    if b.chance(2 / 3):
        route = write_route(b, ty, 'p', pointee, value)
        b.function(f'u0 {poke}(&{pointee} p)', unsafe_block(route))
        act = [f'{poke}({src})']
    else:
        route = write_route(b, ty, src, pointee, value)
        act = unsafe_block(route)
    b.item('at' + ty, f'{ty} at{ty}([]{ty} v, usize i: i < v.len) {{ v[i] }}')
    guarded = ['    ' + s for s in act]
    lines = [decl] if decl else []
    if use == 'over':
        lines += act + [f'{place} + 10']
    elif use == 'div':
        lines += [f'if {place} != 0 {{', *guarded, f'    return 100 / {place}', '}', '7']
    else:
        result = f't[{place} as usize]' if use == 'index' else f'at{ty}(t[..], {place} as usize)'
        lines += [f't := [1{ty}, 2, 3, 4]', f'if ({place} as usize) < t.len {{', *guarded, f'    return {result}', '}',
                  '7']
    b.function(f'{ty} {name}()', lines)
    b.print_call(name)


def length_word(b):
    name, poke = b.fresh('lw'), b.fresh('poke')
    route = b.choice(['q := a as #[u32] as #mut u64\n*(q + 1) = 1',
                      'q := (a as #[u32] as #u8) as usize + 8\n*(q as #mut u64) = 1',
                      'mut r := a as #[u32] as #u64\nw := &mut r as #mut #u64 as #mut #mut u64\nx := *w\n*(x + 1) = 1'])
    b.function(f'u0 {poke}(&[u32] a)', unsafe_block(route))
    use = b.choice([['    return v[n - 1]'],
                    ['    mut s := 0u32', '    for i in 0..n { s += v[i] }', '    return s']])
    b.function(f'u32 {name}()', ['mut v := new [1u32, 2, 3]', 'for _ in 0..5 { v.push(7) }', 'n := v.len',
                                 b.choice(['if n > 0 {', 'if n > 2 {']), f'    {poke}(&v)', *use, '}', '0'])
    b.print_call(name)


def typed_views(b):
    b.item('day', 'u32 day(i32 d: d < 7) { d as u32 }')
    b.item('reset', 'u0 reset(&mut u32 a) { *a = 100 }')
    b.item('zero', 'u0 zero(&mut u32 a) { *a = 0 }')
    name, inner = b.fresh('tv'), b.fresh('tvg')
    test, use, bad = b.choice([('*rp < 7', 'day(*rp)', 100), ('*rp < 4', 'tbl[*rp as usize]', 100),
                               ('*rp != 0', '(100 / *rp) as u32', 0)])
    write = b.choice([f'{"zero" if bad == 0 else "reset"}(a)', f'*a = {bad}'])
    b.function(f'u32 {inner}(#mut i32 rp, &mut u32 a)', [
        'tbl := [1u32, 2, 3, 4]', *unsafe_block(f'if {test} {{\n    {write}\n    return {use}\n}}'), '9'])
    b.function(f'u32 {name}(u32 start)', ['mut x := start', 'rp := (&mut x as #mut u32) as #mut i32',
                                          f'{inner}(rp, &mut x)'])
    b.print_call(name, str(b.choice([1, 3, 5])))


SHAPES = {'shared_to_write': shared_to_write, 'length_word': length_word, 'typed_views': typed_views}
