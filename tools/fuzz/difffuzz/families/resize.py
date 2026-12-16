"""Resizes: arrays that grow, shrink or are replaced while a link into them, or a fact about their length, is held.

  reborrowed_holders a held `&mut` to a tree of nodes (a local or a `@tls` array) reborrowed (`&mut *h`, method
                     receivers) and given to calls whose other arguments redirect the holder (`*pp = ...`) or grow
                     the arrays it reaches; `get_mut` element links and element links held across grow, clear, pop.
  kept_links         one-call links that the callee keeps: as a raw address in a `@tls` global, in a holder behind
                     another parameter, returned, as a `@tls` optional pointer, or through a function pointer; a
                     later call without the link clears, shrinks, zeroes or replaces the array; then a loop up to the
                     old length, a division after a test, or the last element.
  hidden_lengths     a link whose target a callee hides (`idv(&v)`) reads the length of a growable array; the
                     length is tested through one name, the array is shrunk or replaced through the other, and the
                     length is used through the first as a divisor or an index bound.
"""

NODE_ITEMS = [
    ('Node', 'struct Node(u32 v, [Node] kids)'),
    ('NodeImpl', 'impl Node {\n'
                 '    u0 mut.grow(u32 d) { for _ in 0..64 { this.kids.push(Node(d, new [Node])) } }\n'
                 '    u0 mut.wipe() { this.kids.clear() }\n'
                 '    u32 .first() { if this.kids.len > 0 { this.kids[0].v } else { 99 } }\n'
                 '}'),
    ('mk', 'Node mk(u32 v) {\n    mut n := Node(v, new [Node])\n    n.kids.push(Node(v + 1, new [Node]))\n'
           '    n.kids.push(Node(v + 2, new [Node]))\n    n\n}'),
    ('seven', 'u32 seven() { 7 }'),
    ('G', '@tls mut [Node] G = new [Node]'),
    ('spoil', 'u32 spoil() {\n    for _ in 0..64 { G.push(Node(9, new [Node])) }\n    7\n}'),
    ('both', 'u0 both(&mut Node e, &mut Node owner, u32 d) {\n    owner.grow(d)\n    e.v = 6\n}'),
    ('take2', 'u0 take2(&mut Node h, u32 a, u32 b) { h.grow(a + b) }'),
    ('setv', 'u0 setv(&mut Node h, u32 d) {\n    h.v = d\n    h.kids.push(Node(d, new [Node]))\n}'),
    ('grow_arr', 'u0 grow_arr(&mut [Node] a) { for _ in 0..64 { a.push(Node(3, new [Node])) } }'),
]


def reborrowed_holders(b):
    for key, text in NODE_ITEMS:
        b.item(key, text)
    name = b.fresh('rb')
    kind = b.choice(['redirect', 'redirect', 'argcall', 'getmut', 'elemlink'])
    if b.chance(0.5):
        pre, r = ['mut root := mk(0)'], 'root'
    else:
        pre, r = ['G.clear()', 'G.push(mk(1))', 'G.push(mk(2))'], 'G[0]'
    if kind == 'redirect':
        target = b.choice([f'&mut {r}.kids[0]', f'&mut {r}.kids[1]', f'&mut {r}'])
        redirect = b.choice([f'{{ *pp = {target}; 7 }}', f'{{ *pp = {target}; seven() }}',
                             f'{{ *pp = {target}; spoil() }}'])
        receiver = b.choice(['h', '&mut *h'])
        call = b.choice([f'h.grow({redirect})', f'take2({receiver}, seven(), {redirect})',
                         f'take2({receiver}, {redirect}, seven())', f'setv({receiver}, {redirect})',
                         f'(&mut *h).grow({redirect})'])
        lines = pre + [f'mut h := &mut {r}', 'pp := &mut h', call, 'io::println(f"{h.v} {h.kids.len}")']
        if b.chance(0.5):
            lines.append('io::println(f"{h.first()}")')
        lines.append(f'{r}.kids.len as u32')
    elif kind == 'argcall':
        hold = b.choice([f'h := &mut {r}.kids[0]', f'h := &mut {r}', 'h := &mut G[0]'])
        if 'G[0]' in hold and r == 'root':
            pre = pre + ['G.clear()', 'G.push(mk(3))']
        arg = b.choice(['spoil()', 'seven()', '{ G.clear(); 3 }',
                        f'{{ {r}.kids.clear(); 3 }}' if 'kids' in hold else 'spoil()'])
        call = b.choice([f'h.grow({arg})', f'take2(&mut *h, {arg}, 1)', f'setv(&mut *h, {arg})'])
        lines = pre + [hold, call, 'io::println(f"{h.v} {h.kids.len}")', '0']
    elif kind == 'getmut':
        arr = b.choice(['v', f'{r}.kids'])
        if arr == 'v':
            pre = pre + ['mut v := new [Node]', 'v.push(mk(4))']
        resize = b.choice([f'for _ in 0..64 {{ {arr}.push(mk(2)) }}', f'{arr}.clear()', f'discard {arr}.pop()',
                           f'grow_arr(&mut {arr})', f'{arr} = new [Node]', f'{arr}.push(mk(5))'])
        inner = b.choice([[resize, 'io::println(f"{e.v}")'], ['e.grow(2)', resize, 'e.v = 3'], [resize, 'e.grow(1)']])
        lines = pre + [f'if some(e) = {arr}.get_mut(0) {{', *['    ' + s for s in inner], '}', f'{arr}.len as u32']
    else:
        arr = f'{r}.kids'
        hold = b.choice([f'k := &{arr}[0]', f'k := &mut {arr}[1]', f'mut h := &mut {r}\nk := &h.kids[0]'])
        act = b.choice([f'{r}.grow(seven())', f'both(&mut {r}.kids[0], &mut {r}, 2)', f'{r}.wipe()',
                        'h.grow(seven())' if 'mut h' in hold else f'{r}.grow(1)'])
        lines = pre + [hold, act, 'io::println(f"{k.v}")', '0']
    b.function(f'u32 {name}()', lines)
    b.print_call(name)


def kept_links(b):
    name = b.fresh('tl')
    ty = b.choice(['u32', 'i64'])
    store = b.choice(['raw', 'raw', 'holder', 'ret', 'tls', 'fnptr'])
    later = b.choice(['clear', 'shrink', 'zero', 'replace'])
    b.item('KEPT', '@tls mut usize KEPT = 0')
    if store in ('raw', 'fnptr'):
        b.item('keep_raw' + ty, f'u0 keep_raw{ty}(&mut [{ty}] v) {{ KEPT = (v as #mut [{ty}]) as usize }}')
        if store == 'raw':
            give = [f'keep_raw{ty}(&mut v)']
        else:
            b.item('callk' + ty, f'u0 callk{ty}(&mut [{ty}] v, fn(&mut [{ty}]) k) {{ k(v) }}')
            give = [f'callk{ty}(&mut v, keep_raw{ty})']
    elif store == 'holder':
        b.item('Hd' + ty, f'struct Hd{ty}(?&mut [{ty}] l)')
        b.item('put' + ty, f'u0 put{ty}(&mut Hd{ty} h, &mut [{ty}] v) {{ h.l = some(v) }}')
        give = [f'mut h := Hd{ty}(none)', f'put{ty}(&mut h, &mut v)']
    elif store == 'ret':
        b.item('pass' + ty, f'&mut [{ty}] pass{ty}(&mut [{ty}] v) {{ v }}')
        give = [f'l := pass{ty}(&mut v)']
    else:
        b.item('TL' + ty, f'@tls mut ?#mut [{ty}] TL{ty} = none')
        b.item('keep_tls' + ty, f'u0 keep_tls{ty}(&mut [{ty}] v) {{ TL{ty} = some(v as #mut [{ty}]) }}')
        give = [f'keep_tls{ty}(&mut v)']
    act = {'clear': 'w.clear()', 'shrink': f'*w = new [9{ty}]', 'zero': 'w[0] = 0',
           'replace': f'discard replace(w, new [9{ty}])'}[later]
    if store in ('raw', 'fnptr', 'tls'):
        later_fn = b.fresh('later')
        if store == 'tls':
            b.function(f'u0 {later_fn}()', [f'if some(p) = TL{ty} {{ unsafe {{ w := &mut *p\n    {act} }} }}'])
        else:
            b.function(f'u0 {later_fn}()', [f'unsafe {{ w := &mut *(KEPT as #mut [{ty}])\n    {act} }}'])
        change = f'{later_fn}()'
    elif store == 'holder':
        later_fn = b.fresh('later')
        b.function(f'u0 {later_fn}(&mut Hd{ty} h)', [f'if some(w) = h.l {{ {act} }}'])
        change = f'{later_fn}(&mut h)'
    else:
        change = act.replace('w.', 'l.').replace('*w', '*l').replace('(w,', '(l,').replace('w[', 'l[')
    lines = [f'mut [{ty}] v = new [1{ty}, 2, 3, 4, 5]']
    use = b.choice(['loop', 'div', 'last'])
    if use == 'loop':
        tail = [f'mut s := 0{ty}', 'for i in 0..n { s += v[i] }', 's']
    elif use == 'div':
        lines.append('d := v[0]')
        tail = ['if d != 0 { return 100 / v[0] }', '0']
    else:
        tail = ['v[n - 1]']
    b.function(f'{ty} {name}()', lines + give + ['n := v.len', change] + tail)
    b.print_call(name)


def hidden_lengths(b):
    b.item('hidv', '&[u8] hidv(&[u8] p) { p }')
    b.item('hidvm', '&mut [u8] hidvm(&mut [u8] p) { p }')
    b.item('shrink', 'u0 shrink(&mut [u8] v) { discard v.pop() }')
    name = b.fresh('hl')
    writable = b.chance(0.5)
    link = b.choice(['hidvm(&mut v)', '&mut v'] if writable else ['hidv(&v)', '&v'])
    names = ['(*r)', 'v']
    tested, used = b.choice([(names[0], names[0]), (names[0], names[1]), (names[1], names[0])])
    shrinker = b.choice(['v', '(*r)'] if writable else ['v'])
    shrink = b.choice([f'discard {shrinker}.pop()', f'{shrinker}.clear()', 'v = new [9u8]', 'v = new [u8]',
                       f'while some(x) = {shrinker}.pop() {{ discard x }}', 'shrink(&mut v)'])
    test, use = b.choice([(f'{tested}.len > 0', f'a / {used}.len'), (f'0 < {tested}.len', f'{used}[0] as usize'),
                          (f'{tested}.len > 1', f'{used}[1] as usize'),
                          (f'{tested}.len >= 2', f'{used}[{used}.len - 2] as usize')])
    b.function(f'usize {name}(usize a)', [f'mut [u8] v := [{b.choice(["1u8", "1u8, 2", "1u8, 2, 3"])}]', f'r := {link}',
                                          f'if {test} {{', f'    {shrink}', f'    return {use}', '}', 'a'])
    b.print_call(name, '7')


SHAPES = {'reborrowed_holders': reborrowed_holders, 'kept_links': kept_links, 'hidden_lengths': hidden_lengths}
