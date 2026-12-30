"""Object invariants: facts about whole objects (a list whose `tail` is a link into its own nodes, the keys of a
registry, the origin of an owner) that must end when the object is moved out, refilled, overwritten or written
through a route the invariant does not see.

  box_moves       lists in variables, boxes and holder fields moved between each other, reboxed, taken out of
                  boxes, refilled field by field, linked from a heap holder; tails parked, kept and restored.
  inline_parts    lists inline in structs (`Outer`, `Deep`): links into inline parts, whole stores through links,
                  partial refills, local link blocks whose target is overwritten before the write through the link;
                  some programs also move a boxed holder out and refill it (`hv = *hb`, `*hb = Holder(...)`).
  linked_overwrite one storage (variable, box, inline field, holder) linked, overwritten by another list in one of
                  several ways, then written through the stale link.
  scoped_shells   `inline_parts` with boxes declared in blocks and loop bodies: their values are moved out to
                  variables that outlive the block, which then frees the emptied boxes alone.
  wrapped_holders lists in boxes owned by a struct stored inline in a holder: holders and wraps moved out of
                  boxes, refilled whole or in part, overwritten through links, emptied boxes freed in blocks.
  registry_keys   the ids of a keyed registry of owners rewritten through reinterpreting casts, then lookups and
                  removals by id.
  origin_bases    new objects that take in owners a held link points into (aliasing grafts, allocations in loops).
"""
from ..builder import unsafe_block
from .lists import box_moves, inline_parts, linked_overwrite, scoped_shells, wrapped_holders


REGISTRY_ITEMS = '''struct Item(i64 id, i64 val, [&mut Item] refs)
struct Reg([*mut Item] items)
impl Reg {
    ?usize .find(i64 id) {
        for i in 0..this.items.len { if this.items[i].id == id { return i } }
        none
    }
    u0 mut.add(i64 id, i64 val) {
        if some(_) = this.find(id) { return }
        this.items.push(new Item(id, val, new [&mut Item]))
    }
    u1 mut.link(i64 a, i64 b) {
        i := this.find(a) else return false
        j := this.find(b) else return false
        x := &mut *this.items[i]
        y := &mut *this.items[j]
        x.refs.push(y)
        true
    }
    u1 mut.remove(i64 id) {
        i := this.find(id) else return false
        discard this.items.swap_remove(i)
        true
    }
    i64 .total() {
        mut i64 t = 0
        for &it in this.items {
            t += it.val
            for r in it.refs[..] { t += r.val }
        }
        t
    }
}'''


def registry_keys(b):
    b.item('Reg', REGISTRY_ITEMS)
    route = b.choice([
        'p := &mut r.items as #mut [*mut Item] as #mut #mut #mut u8\ndata := *p\nobj := *(data + k)\n*obj = fresh',
        'p := &mut r.items as #mut [*mut Item] as #mut #mut #mut i64\ndata := *p\nobj := *(data + k)\n'
        '*obj = fresh as i64',
        'it := &mut *r.items[k]\nq := &mut it.id as #mut i64 as #mut u8\n*q = fresh',
        'it := &*r.items[k]\nq := &it.id as #i64 as #mut i64\n*q = fresh as i64',
        'it := &*r.items[k]\nq := (&it.id as #i64) as usize\n*(q as #mut i64) = fresh as i64',
        'it := &*r.items[k]\nw := ex_unconst(&it.id as #i64 as #u8) as #mut i64\n*w = fresh as i64'])
    if 'ex_unconst' in route:
        b.externs.add('#mut u8 ex_unconst(#u8 p)')
    rename = b.fresh('rename')
    b.function(f'u0 {rename}(&mut Reg r, usize k, u8 fresh)', unsafe_block(route))
    name = b.fresh('rk')
    ops = ['mut r := Reg(new [*mut Item])', 'r.add(1, 10)', 'r.add(5, 50)', 'r.add(6, 60)',
           f'{rename}(&mut r, {b.choice([0, 1, 2])}, {b.choice([5, 1, 6])})',
           b.choice(['discard r.link(1, 5)', 'discard r.link(5, 1)', 'discard r.link(6, 5)'])]
    if b.chance(2 / 3):
        ops.append(b.choice(['discard r.link(1, 6)', 'discard r.link(6, 1)']))
    ops.append(f'io::println(f"{name} remove {{r.remove({b.choice([5, 1, 6])})}}")')
    if b.chance(0.5):
        ops.append('discard r.remove(5)')
    ops += ['io::println(f"{r.total()}")', 'r.items.len as i64']
    b.function(f'i64 {name}()', ops)
    b.print_call(name)


def origin_bases(b):
    b.item('ONode', 'struct ONode(i32 v, ?*mut ONode next)')
    b.item('graft', 'u0 graft(&mut ?*mut ONode a, &mut ONode b) {\n    mut x := new ONode(5, none)\n'
                    '    if some(o) = replace(a, none) { x.next = some(o) }\n    b.next = some(x)\n}')
    b.item('depth', 'i32 depth(&ONode n) {\n    mut d := n.v\n    if some(m) = &n.next {\n        d += 10 * m.v\n'
                    '        if some(k) = &m.next { d += 100 * k.v }\n    }\n    d\n}')
    shape = b.choice(['alias', 'loop', 'held'])
    if shape == 'alias':
        lines = ['mut root := new ONode(1, none)', 'root.next = some(new ONode(2, none))',
                 b.choice(['if some(n) = root.next { graft(&mut root.next, &mut *n) }',
                           'if some(n) = root.next { graft(&mut n.next, &mut *root) }',
                           'if some(n) = root.next { graft(&mut root.next, &mut *root) }']),
                 'depth(&*root)']
    elif shape == 'loop':
        lines = ['r := new ONode(1, none)', '&mut ONode b = &mut *r', 'mut opt := some(r)',
                 f'for i in 0..{b.choice([2, 3])} {{', '    mut x := new ONode(i, none)',
                 f'    if i == {b.choice([1, 0, 2])} {{',
                 '        if some(o) = replace(&mut opt, none) { x.next = some(o) }', '    }', '    b.next = some(x)',
                 '}',
                 'if some(o) = &opt { depth(&*o) } else { 0 }']
    else:
        lines = ['mut a := new ONode(1, none)', 'mut b := new ONode(2, none)', 'l := &mut *a',
                 b.choice(['b.next = some(a)', 'mut x := new ONode(3, some(a))\nb.next = some(x)',
                           'mut x := new ONode(3, none)\nx.next = some(a)\nl.next = some(x)']),
                 b.choice(['l.v = 9', 'io::println(f"{l.v}")', 'l.next = none']), 'depth(&*b)']
    name = b.fresh('od')
    b.function(f'i32 {name}()', lines)
    b.print_call(name)


SHAPES = {'box_moves': box_moves, 'inline_parts': inline_parts, 'linked_overwrite': linked_overwrite,
          'scoped_shells': scoped_shells, 'wrapped_holders': wrapped_holders,
          'registry_keys': registry_keys, 'origin_bases': origin_bases}
