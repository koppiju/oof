# The ownership forest

Unique ownership alone does not rule out ownership cycles. In

```oof
mut a := new Node(1, none, none)
mut b := new Node(2, none, none)
&mut Node r = &mut *b
a.next = some(b)             // a owns b
r.next = some(a)             // b owns a — a cycle
```

every node still has exactly one owner, but after the last line neither node is owned by a local variable: nothing
would ever destroy them.

## The rule

> Moving an owner of an allocation X into a place inside storage root Y requires that Y is not X and that Y is not
> owned, directly or indirectly, by X.

The last line of the example violates the rule: the destination `r.next` lies in `b`, and `b` is owned by `a`.

When the move overwrites a place, the old value is destroyed first and the rule is checked afterwards, against the
ownership forest as the destructors of the old value left it (*since 0.0.6*; before, the check came first, and a
destructor that moved owners through stored links could make the install close a cycle).

The compiler proves the rule where it can. It always succeeds when

- the type of X cannot own anything of the type of Y's root (for example, X is a leaf type with no owner fields), or
- X was allocated in the current function and no link into X or its subtree was created since — then Y, being
  reachable by the code, cannot lie in X's subtree, or
- Y and X are held by different local variables (distinct ownership roots), or
- X comes from [tracked regions](lifetime.md#links-into-owned-storage) and Y lies in none of them (*since 0.0.16,
  preview*). The compiler knows every link into the heap storage of a tracked region, and which region each of
  them points into. Y is a place the function reaches from a variable through owners and links; if none of those
  links is one into a region X comes from, Y is not inside what X owns. This covers a value built in one variable
  and stored into a structure behind a link, and functions that are given both:

  ```oof
  u0 mut.insert([]char key, Json value) {             // a method of an object with members
      this.members.push(Member(key.copy(), value))    // no check: `value` and `this` are apart
  }
  ```

  What the callers pass decides here: the regions of `value` and of the object are tracked in `insert` only if
  every call passes a tracked region that no other link of the caller points into and that no other argument
  reaches. A call that passes a link into the value it moves (`node.insert(key, tree)` where `node` lies inside
  `tree`) makes the two one region, and the check stays. A destination behind a link the function found in memory
  (a stored link) lies in no tracked region: every link into a tracked region is in a variable or in a value a
  variable holds, and a region stops being tracked when an owner of unknown origin is moved into it. A call that
  may move owners between the places behind its arguments, also between places it reaches only through links
  stored there, makes the regions behind those arguments
  [one region](lifetime.md#links-into-owned-storage) for its caller, so a value taken from one of them is not
  apart from a destination in another afterwards. If a link to the variable holding X itself exists, a destination behind a link of unknown origin proves nothing, and the check
  stays, or
- X is installed *above or beside the place it was taken from* (*since 0.0.6*; until 0.0.5 only "put back where it
  came from"): X was moved out of a place below the target of a local link or owner `b` (reached from it through
  fields and owners only), and Y is reached from the target of `b` through fields and owners only, or through a
  link that was made from such a place. Before the move, X lay strictly below the target of `b`, so it does not own
  it; and Y lies in or below that target, while X, held by a local, is an ownership root. Three common shapes:

  ```oof
  // put back: the value returns to the place it came from
  mut ?*mut Node l = n.next
  if some(mut x) = l {
      x.count += 1
      n.next = some(x)
  }

  // ancestor: the value moves up, e.g. unlinking the node behind `p`
  mut ?*mut Node victim = p.next
  if some(mut v) = victim {
      p.next = v.next
  }

  // sibling: the value moves to another field of the same object, or below it
  mut ?*mut Tree l = t.left
  if some(x) = l {
      if some(r) = &mut t.right {
          r.left = some(x)
      }
  }
  ```

  The proof is kept across the statements in between as long as they cannot make X own the target of `b`:

  - owners installed into X (or, through a link, anywhere) must themselves have been taken from below `b`;
  - a new object counts as taken from below every `b` that already had its value when it was allocated (*since
    0.0.16, preview*): it owns nothing older than itself. So a block allocated in the function, given the old
    successor of `b` (taken from `b.next`) and then installed as `b.next`, needs no check, even if a link to it was
    stored somewhere; a `b` assigned after the allocation may point into the new object and proves nothing for it;
  - no function is called and no user destructor runs (they could install anything); `replace(l, v)` is no
    such call (*since 0.0.16, preview*) if `l` is a variable of link type and the result goes into a local
    variable or temporary: it moves the old value out of the target of `l` and installs `v` there, so the value
    it returns was taken from there (`match replace(this, Json::Null) { ..., other => *this = other }` puts it
    back). Every other `replace` (of a place named in the call, `replace(&mut n.next, v)`, or with its result
    stored through a link) ends the proof like a call;
  - X does not own shared-mutable storage (`sync`) that could own Y's storage: another thread could install
    below X at any time, also while this thread holds a lock;
  - `b` is not reassigned, and neither `b` nor the local holding X is linked itself;
  - a link made from a place below `b` (`r` above) stops counting as "below `b`" as soon as an owner is moved out
    of a heap object: the object it points into might be the one that was moved out. Take the value first, then
    make the link.

  Rotations written through a cursor link (`&mut ?*Tree`) are covered by the same rule: every install is above or
  beside the place its value was taken from.

Otherwise the move is preceded by an **ownership check**. How it is carried out depends on the
[lowering](#representations) of the check. With ownership parents, the chain of ownership parents is followed from Y
until an ownership root is reached; if X is encountered, the program panics. Allocations that may take part in such
a check store their ownership parent, and moving an owner updates it. The check then costs time proportional to the
depth of Y in its ownership tree. With the default lowering, the descent, nothing is stored: the check visits what X
owns and looks for Y's storage there.

The check appears in the [instrumentation report](report.md) together with the reason why it could not be proven,
typically that the destination was reached through a link and the moved owner did not come from below it.

The checks are on by default. The compiler option `--no-cycle-checks` removes them (*since 0.0.4*): a program then
never panics for an ownership cycle, and a cycle it creates is leaked — its objects are never destroyed, so their
destructors never run. The report states how many checks were disabled.

## Ownership parents

The parent chain the check follows is maintained by bookkeeping on every move of an owner (or of a value containing
owners). The *parent* of a heap allocation is the storage root its owner lives in:

| The owner is stored in | Parent of the allocation |
|---|---|
| a local variable, temporary or parameter (a frame), or a global | none — the allocation is an ownership root |
| another heap allocation Y | Y |
| an element of a growable array | the parent the array's handle would give: the root containing the handle (none if that is a frame) |

Elements of a growable array do not use the array's element storage as their parent, because that storage is
reallocated when the array grows; the root holding the handle is stable. Consequently, moving a growable array handle
from one root to another updates the parents of all its elements, while growing it updates none.

The element storage itself is still a storage root, and a link can point into it (`&mut v[i]`, for elements that
are structs with owner fields). An ownership check whose destination is reached through such a link starts at the
element storage, so the storage records the root holding the handle (its *holder*): the check continues there, as if
the destination lay in the holder. The record is written when the storage is allocated or relocated (`push`) and
updated whenever the handle is moved to another root, together with the parents of the elements. An owner stored
into an element through such a link gets the holder as parent, never the storage, so relocating the storage leaves
no parent pointing to freed memory. Without this, the following cycle would go unnoticed:

```oof
struct Elem(i32 v, ?*Holder child)
struct Holder([Elem] items)

mut x := new Holder(new [Elem])
x.items.push(Elem(1, none))
&mut Elem r = &mut x.items[0]
r.child = some(x)            // ownership check fails: the destination lies in the storage held by x
```

Moving a growable array handle into one of its own elements is rejected the same way (the element storage is the
destination).

Every operation that moves owners updates the parents of the moved allocations: assignments and initializations,
`new`, `push`, `pop`, `replace`, `swap`, and passing owners to or returning them from functions. Moving an owner out of
a heap allocation into a local variable or temporary makes it an ownership root. Moving owners between frames needs no
update: their allocations are ownership roots before and after. `push`, `replace` and `swap` into storage inside a heap
allocation are subject to the ownership check like assignments.

Where an allocation has a back link to its owner — a link field whose target has an owner field of the
allocation's type, like `prev` and `next` — the walk needs no stored parent: if `x.prev` is `p` and `p.next` owns
`x`, then `p` is the parent of `x`. The check follows such *mirrored* back links and reads the stored parent
only where the mirror is missing (`runtime-checks.md`, "Mirrored links"). An owner field that mirrors a back link
reads `none` as soon as its owner has been moved out.

## Representations

At the moment X is installed it is an ownership root in almost all cases: its owner has just been moved out of its
previous place into a local variable or temporary. The rule can be decided from either side: from Y upwards ("is X
an ancestor of Y?") or from X downwards ("does Y lie in the subtree of X?"). The compiler offers four lowerings of
the check, selected with `--ownership-repr` (`descent` and `interleaved` *since 0.0.6*). They use the same
instrumentation sites and decide every check the same way; they differ in what is stored per object and in what a
check and a move of an owner cost:

| `--ownership-repr` | Each object stores | Moving an owner | Ownership check |
|---|---|---|---|
| `parent` | its ownership parent | O(1): set the parent | O(depth of Y): walk the parents up from Y |
| `label` | the root of its ownership tree | O(size of the moved subtree): relabel it, unless its root stays the same | O(1): compare Y's root with X |
| `descent` (default) | nothing | nothing | O(size of the subtree of X): visit what X owns, compare with the destination |
| `interleaved` | its ownership parent | O(1): set the parent | O(min(depth of Y, size of the subtree of X)): both walks in turn |

### Root labels

With root labels, every move that changes the root of a subtree relabels the whole subtree: installing X relabels X's
subtree with Y's root, and moving an owner out of a heap object into a local relabels the moved subtree with its new
root. Moves between frames, and moves within one tree, change no root and cost nothing. Labels therefore pay off for
deep structures that grow by small pieces (appending a node to a long list), and lose badly where large subtrees are
taken out and put back (recursive tree updates such as `n.left = insert(n.left, key)`, which relabel the subtree at
every level) or built bottom-up (`new Node(left, right)` relabels both subtrees).

If an operation installs an owner straight out of another heap object (without a temporary in between), the label
check first relabels it as the root it is about to become.

### Descent

*Since 0.0.6.* The descent needs no ownership parent and no bookkeeping: the `o` operations disappear from the
program and from the report, and the objects lose the ownership parent in their metadata (see
[which roots have metadata](runtime-checks.md#which-roots-have-metadata)) unless another check needs it. The check visits every heap object and every
element storage that X owns, directly or indirectly, and panics if the address of the destination lies inside one
of them. It reads only the owners stored in these objects.

- The work is bounded by the size of the moved value, that is, by the work of destroying it. Subtrees whose type
  cannot own an object of the destination's type are not entered.
- It is cheap where the parent walk is expensive (a short chain appended to a long list: the walk visits the list,
  the descent the chain) and expensive where the parent walk is cheap (a large tree installed into a shallow
  place).
- Shared-mutable storage (`sync`) is never read by a descent, because another thread may change it under its lock.
  A check that would have to look for the destination below shared-mutable storage owned by X keeps the parent walk,
  and the objects it may visit keep their ownership parent and its bookkeeping.
- The test of [`owns`](assume.md) is not affected: it compares the objects X owns with the root of the destination
  and keeps the metadata of these objects.

### Interleaved

*Since 0.0.6.* `interleaved` keeps the ownership parents of `parent` and runs both walks in turn, with doubling
budgets; the first one that finishes decides. It never does more than a small constant times the work of the
cheaper walk, at the price of the parent word and its bookkeeping. It applies to moved values that are a single
owner (`*T`, `?*T`); other values use the parent walk.

### Which one

*Preview (D191):* `descent` is the default. With the metadata in a table of the runtime (`runtime-checks.md`, "Where
the metadata lives"), every ownership parent is a table entry that each owner move updates, so the bookkeeping of
`parent` costs far more than in a header; the descent needs none. Up to 0.0.9 `parent` was the default: its worst
case is bounded by the depth of the checked destination, while the label representation's worst case is in the
bookkeeping of every move — including moves in code without any remaining check. `descent` removes the bookkeeping of every owner move and the ownership parent of every object; its worst case is the size of the
moved value. The report does not change between `parent`, `label` and `interleaved`; with `descent` it lists no
ownership bookkeeping except for checks below shared-mutable storage and for the test of `owns`.
