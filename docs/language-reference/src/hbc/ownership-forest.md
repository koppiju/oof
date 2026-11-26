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

The compiler proves the rule where it can. It always succeeds when

- the type of X cannot own anything of the type of Y's root (for example, X is a leaf type with no owner fields), or
- X was allocated in the current function and no link into X or its subtree was created since — then Y, being
  reachable by the code, cannot lie in X's subtree, or
- Y and X are held by different local variables (distinct ownership roots), or
- X is put back where it came from: it was moved out of a place inside Y (or another place of the same object), and
  since then nothing has been moved into a heap object and no function has been called — before the move, Y owned X,
  so Y is not in X's subtree, and taking owners out of objects cannot change that:

  ```oof
  mut ?*Node l = n.next
  if some(mut x) = l {
      x.count += 1
      n.next = some(x)          // proven: `x` came out of `n.next`
  }
  ```

Otherwise the move is preceded by an **ownership check**: starting from Y, the chain of ownership parents is
followed until an ownership root is reached; if X is encountered, the program panics. Allocations that may take part in
such a check store their ownership parent, and moving an owner updates it.

With the default representation of the ownership forest (below), the check costs time proportional to the depth of Y
in its ownership tree. It appears in the
[instrumentation report](report.md) together with the reason why it could not be proven, typically that the
destination was reached through a link.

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
@affine struct Elem(i32 v, ?*Holder child)
@affine struct Holder([Elem] items)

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

## Representations

At the moment X is installed it is always an ownership root: its owner has just been moved out of its previous place
into a local variable or temporary. So "Y is not owned by X" means "the root of Y's ownership tree is not X". The
compiler offers two runtime representations of the forest for answering this question, selected with
`--ownership-repr` (both use the same header word and the same instrumentation sites; the report does not change):

| `--ownership-repr` | Each object stores | Moving an owner | Ownership check |
|---|---|---|---|
| `parent` (default) | its ownership parent | O(1): set the parent | O(depth of Y): walk the parents up from Y |
| `label` | the root of its ownership tree | O(size of the moved subtree): relabel it, unless its root stays the same | O(1): compare Y's root with X |

With root labels, every move that changes the root of a subtree relabels the whole subtree: installing X relabels X's
subtree with Y's root, and moving an owner out of a heap object into a local relabels the moved subtree with its new
root. Moves between frames, and moves within one tree, change no root and cost nothing. Labels therefore pay off for
deep structures that grow by small pieces (appending a node to a long list), and lose badly where large subtrees are
taken out and put back (recursive tree updates such as `n.left = insert(n.left, key)`, which relabel the subtree at
every level) or built bottom-up (`new Node(left, right)` relabels both subtrees). The parent representation is the
default because its worst case is bounded by the depth of the checked destination, while the label representation's
worst case is in the bookkeeping of every move — including moves in code without any remaining check.

If an operation installs an owner straight out of another heap object (without a temporary in between), the label
check first relabels it as the root it is about to become.
