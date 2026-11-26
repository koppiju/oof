# Owners

## Storage roots

Every place lies in exactly one **storage root**: a local variable (including parameters and temporaries), a heap
allocation, the buffer of a growable array, or a global variable. Storage roots are the unit of lifetime: a root
comes into existence and ceases to exist as a whole.

## Ownership

A heap allocation is created by `new` and is owned by exactly one *owning place* of type `*T` or `*mut T` (or `?*T`, or
a growable array element of owner type). The owning place is either

- in a local variable — the allocation is an **ownership root**, or
- in another heap allocation — that allocation is its **ownership parent**.

Moving an owner changes the owning place but never the address of the allocation. Owners cannot be copied; links
cannot be converted into owners.

## Rules

1. *Unique ownership.* At every point every live heap allocation has exactly one owning place. This is maintained by
   the move semantics of owners: moving out of a place makes it moved-out (or `none`).
2. *Acyclic ownership.* The ownership parent relation is a forest: no allocation is its own ancestor. Moving an owner
   into a place inside another allocation is subject to the [ownership forest rule](ownership-forest.md).
3. *Destruction.* When an owning place is destroyed or overwritten while it holds an owner, the owned allocation is
   destroyed together with everything it owns, following the [destruction protocol](destruction.md).
