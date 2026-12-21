# Initialization states

At every point of the program each local variable — and each field of a local struct, recursively, including fields
reached through owners — is in one of three states:

| State | Meaning | Can be read | Can be assigned |
|---|---|---|---|
| *uninitialized* | declared without a value | no | yes, initializes it |
| *live* | holds a value | yes | yes (old value is destroyed first) |
| *moved-out* | its value was moved away | no | yes, makes it live again (field by field: once every field is assigned) |

An aggregate is live if all its fields are live. Assigning every field of an uninitialized struct one by one
makes the struct live: it is then constructed exactly like a struct assigned as a whole, so if one of its fields is
moved out later, its destructor still runs (see [Partially moved objects](../hbc/destruction.md#partially-moved-objects)).
A struct of which only some fields were assigned was never constructed; only those fields are destroyed.
A struct whose value was moved out can be refilled the same way, but it must not be used until every field is
assigned again (*since 0.2.8, preview*: see [Refilling a moved-out value](copy-move.md#refilling-a-moved-out-value)).

At a point where control flow paths merge, a place is live only if it is live on every incoming path. If its state
differs between paths (live on one, moved-out on another), it is treated as moved-out; the compiler still knows on
which paths it must be destroyed and generates the destruction code accordingly.

```oof
p := new Point(1, 2)
if c {
    consume(p)
}
// p is moved-out here (it may have been moved); using p is an error.
// At the end of the scope p's allocation is destroyed only if c was false.
```

Immutable variables (declared without `mut`) can be initialized exactly once; deferred initialization is allowed
if every path initializes the variable at most once:

```oof
u32 x
if c { x = 1 } else { x = 2 }
```
