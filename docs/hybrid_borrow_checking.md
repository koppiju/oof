# Table of Contents

1. [Introduction](#introduction)
    1. [Analysis Concept](#analysis-concept)
    2. [Runtime Verification](#runtime-verification)
        1. [Owner-based reference counting](#option-1--owner-based-reference-counting)
        2. [CHERI capabilities](#option-2--cheri-capabilities)
    3. [Examples](#examples)
2. [Place Analysis](#place-analysis)
    1. [Datastructures](#datastructures)  
        1. [Place Tree](#place-tree)
        2. [Loan](#loans)
        3. [OIR](#oir)
    2. [Analysis](#analysis)

<br>

# Introduction

This document describes hybrid borrow checking based on the `Place Analyzer` pass.

## Analysis concept

'hybrid borrow checking' is inspired by Rust’s static borrow checker, but with a different treatment of reference uses.

Rust classifies reference uses into two categories at compile time:
- statically provable sound
- statically unsound

hybrid borrow checking, classifies reference uses into three categories during compile time:
- statically provable sound
- statically provable unsound
- neither (i.e. neither statically provable sound nor statically provable unsound)

If the use of a reference falls into category 1, the compiler has proven that dereferencing it can never lead to a memory safety violation.

If a reference use falls into category 2, the compiler has proven that a memory safety violation would occur.
In this case the program is rejected and a compile-time error is produced.

References that fall into category 3 cannot be classified statically.
Such references are therefore instrumented so that violations can be detected at runtime.

## Runtime verification
Two possible implementations for this runtime verification are considered:

- ### Option 1 – Owner-based reference counting

    Traditional reference counting is not an option, since cyclic references may lead to memory leaks.
    Instead, mini-oof assigns a single owner to each allocation.
    Non-owning references to the allocation are tracked using a reference counter.
    The following conditions are enforced at runtime:
    - Creating an instrumented pointer sets the reference count to 1
    - Borrowing from an instrumented pointer increments the reference count
    - When the owner goes out of scope and is destroyed, the reference counter must be 1.
        If the counter is greater than 1, a runtime error is produced.
    - When a non-owning reference goes out of scope, the reference counter is decremented.
        If this operation causes the counter to reach 0 while the owner still exists, a runtime error is produced.

- ### Option 2 – CHERI capabilities

    An alternative approach is based on [CHERI](https://www.cl.cam.ac.uk/research/security/ctsrd/cheri/) capabilities.
    A capability is a pointer that additionally stores metadata such as:
    - memory bounds (lower and upper limit)
    - permissions (read, write, execute)
    - a validity tag

    Conceptually, capabilities can be seen as a form of hardware-supported fat pointers.
    Using the validity tag, the concept of owner-based reference tracking 
    (as described in option 1) can be partially delegated to the hardware.

    The following scheme can be used:
    - When the owner allocates an object, the capability’s validity tag is set.
    - When the owner deallocates the object, the validity tag is cleared.
    - If a non-owning reference attempts to dereference the object after the owner has been destroyed, the invalid capability triggers a hardware exception.

    This approach eliminates the runtime overhead required by option 1 but requires
    an additional CHERI backend + Hardware / Emulator, i.e. can only be used in a specific environment.

## Examples

A list of examples to give the reader a better understanding of what kinds of programs hybrid borrow checking allows,
but rusts static borrow checker rejects:

1. ### Correlated Branches

    ```rs
    struct Point ( int x, int y )

    void consume_point(Point p) {
        // does something with p ..
    }

    int main() 
    {
        Point a = Point(3,4);
        Point b = Point(5,6);
        bool choose_a = random_bool();

        &Point selected;

        if choose_a {
            selected = &a;
        } else {
            selected = &b;
        }

        if choose_a {
            consume_point(b);
        } else {
            consume_point(a);
        }

        consume_point(*selected);
    }
    ```

    TODO: explanation

2. ### References stored in a dynamic collection

    ```rs
    struct Point (int x, int y)

    void consume_point(Point p) {
        // does something with p ..
    }

    int main() 
    {
        Point p = make_point();
        [&Point] points;

        points.push(&p);

        while true {
            points.pop();
        };

        if points.is_empty() {
            consume_point(p);
        };

        return p.x;
    }
    ```

    TODO: explanation

3. ### TODO: add more examples ..

<br>

# Place Analysis

Now that you have got a general understanding of what hybrid borrow checking is, 
let's dive into a more detailed description of how hybrid borrow checking is implemented.

## Datastructures

Before diving into the actual analysis, this document describes the underlaying datastructures
the analysis is performed on.

### Place Tree

A place tree represents all places (= staticly known memory locations) that exist around a function.  
This means it does not only represent all places that exist within a function itself (like root.intern.a, root.intern.x, root.intern.r.0 .. root.intern.r.3  in the example below),
but also surrounding places like the one `this` borrows from, or the places references passed as arguments
borrow from (like root.extern.*a in the example below). 

the place tree of the following program:

```
int foo(&int a) {
    int x;
    [int; 4] r;

    return 0;
}
```

looks like this:

```
.
└── root
    ├── intern
    │   ├── a
    │   ├── $return
    │   ├── x
    │   └── r
    │       ├── 0
    │       ├── 1
    │       ├── 2
    │       └── 3
    └── extern
        └── *a
```

Place trees also contain call results, i.e. the following programs place tree

```rs
int foo(&int x) {
    return 0;
}

int main() {
    int arg = 0;
    int result = foo(&arg);
    return 0;
}
```
looks like this:

```
.
└── root
    ├── intern
    │   ├── $return
    │   ├── arg
    │   ├── result
    │   └── $call_0
    │       └── return
    └── extern
```

where `$call_0` refers to the call to `foo`.
Each (leaf) place is then defined as 

```rs
struct Place {
    name: String,
    ty: TypeId,
    lifetime: Lifetime,
    available: bool,
    children: Vec<PlaceId>,
    parent: Option<PlaceId>,
    is_mut: bool,
}
```

### Loans

A loan is defined as

```rs
struct Loan {
    mutable: bool,
    from: PlaceId,
    to: PlaceId,
    lifetime: Lifetime,
}
```

When borrowing from one place to another, like so:

```cpp
int main() {
    int x = 0;
    &int y = &x;
    return 0;
}
```

a loan `{ mutable: false, from: root.intern.x, to: root.intern.y, lifetime: <lifetime> }` is created.


### OIR

OIR stands for 'operation intermediate representation' and is control flow graph representation
of each function that focuses on 6 operations:
- move(from, to) 
- copy(from, to)
- borrow(from, to) 
- read(from)
- write(to)
- drop(from)

the following program:

```cpp
int main() {
    int x = random();
    int y;

    if x > 100 {
        y = 5;
    } else {
        y = 7;
    }
}
```

may be lowered into:

```
main() {
  write to root.intern.x
  condition {
    0: {
      read from root.intern.x
      write to root.intern.y
      write to root.intern.$return
    }
    1: {
      write to root.intern.y
      write to root.intern.$return
    }
  }
  return
}
```

## Analysis

The analysis pass walks through the [oir](#oir) and and checks for obligation violations. It focuses on 4 core obligations in particular:

- lifetime: a reference must not outlive its owner
- bounds: an index must point inside its collection
- available: a place must be initialized and not moved
- permission: a place must not be written to or moved while borrowed

### Joins

Each branch is analysed with its own place tree state. When branches join, the
following facts are combined for every place:

- availability (initialized or moved)
- active loans from the place
- the loan a reference points to

Equal facts stay definite. A loan that is active on every branch stays active.  
A loan that is absent on every branch stays absent. Otherwise it is maybe active.  
If a reference borrows from `a` in one branch and `b` in another, it points to
both of the two corresponding loans after the join.

Each following operation is checked against every possible joined state:

- sound in every state: no runtime check
- unsound in every state: compile-time error
- sound in some states and unsound in others: runtime verification

For example, moving from `x` in only one branch makes a later use (e.g. borrow, read, write,..) of
`x` require runtime verification. Moving from `x` in every branch makes that
borrow a compile-time error.
