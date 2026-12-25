# Introduction

oof is a statically typed, compiled systems programming language. It aims to be

- **safe**: outside of `unsafe` code, a program has no memory errors (no use of freed memory, no access outside of an
  array) and no data races,
- **fast**: values live on the stack or in heap objects with one owner, there is no garbage collector, and the safety
  checks that the compiler can prove are left out of the program,
- **practical**: a program does not have to be proven correct before it runs.

The last point is what sets oof apart from other languages that manage memory through ownership. A reference, called a
*link* in oof, may be used freely, and it is always safe to use. Where the compiler cannot prove that, the program
checks it at run time, and the compiler reports the check: where it is, why it is needed and how to get rid of it.
This is called [hybrid borrow checking](hbc/index.md). A program can be written quickly with the help of these checks,
and then be tightened step by step until none is left. From then on its memory safety is proven at compile time. Code
that must be free of checks can demand it with [static mode](hbc/static-mode.md).

## A first program

```oof
use std.io

struct Node(
    i32 value,
    ?*mut Node next,  // the owner of the next node, or `none`
    ?&mut Node prev,  // a link to the previous node, or `none`
)

u8 main() {
    head := new Node(1, none, none)
    head.next = some(new Node(2, none, some(&mut *head)))

    io::println(f"{head.next?!.value}")
    0
}   // here `head` ends: both nodes are freed
```

```text
2
```

The program builds a list of two nodes that point to each other:

- `struct` declares a type with named fields ([Structs](items/structs.md)).
- `new` creates an object on the heap and gives its *owner*, here of type `*mut Node`. The object is freed when its
  owner goes away ([Owners](types/indirection.md#owners)).
- `&mut Node` is a link: it points to a node without owning it ([Links](types/indirection.md#links)).
- `?` marks a type whose value may be missing (`none`, [Optionals](types/optionals.md)), and `?!` takes the value out
  or stops the program if there is none.
- `f"..."` is text with values in braces ([Formatting](expr/format.md)).
- `main` returns the exit code of the program, `0` for success.

The two nodes point to each other in a circle, which is no problem: only the link from the first node to the second one
is an owner.

## About this reference

This book describes the syntax and the meaning of the language. It is meant for looking things up, but every page
starts with what a feature is for and an example, so it can also be read from front to back. [Notation](notation.md)
explains how examples and grammar are written.

Three other books belong to it:

- the [standard library reference](../../stdlib-reference/book/introduction.html) describes the library modules,
- the [compiler reference](../../compiler-reference/book/introduction.html) describes the command line of the compiler
  `oofc` and its messages,
- the [poof reference](../../poof-reference/book/introduction.html) describes the build tool `poof`.
