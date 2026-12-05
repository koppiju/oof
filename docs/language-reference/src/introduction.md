# Introduction

oof is a statically typed, compiled systems programming language. It aims to be

- **safe**: memory safety and the absence of data races are guaranteed for code outside of `unsafe` regions,
- **fast**: values live on the stack or in uniquely owned heap allocations, there is no garbage collector, and
  safety checks that the compiler can prove are compiled away,
- **practical**: the language does not force the programmer to prove everything up front.

The last point is what distinguishes oof from other languages with ownership-based memory management.
oof uses *hybrid borrow checking*: every link is safe to use, but the compiler is not required to prove this
statically. Whatever it cannot prove is checked at run time, and every such check is reported. A program can
therefore be written quickly with the help of dynamic checks and then be tightened step by step until the
compiler reports no remaining check, at which point its memory safety is established entirely at compile time.
Code can demand this level of assurance with [static mode](hbc/static-mode.md).

## About this reference

This book describes the syntax and semantics of the language. It is normative unless a section is marked as
*informative*. The standard library and the compiler's command line interface are described elsewhere.

The reference describes the language as designed. Parts that the compiler does not implement yet are marked with

> **Status:** not implemented yet.

## Overview

```oof
use std.io

@affine struct Node(
    i32 value,
    ?*mut Node next,  // owner of the successor (`*Node` would make it read-only)
    ?&mut Node prev,  // link to the predecessor (non-owning)
)

u8 main() {
    mut head := new Node(1, none, none)
    head.next = some(new Node(2, none, some(&mut *head)))

    // the links form a cycle, the ownership edges do not:
    // head --owns--> second --links--> head
    io::println("%", head.next?!.value)
    0
}   // head and its successor are destroyed together, the internal link is released automatically
```
