# Memory safety: hybrid borrow checking

A program that uses memory after it was freed, or that keeps a pointer to a value that has moved, can crash, compute
wrong results or be taken over by an attacker. Safe oof code cannot do this. It needs no garbage collector and no
lifetime annotations for it.

The mechanism is called *hybrid borrow checking* because it combines a proof by the compiler with checks at run time.
For every operation that could break memory safety, the compiler decides one of three things:

- The operation is **always safe**. It is compiled without any check.
- The operation is **always wrong**. The program is rejected with an error.
- The compiler **cannot tell**. The program checks the operation when it runs, and stops with a
  [panic](../errors.md#panics) before anything unsafe happens. The compiler lists every such check in the
  [instrumentation report](report.md), says why it is needed and how to get rid of it.

So a first version of a program can be written quickly, with some checks left in it. Later, the report shows what to
change until no check remains. Such a program pays nothing for its memory safety at run time, and
[static mode](static-mode.md) makes sure that it stays this way.

Start with the [overview](overview.md), which explains the model with two examples. The other pages describe the rules
one by one:

- [Owners](owners.md): every heap object belongs to exactly one place.
- [Links and views](links-views.md): how other code refers to a value and uses it.
- [Lifetime protection](lifetime.md): why a link never points to a value that is gone.
- [The ownership forest](ownership-forest.md): why no object can own itself.
- [Destruction](destruction.md): how objects that link to each other are destroyed together.
- [Address stability](address-stability.md): why a value does not move while something links to it.
- [Runtime checks](runtime-checks.md): all checks, what they cost and when they are removed.
- [The stack](stack.md): how much stack a program needs, and recursion.
- [The instrumentation report](report.md): how the compiler reports the checks.
- [Assumptions: `assume`](assume.md): how a program states what the compiler cannot prove.
- [Static mode](static-mode.md): how to require that no check remains.
