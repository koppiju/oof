# Memory safety: hybrid borrow checking

oof guarantees memory safety without a garbage collector and without lifetime annotations. Its mechanism, *hybrid
borrow checking*, combines a static analysis with runtime checks:

- what the compiler can **prove** safe is compiled without any check,
- what it can **refute** — an operation that is unsafe on every execution — is a compile error,
- everything else is **checked at run time**, and every such check is listed in the
  [instrumentation report](report.md).

A program whose report is empty is memory safe by static proof alone and pays nothing at run time for its safety
(except for checks the programmer wrote, like `!!` and `?!`). Code can require this with [static mode](static-mode.md).

This chapter defines the rules. Its sections:

- [Overview](overview.md) — the model in one page, with an example.
- [Owners](owners.md) — unique ownership of heap objects.
- [Links and views](links-views.md) — non-owning references and access to their targets.
- [Lifetime protection](lifetime.md) — why links never dangle.
- [The ownership forest](ownership-forest.md) — why ownership never forms cycles.
- [Destruction](destruction.md) — how groups of objects that link to each other are destroyed.
- [Address stability](address-stability.md) — why storage never moves under a link.
- [Runtime checks](runtime-checks.md) — the complete list of runtime checks and their cost.
- [The instrumentation report](report.md) — how the compiler reports them.
- [Static mode](static-mode.md) — how to require their absence.
