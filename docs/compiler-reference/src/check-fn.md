# `oofc check-fn`

*Since 0.2.9 (preview).*

```text
oofc check-fn <file.oof> <fn> [--json] [--own] [options]
```

`check-fn` answers one question about one function: **what can go wrong in it?** It checks the program like
`oofc check` (and accepts its options), then lists everything in the function and in the functions it calls that may
panic, that the compiler assumes or trusts, that may not halt, or that waits — each with its place, the chain of
calls that reaches it, why the compiler does not exclude it and how to change that.

`<fn>` is the path of a function or method as the root module writes it, private items included: `mean`,
`stats::mean`, `Stack::push`. Every overload of the name is checked, and a generic function in each of its
instances.

## What it lists

The entries come in six groups:

| Group | Entries |
|---|---|
| **may panic** | the checks that remain after compiling: integer overflow, division, shifts, bounds, the measures of `decreases`, the [memory checks](../../language-reference/book/hbc/runtime-checks.html) of hybrid borrow checking; `x?!` on a `none`, `!!` on an error, a failed `panic`; allocations (which panic when memory is exhausted) and stack checks; the preconditions the calls must meet (proven by the compiler at every call: listed so that nothing is hidden) |
| **is assumed** | `assume` statements, postconditions and loop invariants — proven ones, and those written with `assume`, which are checked at run time |
| **is trusted** | `unsafe` code, calls of foreign functions, calls through function pointers, and the proofs that only the solver gave (`--solver=z3`): they trust z3 |
| **may not halt** | loops and recursions the [termination inference](../../language-reference/book/items/capabilities.html#termination) does not prove, and calls of functions that are not proven to halt |
| **waits for input** | calls of functions declared `@halts(input)` |
| **waits for other threads** | contended `lock` blocks, joins of tasks, task starts |

Each entry gives its place (`file:line:col`), its kind (`overflow`, `bounds`, `memory check`, `assume`, `unsafe`,
…), what happens, and where it can: the **call path** from the checked function (``call path: `run` at
stats.oof:8:24 → `step` ``), **why** the compiler does not exclude it, and a **hint**.

By default the listing covers the **whole call tree** of the function within the program. Functions of the
standard library are not entered: a call of one is an entry of its own if the library function may panic or wait.
With **`--own`**, only the function's own body is listed, and every call is listed by what the callee may do
(``calls `mean`, which may panic``).

`check-fn` reads what the normal run of the compiler found and removes nothing: only a normal compiler run proves
code safe and removes its checks. Its hints are changes to the source after which a normal run proves more.

## Example

```oof
u32 step(u32 a, u32 b) => a + b

u32 mean(u32 total, u32 count) => total / count

u32 run(u32 n) => mean(step(n, n), n)
```

```text
$ oofc check-fn stats.oof run
check-fn `run` (stats.oof:8): it reaches 2 other functions of the program

may panic (2)
  stats.oof:4:27: overflow: an integer overflow is not excluded
    call path: `run` at stats.oof:8:24 → `step`
    why: nothing in `step` bounds the parameters `a` and `b`: `a + b` may overflow `u32` when they are large
    hint: add the preconditions `a <= 2147483647` and `b <= 2147483647` to the parameters `a` and `b` of `step` …
  stats.oof:6:35: division: a division by zero (or an overflow) is not excluded
    call path: `run` at stats.oof:8:19 → `mean`
    why: nothing in `mean` excludes 0 for the parameter `count`: `total / count` panics when `count` is 0
    hint: add the precondition `count != 0` to the parameter `count` of `mean` (`u32 count: count != 0`); …

is assumed: nothing

is trusted: nothing
…
```

## JSON

With **`--json`** the result is one JSON document on standard output:

```json
{
  "functions": [
    {
      "function": "run",
      "location": "stats.oof:8",
      "call_tree": ["run", "step", "mean"],
      "entries": [
        {
          "group": "panics",
          "kind": "overflow",
          "function": "step",
          "location": "stats.oof:4:27",
          "what": "an integer overflow is not excluded",
          "why": "nothing in `step` bounds the parameters `a` and `b`: …",
          "hint": "add the preconditions …",
          "call_path": [{ "function": "run", "location": "stats.oof:8:24" }]
        }
      ]
    }
  ]
}
```

`group` is one of `panics`, `assumptions`, `trusted`, `halting`, `input` and `waits`; `why` and `hint` are left out
where there is nothing to say.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | the listing was printed |
| 1 | the program has errors |
| 2 | wrong usage, or `<fn>` names no function with a body |
