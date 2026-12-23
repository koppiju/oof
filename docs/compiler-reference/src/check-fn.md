# `oofc check-fn`

*Since 0.2.9 (preview).*

```text
oofc check-fn <file.oof> <fn> [--json] [--own] [--reaching] [--no-tests] [--budget=<time>] [--allow-effects]
              [--require-proof] [options]
```

`check-fn` answers one question about one function: **what can go wrong in it?** It checks the program like
`oofc check` (and accepts the options of `oofc build` except `-o`), runs the tests of the function, then lists
everything in the function and in the functions it calls that may panic, that the compiler assumes or trusts, that
may not halt, or that waits — each with its place, the chain of calls that reaches it, why the compiler does not
exclude it and how to change that. For everything that may panic, a **search** tells whether it fails (and for which
input), cannot fail, or stays open.

`<fn>` is the path of a function or method as the root module writes it, private items included: `mean`,
`stats::mean`, `Stack::push`. Every overload of the name is checked, and a generic function in each of its
instances.

## Tests

First the tests of the function run: those whose
[systems under test](../../language-reference/book/items/functions.html#systems-under-test) (`@test(sut = ..)`)
cover it — the function itself, its type or its module, as for `oofc test --sut`. With **`--reaching`**, also the
tests whose systems under test reach the function through calls. They are built and run as `oofc test` does it (the
test executable is `<file>.test`), one line per test, with the reason of a failure below it:

```text
tests: 1 ran (`@test(sut = ..)` covers the function)
  test rounds_up ... FAILED
    panic: runtime check S0001 in rounds_up failed: the assumed condition `mean(7, 2) == 4` does not hold
      at stats.oof:28:12
```

**`--no-tests`** skips them. A test that passes shows behaviour for its inputs; it proves nothing, and nothing
below depends on it.

## What it lists

The entries come in six groups:

| Group | Entries |
|---|---|
| **may panic** | the checks that remain after compiling: integer overflow, division, shifts, bounds, the measures of `decreases`, the [memory checks](../../language-reference/book/hbc/runtime-checks.html) of hybrid borrow checking; `x?!` on a `none`, `!!` on an error, a failed `panic`; allocations (which panic when memory is exhausted) and stack checks; the preconditions the calls must meet (proven by the compiler at every call: listed so that nothing is hidden) |
| **is assumed** | `assume` statements, postconditions and loop invariants — proven ones, and those written with `assume`, which are checked at run time |
| **is trusted** | `unsafe` code, calls of foreign functions, calls through function pointers, and the proofs that only the solver gave (`--solver=z3`): they trust z3. (Shared memory declared for foreign code, `@shared`, joins this group with safe FFI; it is not in the language yet.) |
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

## The search

For every entry that may panic, the search gives a verdict:

| Verdict | Meaning |
|---|---|
| `fails for n = 2147483648: panic: integer overflow` | a run of the function with this input panics here |
| `cannot fail: …` | the compiler proved it (the preconditions of calls), the facts of the conditions or z3 show it, or all inputs the preconditions admit ran without failing here |
| `open: …` | neither was shown; the reason says why (the function did not run, not every input ran, a resource such as memory decides it) |

Two engines work together:

- **The solver.** The facts of the [conditions](../../language-reference/book/conditions.html) and z3 look at the
  division, overflow, bounds and measure checks of every function of the call tree — more thoroughly than a build
  does (every function, with a higher resource limit). A model in which a check of the checked function fails gives
  an input that runs first.
- **Runs.** The compiler's MIR interpreter (as in `oofc run --interpret`) calls the function with the inputs its
  preconditions admit: every one if there are at most 65536 of them, otherwise the boundary values and a seeded
  sample. A run that panics makes the entry where it panicked fail — an entry in a callee or in a library function
  is found at the call that reaches it — and its input is shrunk towards the lower bounds, so that it sits next to
  the boundary between the inputs that fail there and those that do not. If every admitted input ran to its end, the
  checks no run failed at cannot fail when the function is called.

Only functions whose parameters are integers, `bool` or `char` run, and only pure ones (no output, no locks, no
global that changes, D213): their runs depend on their inputs alone. **`--allow-effects`** runs a function with side
effects too (its output is discarded), but its runs prove nothing. The runs take at most **`--budget=<time>`**
together (default `5s`; it also bounds the cases of each parameterized test).

An entry that cannot fail but whose check remains gets a **suggestion**: what to write so that the normal build
proves it — the precondition of the hint, an `ensure` instead of an `assume`, a postcondition or a loop invariant.
`check-fn` never removes the check itself.

With **`--require-proof`**, an entry that stays open makes the exit code 3.

## Example

```oof
u32 step(u32 a, u32 b) => a + b

u32 mean(u32 total, u32 count) => total / count

u32 run(u32 n) => mean(step(n, n), n)
```

```text
$ oofc check-fn stats.oof run
tests: 1 ran (`@test(sut = ..)` covers the function)
  test runs_small ... ok

check-fn `run` (stats.oof:8): it reaches 2 other functions of the program
search: 4096 runs of `run` with inputs its preconditions admit; the solver decided 0 checks; 2 fail, 0 cannot fail, 0 open

may panic (2)
  stats.oof:4:27: overflow: an integer overflow is not excluded
    call path: `run` at stats.oof:8:24 → `step`
    why: nothing in `step` bounds the parameters `a` and `b`: `a + b` may overflow `u32` when they are large
    hint: add the preconditions `a <= 2147483647` and `b <= 2147483647` to the parameters `a` and `b` of `step` …
    search: fails for n = 2147483648: panic: integer overflow
  stats.oof:6:35: division: a division by zero (or an overflow) is not excluded
    call path: `run` at stats.oof:8:19 → `mean`
    why: nothing in `mean` excludes 0 for the parameter `count`: `total / count` panics when `count` is 0
    hint: add the precondition `count != 0` to the parameter `count` of `mean` (`u32 count: count != 0`); …
    search: fails for n = 0: panic: division by zero

is assumed: nothing

is trusted: nothing
…
```

## JSON

With **`--json`** the result is one JSON document on standard output:

```json
{
  "tests": {
    "reaching": false,
    "ran": true,
    "results": [{ "name": "runs_small", "passed": true }]
  },
  "functions": [
    {
      "function": "run",
      "location": "stats.oof:8",
      "call_tree": ["run", "step", "mean"],
      "search": { "runs": 4096, "every_input": false, "decided": 0 },
      "entries": [
        {
          "group": "panics",
          "kind": "overflow",
          "function": "step",
          "location": "stats.oof:4:27",
          "what": "an integer overflow is not excluded",
          "why": "nothing in `step` bounds the parameters `a` and `b`: …",
          "hint": "add the preconditions …",
          "call_path": [{ "function": "run", "location": "stats.oof:8:24" }],
          "verdict": { "result": "fails", "input": "n = 2147483648", "message": "panic: integer overflow" }
        }
      ]
    }
  ]
}
```

`group` is one of `panics`, `assumptions`, `trusted`, `halting`, `input` and `waits`; `why` and `hint` are left out
where there is nothing to say. `verdict` is `{"result": "fails", "input": .., "message": ..}`, `{"result": "cannot
fail", "by": ..}` (`by` is `compiler`, `facts`, `solver` or `every input`, the last with the number of `inputs`) or
`{"result": "open", "why": ..}`; `suggestion` comes with an entry that cannot fail but whose check remains;
`search.not_run` says why the function did not run. A test that failed has `"passed": false` and its `failure`, the text `oofc test`
prints; a parameterized test has a `note` such as `"92 cases, every input"`.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | the listing was printed, every test passed and no entry fails |
| 1 | the program has errors, its tests do not build, a test failed, or an entry fails for an input |
| 2 | wrong usage, or `<fn>` names no function with a body |
| 3 | with `--require-proof`: an entry stays open (and nothing failed) |
