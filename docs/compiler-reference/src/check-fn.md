# `oofc check-fn`

`oofc check-fn` answers one question about one function: **what can go wrong in it?** It runs the tests of the function,
lists every place where it may panic, wait or never end, and searches for inputs that make it fail.

```text
oofc check-fn <file.oof> <function> [--json] [--own] [--reaching] [--no-tests] [--budget=<time>]
              [--allow-effects] [--require-proof] [options]
```

Take this program in the file `stats.oof`:

```oof
use std.io

u32 mean(u32 total, u32 count) => total / count

u32 mean_of_pair(u32 a, u32 b) => mean(a + b, 2)

@test(sut = mean)
u0 mean_of_four() {
    assume mean(12, 4) == 3
}

u8 main() {
    io::println(mean_of_pair(1, 3))
    0
}
```

```text
2
```

The function `mean` passes its test, but `check-fn` finds an input with which it fails:

```console
$ oofc check-fn stats.oof mean
tests: 1 ran (`@test(sut = ..)` covers the function)
  test mean_of_four ... ok

check-fn `mean` (stats.oof:3): it reaches no other function of the program
search: 4097 runs of `mean` with inputs its preconditions admit; the solver decided 1 check; 1 fail, 0 cannot fail, 0 open

may panic (1)
  stats.oof:3:35: division: a division by zero (or an overflow) is not excluded
    why: nothing in `mean` excludes 0 for the parameter `count`: `total / count` panics when `count` is 0
    hint: add the precondition `count != 0` to the parameter `count` of `mean` (`u32 count: count != 0`); …
    search: fails for total = 0, count = 0: panic: division by zero

is assumed: nothing
…
```

A *precondition* is a condition that a caller must meet, such as `count != 0`; see
[conditions](../../language-reference/book/conditions.html).

The function is named as in the main file, also if it is private: `mean`, `stats::mean`, `Stack::push`. If there are
several functions with the name, all are checked, and a generic function is checked for each type it is used with.

`check-fn` only reports. The runtime checks of the program stay as they are until you change the source, for example
as the hint says.

## What it lists

| Group | Contents |
|---|---|
| **may panic** | arithmetic that may overflow or divide by zero, indexing, `!!` and `?!`, allocating memory, and the other [runtime checks](../../language-reference/book/hbc/runtime-checks.html); also the preconditions of the functions it calls, even if the compiler has proven them |
| **is assumed** | `assume` statements, postconditions and loop invariants |
| **is trusted** | code the compiler does not check: `unsafe` code, C functions, calls through function pointers; also what only the [solver](../../language-reference/book/conditions.html#the-solver) z3 has proven |
| **may not halt** | loops and recursions for which the compiler cannot prove that they [end](../../language-reference/book/items/capabilities.html#termination-halts-and-diverges) |
| **waits for input** | calls of functions that wait for input |
| **waits for other threads** | `lock` blocks, starting and joining threads |

Each entry shows the place, the reason (`why`), and a `hint` how to change the code. The functions that the checked
function calls are included; the *call path* then says how the place is reached:

```console
$ oofc check-fn stats.oof mean_of_pair
…
  stats.oof:3:35: division: a division by zero (or an overflow) is not excluded
    call path: `mean_of_pair` at stats.oof:5:35 → `mean`
…
```

Functions of the standard library are not entered. A call of one is listed if it may panic or wait.

## The search

For each place that may panic, the search tries to find out whether that can really happen:

| Result | Meaning |
|---|---|
| `fails for n = 0: panic: …` | called with this input, the function panics here |
| `cannot fail: …` | this never happens, for example because every possible input was tried |
| `open: …` | neither could be shown, for the reason given |

It works in two ways:

- **Proving.** The compiler and the solver z3 examine the arithmetic and the indexing in all functions involved, with
  more effort than for a build.
- **Trying.** The [interpreter](interpreter.md) calls the function with inputs that meet its preconditions: with all of
  them if there are at most 65536, otherwise with values at the limits and a random selection, which is the same in every
  run. When it finds an input that fails, it looks for the smallest one.

A function can be tried if its parameters are integers, `u1` or `char`, and if it has no side effects, such as printing.

If a place cannot fail but the program checks it anyway, a `suggestion` says what to write so that the compiler can prove
it. The next build then leaves out the check.

## Options

The [options](options.md) of `oofc check` are accepted as well, except for those about the report: `check-fn` prints its own list.

### `--own`

Lists only the function itself. Each function it calls is a single entry: ``calls `mean`, which may panic``.

### `--no-tests`

Does not run the tests. Cannot be combined with `--reaching`.

### `--reaching`

Also runs the tests of other functions that call this one. Without it, only the tests run that name the function, its type
or its module as their [system under test](../../language-reference/book/items/functions.html#systems-under-test).

### `--budget=<time>` {#budget}

How long the search may try inputs, and how long the cases of each test may take: `--budget=30s`. The default is `5s`.

### `--allow-effects`

Also tries functions with side effects. What they print is not shown. Such runs can find a failure, but never show that
there is none.

### `--require-proof`

Exits with code 3 if an entry stays `open`. Use this in scripts to insist on a clear answer.

### `--json`

Prints the result as JSON:

```json
{
  "tests": {
    "reaching": false,
    "ran": true,
    "results": [{ "name": "mean_of_four", "passed": true }]
  },
  "functions": [
    {
      "function": "mean",
      "location": "stats.oof:3",
      "call_tree": ["mean"],
      "search": { "runs": 4097, "every_input": false, "decided": 1 },
      "entries": [
        {
          "group": "panics",
          "kind": "division",
          "function": "mean",
          "location": "stats.oof:3:35",
          "what": "a division by zero (or an overflow) is not excluded",
          "why": "nothing in `mean` excludes 0 for the parameter `count`: …",
          "hint": "add the precondition `count != 0` …",
          "call_path": [],
          "verdict": { "result": "fails", "input": "total = 0, count = 0", "message": "panic: division by zero" }
        }
      ]
    }
  ]
}
```

- `group` is `panics`, `assumptions`, `trusted`, `halting`, `input` or `waits`. `why` and `hint` can be missing.
- `verdict.result` is `fails`, `cannot fail` or `open`. With `cannot fail`, `by` says how this was shown: `compiler`,
  `facts`, `solver` or `every input` (then `inputs` is their number). With `open`, `why` gives the reason.
- `suggestion` is present if an entry cannot fail but is still checked.
- `search.not_run` says why the function was not tried.
- A test that failed has `"passed": false` and its output in `failure`. A test with parameters has a `note` with the number
  of its cases.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | all tests passed, and nothing was found that fails |
| 1 | the program has errors, a test failed, or an input was found with which the function fails |
| 2 | the command line is wrong, or the function does not exist |
| 3 | with `--require-proof`: an entry stays open |
