# The WebAssembly build

The compiler can be built for WebAssembly, so that it runs in a browser. The tour and the playground of the website use this
build. It checks programs and runs them in the [interpreter](interpreter.md); it cannot create executables, because there is no
clang in the browser. This page is for those who want to embed the compiler in the same way.

```console
$ cargo build --release --target wasm32-wasip1 --bin oofc
```

The result is a program for WASI, a system interface for WebAssembly. The website provides that interface with a small
implementation in JavaScript. `oofc run` always uses the interpreter in this build.

## The solver

To prove [conditions](../../language-reference/book/conditions.html#the-solver), the compiler uses the solver z3. It is not
part of the WebAssembly build. Instead, the compiler asks its *host*, the program that runs it, through three functions
that it imports from the module `oof_host`.

All three must be provided, but a host without a solver can simply return 0, which means "no answer". The compiler then
behaves as with [`--solver=none`](options.md#solver).

Texts are passed as an address in the memory of the compiler and a length, in UTF-8. `text` is a query in the language SMT-LIB
2, and `goal` the name of the Boolean constant in it that is to be proven. `rlimit` limits the work of z3 (see
[`--solver-rlimit`](options.md#solver-rlimit)).

### `z3_decide`

```text
z3_decide(text, text_len, goal, goal_len, rlimit) -> i32
```

Whether the goal holds. The answer is 1 if it does (the query together with `(not goal)` is unsatisfiable), 2 if it does not
(the query is unsatisfiable with `goal` and satisfiable with `(not goal)`), and 3 if this is unknown.

### `z3_unsat`

```text
z3_unsat(text, text_len, goal, goal_len, rlimit, assume) -> i32
```

Whether the query is unsatisfiable. If `assume` is 0, the query is taken as it is; with 1, `(not goal)` is added, with 2
`goal`. The answer is 1 if it is unsatisfiable and 2 if this could not be shown.

### `z3_model`

```text
z3_model(text, text_len, goal, goal_len, rlimit, names, names_len, out, cap) -> i32
```

An example in which the goal does not hold: a model of the query with `(not goal)`. `names` lists integer constants,
separated by newlines. Their values are written to `out` as decimal numbers, separated by newlines too, at most `cap`
bytes. The answer is the number of bytes written plus one.

## The language server

`oofc lsp` answers the same messages as in an [editor](editors.md). A browser cannot let it wait for input, however, so
in this build the command returns at once, and the host calls the functions below that the module exports. The website
uses them for the errors and hovers in the tour and the playground. It runs the server in a Web Worker, because a check
of a large program takes a while.

A message is the JSON text of the language server protocol without a header.

| Function | Meaning |
|---|---|
| `oofc_lsp_buffer(length) -> i32` | the address to which the host writes the next message, `length` bytes |
| `oofc_lsp_receive() -> i32` | handles this message; 1, or 0 if it is no message. A request is answered at once. |
| `oofc_lsp_poll() -> i32` | does the next step of checking; after how many milliseconds to call it again (0: there is more to do), or -1 if nothing is left to do until the next message |
| `oofc_lsp_take() -> i32` | takes the messages of the server since the last call; their length in bytes |
| `oofc_lsp_messages() -> i32` | the address of these messages, one per line |

Between two calls of `oofc_lsp_poll`, the host can hand over newer messages. A step for a text that has changed since is
left out.

If the host has not loaded the solver, it should say so with the setting `"solverAvailable": false`. What only the
solver can decide is then shown as a hint with the code `undecided`, not as an error. With `true`, sent later as a
change of the settings, the program is checked again.

With the setting `"referenceLinks": true`, a hover about a keyword or an attribute links the section of the reference
that explains it, as `oof-docs:` followed by the page, for example
`oof-docs:language-reference/concurrency.html#lock-blocks`. The host replaces this by the address of the books that it
shows.

## The same results as the native compiler

What z3 can prove depends on its version and on how it is called. For the same results as those of `oofc`, the z3 of the host
must

- have the version in the file `compiler/src/passes/07_hbc/conditions/solver/z3-version.txt`, and
- handle each query as `oofc` does: in a new context, with the same parameters and the same calls in the same order. The
  file `z3wrap.c` in the same directory does this and can be compiled into the host.

`oofc` itself uses the z3 that is installed on the system. With the cargo feature `bundled-z3`, a z3 of another version is
built into it; its answers can differ for conditions that are difficult to prove.
