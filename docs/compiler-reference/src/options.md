# Options

Options of `oofc build`, `oofc check` and `oofc test`; they may appear before or after the file. Each option is
written as one argument (`--report=json`, not `--report json`), except `-o <output>`, `--dep <name>=<dir>`,
`--link-lib <name>` and `--link-search <dir>` (which have the forms with `=` as well).

| Option | Commands | Effect | Default |
|---|---|---|---|
| `-o <output>` | build | path of the executable | root file without extension |
| `--budget=<time>` | test | *since 0.2.7 (preview)*: the time the cases of each parameterized test may take together (`10s`, `500ms`) | `10s` |
| `--sut <path>`, `--sut=<path>` | test | *since 0.2.7 (preview)*: run only the tests whose [systems under test](../../language-reference/book/items/functions.html#systems-under-test) cover the item or module at the path (`oofc test main.oof --sut stack::push`) | every test |
| `--case <case>`, `--case=<case>` | test | *since 0.2.7 (preview)*: run only this case of the [parameterized test](../../language-reference/book/items/functions.html#parameterized-tests) named before it (`oofc test main.oof fib_grows --case n=93`), with its output; see [`oofc test`](commands.md#oofc-test) | every case |
| `--dep <name>=<dir>`, `--dep=<name>=<dir>` | build, check, test | *preview (D237)*: the program depends on the library in `<dir>` (the directory holding its `poof.toml` and `src/lib.oof`) under the name `<name>`: `use dep.<name>` names its root module ([dependencies](../../language-reference/book/items/modules.html#dependencies)). `--dep <package>/<name>=<dir>` declares a dependency of the dependency `<package>` instead (each package may use only those it declares). Repeat it once per dependency; `poof` passes them from `poof.toml` and `poof.lock` | none |
| `--link-lib <name>`, `--link-lib=<name>` | build, test | *preview (D247)*: link the native (C) library `<name>` into the executable, as the C compiler's `-l<name>` (`ssl` for `libssl.so`), after the program's objects; with both [backends](#backends). The program declares the library's functions in [`extern` blocks](../../language-reference/book/items/extern.html). Repeat it once per library; `poof` passes those of the `[native]` tables of the project and its dependencies. A library the linker does not find is an error that names the library, who asks for it and the system package that usually provides it | only the C library (and `libm`) |
| `--link-search <dir>`, `--link-search=<dir>` | build, test | *preview (D247)*: search `<dir>` for the native libraries (`-L<dir>`); the executable also looks there for shared libraries when it starts (its run path), so a library outside the system's directories needs no `LD_LIBRARY_PATH` | the system's library directories |
| <a id="report"></a>`--report`, `--report=text` | build, check | print the instrumentation report in readable form | no report |
| `--report=json` | build, check | print the instrumentation report as JSON | no report |
| `--report=all` | build, check | *since 0.0.7*: the text report including the operations the program writes explicitly (acquiring and releasing the locks and views of `lock` blocks and of match arms with in-place bindings, D141; the checks of `assume` statements and the bookkeeping only they read, D157), which are not listed or counted otherwise | no report |
| `--report=waits`, `--report=panics`, `--report=allocs` | build, check | *since 0.0.13 (preview)*: instead of the instrumentation report, the sites of the program that may wait, panic or allocate, one line each with the function and the reason (what the [capability attributes](../../language-reference/book/items/capabilities.html) `@nowait`, `@nopanic`, `@noalloc` forbid, D170). *Since 0.2.2 (preview)*, `--report=panics` also runs pure functions with integer parameters for the inputs their preconditions admit and shows an input that panics under its site ([test runs of preconditions](../../language-reference/book/items/capabilities.html#test-runs-of-preconditions)) | no report |
| `--report=termination` | build, check | *since 0.2.8, preview*: what is not proven to halt ([termination](../../language-reference/book/items/capabilities.html#termination-halts-and-diverges)). In the pretty style, the advice on the functions of the program as the editor shows it; with `--diagnostics=plain`, one entry per site of the whole program (the library included) with why it is not proven and how to prove it. Then the counts: functions, loops and recursions proven, by rule | no report |
| `--report=termination-json` | build, check | *since 0.2.8, preview*: the termination report as JSON: the functions with their status and declaration, every site of the whole program with a stable `kind`, why and how to prove it, the calls that pass a missing proof on, and the counts | no report |
| `--hbc=optimized` (`--hbc=opt`) | build, check | run the static analyses of hybrid borrow checking and remove every check they prove unnecessary | ✓ |
| `--hbc=full` | build, check | keep every dynamic check (no static elimination); for measuring what the analyses save | |
| `--halts=all`, `--halts=advice`, `--halts=off` | build, check | *since 0.2.8, preview*: what happens where a function is not proven to halt. `advice`: a note in the editor and an entry of `--report=termination`. `all`: an error in every function of the program itself that is not declared `@diverges` (or runs forever by its type `never`), and each of its foreign functions must say `@halts` or `@diverges`. `off`: nothing. Functions declared `@halts` are checked in every mode | `advice` |
| `--strict` | build, check | strict mode for the whole program (*since 0.0.6*): every remaining runtime check the compiler would insert is an error, except bounds checks; the checks of `assume` statements are allowed | off |
| `--static` | build, check | static mode for the whole program: every remaining runtime check is an error, except bounds checks; *since 0.0.6* the checks of `assume` statements too | off |
| `--static=<categories>` | build, check | as `--static`, and the remaining checks of the named [categories](../../language-reference/book/hbc/static-mode.html#categories) are errors too: `bounds` (bounds checks, `B`), `arith` (*since 0.0.9-preview*: the [arithmetic checks](../../language-reference/book/hbc/report.html#arithmetic-checks) `V`, `Z`, each with the advice of its report entry), `stack` (*since 0.0.12 (preview)*: as `--static-stack`); a comma-separated list such as `--static=bounds,arith`, or `--static=all` for every category (D-2026-12-17e). Several `--static` flags add up; `--strict` takes no categories | off |
| `--no-arith-report` | build, check | *since 0.0.9-preview (D-2026-12-17a)*: the report leaves out the [arithmetic checks](../../language-reference/book/hbc/report.html#arithmetic-checks) (`V`, `Z`), in its entries and in its summary | arithmetic checks listed |
| `--static-stack` | build, check | *since 0.0.12 (preview)*: short for `--static=stack`: static mode, and the stack use of the program must be proven ([the stack](../../language-reference/book/hbc/stack.html)): every stack check (`P`) is an error, and `build` fails if the generated code of an entry point has no stack bound (or the C compiler reports no frame sizes: only GCC 10 or later does) | off |
| `--no-count-fusion` | build, check | keep the link counting that is undone before any check can read it (language reference: `hbc/runtime-checks.md`, "Count fusion"). For measuring what fusion removes and for narrowing down a problem; the program behaves the same with and without it | off: counts are fused |
| `--no-pins` | build, check | apply every link-count update where it happens instead of netting the updates of one root across a chain of calls that receive the same link (language reference: `hbc/runtime-checks.md`, "Pinned windows"). Only with `--metadata=table`; the program behaves the same with and without | off: windows are used |
| `--no-thread-locals` | build, check | *preview*: judge the checks on storage owned by `@tls` globals without following the globals through the program (language reference: `hbc/lifetime.md`, "Thread-local globals"). For measuring what that proves; the program behaves the same with and without | off: thread-local globals are followed |
| `--no-untaken-counts` | build, check | *preview*: keep the lifetime and relocation checks that read link counts no remaining operation of the program adds to (they are proven after link counts were erased and fused). For measuring what that proves; the program behaves the same with and without | off: such checks are proven |
| `--no-unread-counts` | build, check | *preview*: keep the releases of the links whose counts no remaining check reads and whose retains are all removed (language reference: `hbc/runtime-checks.md`, "Count fusion"). For measuring what leaving them out saves; the program behaves the same with and without | off: such releases are left out |
| `--no-object-invariants` | build, check | *preview*: do not infer invariants over the optional fields of objects (language reference: `hbc/runtime-checks.md`, "Object invariants"), so the lifetime checks they prove stay. For measuring what the inference proves; the program behaves the same with and without | off: invariants are inferred |
| `--no-start-roots` | build, check | *preview*: register every heap object that has metadata in the table, also the objects whose link count is found from the address of the link alone (language reference: `hbc/runtime-checks.md`, "Which roots have metadata"). For measuring what the registration costs; the program behaves the same with and without it | off: such objects are not registered |
| `--runtime-asserts` | build | *preview*: build the runtime with its internal assertions: every link-count update that the compiler emits without looking the address up in the table (the target type's objects are only ever linked as a whole) checks that the address is the first byte of a live object of that kind, and stops the program if not. For testing the compiler; costs a few instructions per update | off |
| `--no-empty-slots` | build, check | *preview*: end what is known about `none` optionals at every write through a link and at every call, instead of only at those that may reach the optional by type (language reference: `hbc/assume.md`, "Facts from predicates"). For measuring what the type rule and the field-write summaries prove; the program behaves the same with and without it | off: the facts outlive writes and calls that cannot reach them |
| `--solver=z3` | build, check, test | *since 0.2.6 (preview, D216)*: the conditions the compiler's facts neither prove nor refute go to the SMT solver z3, which decides them with the exact semantics of the machine integers ([the solver](../../language-reference/book/conditions.html#the-solver)); the report lists what it proves | ✓ |
| `--solver=none` | build, check, test | no solver: such conditions are not known to hold (an error) | |
| `--solver-rlimit=<n>` | build, check, test | *since 0.2.6 (preview)*: z3's resource limit for each check of a condition, in z3's own steps. Deterministic: a verdict never depends on the load of the machine; a condition whose check runs out of steps is not known to hold | 1000000 |
| `--mirror-tier=walk` | build, check | ownership checks follow back links that an owner field of their target mirrors (`prev` of `next`, `parent` of `left`) instead of reading stored ownership parents (language reference: `hbc/runtime-checks.md`, "Mirrored links"). Only with `--metadata=table` and `--ownership-repr=parent`; the program behaves the same with and without it | ✓ |
| `--mirror-tier=off` | build, check | ownership checks read the stored ownership parents only | |
| `--error-traces` | build | *preview (D227)*: every site where an error leaves a function (`oof::E`, `oof e`, `f()!`) records itself in the [error trace](../../language-reference/book/errors.html#error-traces) of its thread; panics with an error print the trace, and `e.trace()` reads it in a `catch` block. Recording happens only on the error path and allocates nothing | ✓ ([`poof`](../../poof-reference/book/modes.html): in the `dev` mode) |
| `--no-error-traces` | build | record no error traces: no code is generated for them and no table of their sites is emitted (what `poof`'s `release` mode does). A panic with an error then notes that the build records no trace | |
| `--no-cycle-checks` | build, check | remove the ownership cycle checks (`O`) and the bookkeeping only they need. Ownership cycles are then not detected: objects in a cycle are never destroyed (a leak, and their destructors never run). The report and its summary state how many checks were disabled | off: cycle checks are on |
| `--no-atomic-locks` | build, check | *preview (D186)*: contended `lock` blocks on a one-word `sync` global that consist of one access keep their lock instead of becoming atomic accesses ([locks that cost nothing](../../language-reference/book/concurrency.html#locks-that-cost-nothing)); an escape hatch, to be removed in the next version | off: such blocks are atomic accesses |
| `--ownership-repr=parent` | build, check | each object stores its ownership parent: moving an owner is O(1), an ownership check walks the parents of the destination (the default up to 0.0.9) | |
| `--ownership-repr=label` | build, check | each object stores the root of its ownership tree: a check is one comparison, moving an owner relabels the moved subtree (for experiments) | |
| `--ownership-repr=descent` | build, check | *since 0.0.6*: nothing is stored; an ownership check visits the objects the moved value owns, and the ownership bookkeeping disappears (also from the report). *Preview (D191):* the default | ✓ |
| `--ownership-repr=interleaved` | build, check | *since 0.0.6*: ownership parents, and a check runs the parent walk and the descent in turn | |
| `--metadata=table` | build, check | *preview (D191)*: the metadata of hybrid borrow checking (link counts, access states, ownership parents) is kept in a table of the runtime, indexed by address; objects have the layout of their types and links are single pointers ([Runtime checks](../../language-reference/book/hbc/runtime-checks.html#where-the-metadata-lives)) | ✓ |
| `--metadata=header` | build, check | the metadata is kept in a header in front of every heap object that needs it, and counted links are two words (as in all released versions); for comparison | |
| `-g`, `--debug-info` | build, test | *preview (D245)*: build for a [debugger](debugging.md): debug information (line table, variables, oof types) and no optimization (`-O0`, unless `OOFC_CFLAGS` asks for more). Uses the LLVM backend; with `--backend=c` it is an error. The program and its report are the same as without | off |
| `--backend=c` | build, test | generate C and compile it with `$CC` ([Backends](#backends)) | ✓ (without `-g`) |
| `--backend=llvm` | build, test | *preview (D72)*: generate LLVM IR for the functions and compile it with clang, together with the C parts the C backend generates ([Backends](#backends)) | with `-g` |
| `--diagnostics=pretty` | build, check | errors, warnings and the text report with source excerpts | ✓ |
| `--diagnostics=plain` | build, check | one line per location (`file:line:col: error: message`), stable for scripts | |
| `--color=auto` | build, check | colours if the output is a terminal and `NO_COLOR` is not set | ✓ |
| `--color=always`, `--color=never` | build, check | colours always or never | |
| `--warnings=error` | build, check | *since 0.0.12 (preview)*: a program with [warnings](warnings.md) fails (exit code 1) after they are printed; no executable is written | off |
| `--warnings=warn` | build, check | warnings are printed and the build goes on | ✓ |
| `--time-passes` | build, check | *preview*: after the build, print to stderr the wall time of every pass and of its parts (loading and parsing per library layer, type checking, monomorphization, MIR construction, each analysis of hybrid borrow checking, C code generation, each C compiler run with its flags, linking), with sizes such as the number of analysed functions and of generated C lines; repeated parts are merged into one line (`parse std (x8)`). The environment variable `OOFC_TIME_PASSES` (any value) does the same, also for `poof` | off |

## Backends

*Preview (D72).* `oofc build` translates the program into an executable with one of two code generators; both
insert the same runtime checks, with the same sites and messages, so the instrumentation report and the behaviour
of a program do not depend on the choice.

- **C** (`--backend=c`, the default): the whole program becomes C code, which `$CC` compiles together with the runtime
  `oofrt` (see `CC`, `OOFC_C_UNITS` and `OOFC_CFLAGS` in [Environment variables](environment.md)).
- **LLVM** (`--backend=llvm`): the functions become textual LLVM IR, which clang compiles (`OOFC_CLANG`). What is
  not the code of a function — type definitions, the per-type code of destruction and of the ownership checks,
  global data, `main` — is still generated as C and compiled by `$CC`, and the runtime stays C. clang links the
  runtime's small functions into the IR before optimizing it, so they inline as with the C backend. The stack bounds
  are computed from clang's frame sizes (`-fstack-usage`) and the calls in the optimized IR, together with those of
  the C parts. A large program's IR is split into modules that clang compiles at the same time, as the C backend
  splits its C code (`OOFC_C_UNITS`). A program with a construct the LLVM backend does not translate yet fails to
  build with the error ``not yet supported by the LLVM backend: <construct> (in `<function>`)``; it builds with
  `--backend=c`. The build directory `<out>.c.d/` holds the IR (`oof_program.ll`, `oof_program.<k>.ll`; optimized:
  `oof_program.opt.ll`, ...) and the C bridge between the IR and the C parts (`oof_bridge.c`).

The test suite runs every program with both backends.

## The instrumentation report

The report lists every runtime check the compiler inserted (*since 0.0.9-preview* also the integer operations that
may panic, `V` and `Z`), with its site, the reason it could not be proven
statically and a hint how to make it static. Its contents, categories and the JSON schema are described in the
language reference ([The instrumentation report](../../language-reference/book/hbc/report.html)); static mode is described in
[Static mode](../../language-reference/book/hbc/static-mode.html). `@static` (or `@strict`) on a function or module enables static
(or strict) mode locally, `--static` (or `--strict`) for the whole program; `@static(all)` and `--static=all` add every
category of further checks.
