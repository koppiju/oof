# End-to-end test programs

Each `.oof` file is compiled and run by `tests/programs.rs`. Directives in comments at the top of a file:

| Directive | Meaning |
|---|---|
| `//@ run` | compile and run; stdout must equal the `.stdout` file next to the program, exit status 0 |
| `//@ exit: N` | expected exit status (default 0) |
| `//@ panic: TEXT` | the program must abort, and stderr must contain TEXT; if there is a `.stdout` file next to the program, stdout up to the panic must equal it |
| `//@ stderr: TEXT` | stderr must contain TEXT (several directives: each one), e.g. a line of an error trace |
| `//@ compile-fail: TEXT` | compilation must fail with a diagnostic containing TEXT |
| `//@ stdin: TEXT` | the standard input of the program, with the escapes `\n`, `\r` and `\\` (several directives are concatenated); empty by default |
| `//@ warning: TEXT` | compilation must report a warning containing TEXT; every warning must be expected by such a directive (the programs are free of warnings otherwise) |
| `//@ report: TEXT` | the text instrumentation report (`--report`) must contain TEXT |
| `//@ report-header: TEXT` | the report must contain TEXT if the metadata of roots is kept in headers (`--metadata=header`) |
| `//@ report-all: TEXT` | the text report with the operations the program writes itself (`--report=all`: `lock` blocks, `assume`) must contain TEXT |
| `//@ hbc: full` | compile with full instrumentation (no static elimination); used for programs whose violation the optimizing analysis would reject at compile time |
| `//@ no-atomic-locks` | compile with `--no-atomic-locks` (contended `lock` blocks that are one access to a one-word global keep their lock instead of becoming atomic accesses) |
| `//@ hbc: optimized` | compile with optimized instrumentation only, without the differential run below; used for programs whose fully instrumented build would be too slow at the size they need (e.g. destroying structures millions of nodes deep) |
| `//@ metadata: table` | skip the program in the run with the metadata in headers (`--metadata=header`); used for programs that make a link from the address of an object without having converted a link to it to a raw pointer, which headers cannot count |
| `//@ system: unix` | skip the program on Windows; used for programs that themselves use what only Unix systems have, such as `/dev/fd` or `ualarm` |
| `//@ system: windows` | run the program only on Windows; used for what differs there, such as paths with a drive |

Every program is built with `--runtime-asserts`: the count updates that skip the lookup in the table (typed count
updates, `hbc::start_roots`) check that they update the first byte of a live start root.

Programs without `//@ hbc: full` are compiled twice — with optimized hybrid borrow checking (default) and with full
instrumentation — and both executables must behave identically (stdout, exit status, panic text). Programs whose
violation the optimized analysis refutes at compile time keep `//@ hbc: full` (so the runtime check is exercised) and
have a `*_refuted.oof` twin with `//@ compile-fail`. The report of `dlist.oof` is snapshot-tested in `tests/report.rs`
(`tests/snapshots/dlist.report`, regenerate with `UPDATE_SNAPSHOTS=1`).

The concurrent programs (`//@ run` programs that start contexts or use `sync` storage) are additionally built with ThreadSanitizer
(`OOFC_CFLAGS=-fsanitize=thread`) in both modes and must run without race reports (test
`concurrent_programs_are_race_free`, skipped if the C compiler cannot build with ThreadSanitizer). The routine,
broader ThreadSanitizer run builds every program that starts threads or takes locks with clang; it is ignored by
`cargo test` (see the compiler reference, *Testing the compiler*):
`cargo test --release --test programs -- --ignored tsan`.
The programs that manage raw memory (`//@ run` programs calling `malloc` or using `cix.mem`) are built with AddressSanitizer
(`OOFC_CFLAGS=-fsanitize=address`) in both modes and must run without reports (test
`raw_memory_programs_are_asan_clean`). The programs in `tests/sanitizers` contain an error that each sanitizer must report, which
shows that the sanitizers check the generated code. `sizeof_layouts.oof` fills blocks of exactly `sizeof(T)` bytes for many types.
