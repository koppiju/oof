# `sal`: the system abstraction layer

`sal` is the small interface through which the library reaches the operating system. Each of its functions does roughly
what one system call does: no buffering, no second attempt, no formatting. Programs normally use the modules of `std`,
which are built on it. Low-level code may call `sal` directly:

```oof
use sal.console

u8 main() {
    // the number of bytes that were written
    written := console::write_out("hello\n") catch 0
    if written == 6 { 0 } else { 1 }
}
```

```text
hello
```

All modules follow the same conventions:

- **Buffers are slices.** Functions that read or fill a buffer exist for text (`[]char`) and for binary data (`[]u8`).
- **Failures are errors.** Each module has a small enum of its own (`FsErr`, `ConsoleErr`, …). Error codes of the system
  that have no meaning on other systems become `Other`.
- **Handles close themselves.** Files, directories and sockets are [affine](../items/structs.md#affine-structs): they
  are closed where they are destroyed, and a failure is ignored. `try_close` reports it.
- **Unsafe where necessary.** Functions that cannot be made safe on this level, such as those of `sal.heap`, are
  `unsafe`.
- **No runtime checks.** All functions are proven, so using `sal` adds nothing to the
  [instrumentation report](../hbc/report.md).

## Modules

| Module | Contents |
|---|---|
| `sal.console` | standard input and output, the terminal |
| `sal.fs` | files and directories |
| `sal.env` | command line arguments and environment variables |
| `sal.process` | starting other programs |
| `sal.time`, `sal.random` | clocks, random bytes |
| `sal.net` | sockets and name resolution |
| `sal.heap` | allocating memory |
| `sal.thread`, `sal.sync` | threads, waiting and waking |
| `sal.rt` | ending the program, the output of panics |

Their functions are listed in the [standard library reference](../../../stdlib-reference/book/sal.html).

## The interface and its ports

*The rest of this page is for those who bring oof to a new system.*

A *port* implements `sal` for one kind of system. What it must offer is fixed by the *reference modules* in
`liboof/sal/api/`. They contain declarations only: functions without bodies, and types without fields
(`pub struct Dir`), whose fields each port chooses. A `struct` without a field list is an error everywhere else.

When a program uses a module of `sal`, the compiler compares the port's module with its reference module. It must
declare exactly the same public items, with the same signatures and attributes. A difference is an error at the port's
module:

```console
error: `open` differs from the SAL interface of `sal.fs`
  = note: the interface declares: pub File open([]char path, OpenFlags flags) !FsErr
```

Additional public items are errors as well. So code that is written for the interface works with every port. Modules of
a port that have no reference module, such as `sal.sys` of `posix`, are internal to the port.

## The port `posix`

The port for Linux, macOS and other Unix systems is written in oof on top of the C library
(`liboof/sal/ports/posix/`).

Some things differ between these systems, such as the place of `errno`, the values of constants and the layout of
structures. For these, the port calls small helper functions in C (`sal_posix.c`), which are compiled only into
programs that use them. The helpers are declared [`@noescape`](../items/extern.md#noescape): they use the buffers that
they get only during the call. This allows the compiler to prove the port's code.

**What the runtime needs.** The language runtime reaches the system through the port, too. It allocates memory, writes
the messages of panics, starts threads, waits for locks and asks for the limits of the current thread's
[stack](../hbc/stack.md#stack-checks). A thread is started with the stack size that its task needs (its
[bound](../hbc/stack.md#bounds)), and the port adds what the system needs on top.

These functions are named `oofport_…`. They are declared in `oofrt_port.h`, together with the storage class of
thread-local variables (`OOFPORT_TLS`), and implemented in `oofrt_port_posix.c`. No other part of the runtime or of the
generated code uses the thread functions of the system. A port for a new system therefore supplies its own C file, as
Windows does with `oofrt_port_windows.c`. The modules `sal.heap`, `sal.rt`, `sal.thread` and `sal.sync` call the same functions.
