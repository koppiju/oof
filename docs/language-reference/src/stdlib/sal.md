# `sal`: the system abstraction layer

> **Preview** (*since 0.0.8*): the port `posix` (Linux, macOS and other Unix systems).

`sal` is the small interface through which the library reaches the operating system. Each of its functions is
roughly one system call: no buffering, no retries, no formatting. Programs normally use the `std` modules built on
it; `sal` is open to them for low-level code.

Conventions:

- Buffers are slices. Functions that take or fill a buffer are overloaded for text (`[]char`) and binary data
  (`[]u8`).
- Failures are variants of small error enums without payloads, one per module (`FsErr`, `ConsoleErr`, …). The port
  maps the system's error codes to them; codes without a portable meaning become `Other`.
- Handles (`fs::Dir`, `net::Socket`) are [linear](../items/structs.md#linear-structs): forgetting to close one is a
  compile error. A file (`fs::File`) is [affine](../items/structs.md#affine-structs) (*since 0.0.16*): its
  destructor closes it, ignoring a failure, and `try_close` reports one.
- Functions that cannot be made safe at this level (`sal.heap`) are `unsafe`.
- Every function is proven statically: using `sal` adds no entry to the
  [instrumentation report](../hbc/report.md).

## Modules

`sal.rt`, `sal.console`, `sal.fs`, `sal.env`, `sal.time`, `sal.random`, `sal.heap`, `sal.process`, `sal.thread`,
`sal.sync` and `sal.net` (sockets; preview, not in a released version yet). Their declarations, error enums and
behaviour are listed in the
[standard library reference](../../../stdlib-reference/book/sal.html).

## The interface and its ports

The interface of every SAL module is fixed by liboof, in *reference modules* (`liboof/sal/api/x.oof` for
`sal.x`, *since 0.0.8*): declarations only, functions without bodies, and handle types without fields
(`@linear pub struct Dir`), whose fields each port supplies. When a program uses a SAL module, the compiler
checks the port's module against its reference module: it must declare exactly the public items of the interface,
with the same signatures and attributes (compared as written, ignoring layout and comments). A mismatch is reported
at the port's module:

```text
error: `open` differs from the SAL interface of `sal.fs`
  = note: the interface declares: pub File open([]char path, OpenFlags flags) !FsErr
```

Public items that the interface does not declare are errors too, so code written against the interface works on
every port. Modules of a port without a reference module (`sal.sys`, `sal.codes` of `posix`) are internal to it.
A struct without a field list is an error everywhere else.

## The port `posix`

The language runtime stands on the port too (design of liboof §7, step 1): it allocates from the port's heap,
writes panic messages through its panic output, starts threads and waits for locks through it. *Since 0.0.12*
it also tells where the stack of the running thread lies (`oofport_stack_extent`, for the
[stack checks](../hbc/stack.md#stack-checks)), and a thread is started with the stack size the program needs
(the [bound](../hbc/stack.md#bounds) of its context), to which the port adds what the thread needs besides. These functions
(`oofport_…`, declared in `oofrt_port_posix.h` and implemented in `oofrt_port_posix.c`) are part of every
program and need no initialization; the header also gives the storage class of thread-local variables
(`OOFPORT_TLS`), used for the runtime's per-thread state and for `@tls` globals. No other part of the runtime or
of the generated code names pthreads or `_Thread_local`, so a port for a board supplies its own pair of files.
The modules `sal.heap`, `sal.rt`, `sal.thread` and `sal.sync` call the same functions. A thread that fails to take a `lock`
a few times waits on the runtime's sequence of lock releases instead of spinning.

The port is written in oof (`liboof/sal/ports/posix/`) on top of the C library. Where Linux and macOS differ — the
location of `errno` (`__errno_location()` on glibc, `__error()` on macOS), the values of the `O_*` and `SEEK_*`
constants, the layouts of `struct stat` and `struct dirent` — it calls small C helpers of the compiler's runtime
(`sal_posix.c`, compiled only into programs that use them) instead of hard-coding layouts. The helpers are declared
[`@noescape`](../items/extern.md#noescape): they use the buffers they are given only during the call, which is what
lets the compiler prove the library's buffers and out-parameters statically.
