# std.process

The running process, and other programs: build a `Command`, start it as a `Child` and wait for it. Built on
[`sal.process`](sal.md#salprocess).

```oof
use std.process                          // process::pid, process::exit
use std.process::{ Command, ExitStatus }
```

## Ownership and waiting

A started program is a `Child`, which is *linear*: it must be consumed with `child->wait()`, so a program can never
leave a process behind unnoticed (as a zombie) by forgetting it. `wait` closes the pipes the program still holds
and returns how it ended. The pipe ends taken from a `Child` (`take_stdin`, `take_stdout`, `take_stderr`) are
[`fs::File`](fs.md)s, which close themselves where they are destroyed (*since 0.0.16*; linear before, they had to
be closed). Closing the pipe to the program's standard input, or letting it go out of scope, is how the program sees
the end of its input.

Standard output is flushed before a program starts, so that the program's output follows what was printed before.
A program's standard streams are inherited from this process unless the command connects them to pipes.

## Errors

```oof
pub use sal.process::{ ExitStatus, ProcessErr }
pub use sal.fs::{ FsErr }
```

Starting and waiting fail with `ProcessErr`: `NotFound` (no such program, in `PATH` or at the given path),
`Denied` (not executable), `Interrupted`, `Invalid`, `TooMany` (too many processes or open files) or `Other`.
Reading and writing pipes fail with [`FsErr`](fs.md#errors). A program that runs but fails is not an error: its
`ExitStatus` says how it ended.

`ExitStatus` is `@copy @impl(Fmt, Eq) pub enum ExitStatus(Exited(u8 code), Signaled(u8 signal))`: the program
exited with the status `code`, or was killed by the signal number `signal`. It formats as `Exited(code: 0)`.
`pub u1 .success()` tells whether it exited with status 0.

## The running process

| Function | Description |
|---|---|
| `pub u32 pid()` | The id of the running process. |
| `pub never exit(u8 code)` | Ends the process with the exit status `code`. Buffered standard output is written first; destructors do not run, so open files are closed by the system without `close`. |

## `Command`

```oof
pub struct Command([char] program, [[char]] args, u1 pipe_stdin, u1 pipe_stdout, u1 pipe_stderr)
```

A program to start: its name or path, its arguments, and which of its standard streams are connected to pipes.
Arguments are passed as they are, without a shell, so they need no quoting. A command can be started several
times.

| Method | Description |
|---|---|
| `pub Self init([]char program)` | The command that starts `program` without arguments: `Command("ls")`. The program is searched in `PATH` unless its name contains a `/`. The name is copied. |
| `pub u0 mut.arg([]char a)` | Adds the argument `a` (copied). |
| `pub u0 mut.pipe_stdin()` | Connects the program's standard input to a pipe; write to it through `Child::take_stdin`. |
| `pub u0 mut.pipe_stdout()` | Connects the program's standard output to a pipe; read it through `Child::take_stdout`. |
| `pub u0 mut.pipe_stderr()` | Connects the program's standard error to a pipe; read it through `Child::take_stderr`. |
| `pub Child .spawn() !ProcessErr` | Starts the program and returns at once. The `Child` must be waited for. |
| `pub ExitStatus .status() !ProcessErr` | Starts the program, waits for it to end and returns how it ended. |
| `pub Output .output() !ProcessErr` | Starts the program with its standard output and standard error connected to pipes, collects both and waits for it to end. Both pipes are read as data arrives, so a program that fills one of them never blocks. A read error ends the collection of that pipe early. |

```oof
pub struct Output(pub ExitStatus status, pub [u8] stdout, pub [u8] stderr)
```

`Output` is what `output` collected: how the program ended and the bytes it wrote to standard output and standard
error. The caller owns both arrays.

## `Child`

```oof
@linear
pub struct Child(process::Child child, ?fs::File stdin, ?fs::File stdout, ?fs::File stderr)
```

A started program with the parent's ends of its pipes.

| Method | Description |
|---|---|
| `pub u32 .pid()` | The id of the process. |
| `pub ?fs::File mut.take_stdin()` | The pipe to the program's standard input, if the command connected it and it was not taken before. The caller owns it; closing it (or letting it go out of scope) ends the program's input. |
| `pub ?fs::File mut.take_stdout()` | The pipe from the program's standard output, likewise. |
| `pub ?fs::File mut.take_stderr()` | The pipe from the program's standard error, likewise. |
| `pub ExitStatus wait(Self c)` | `c->wait()`: closes the pipes that were not taken (standard input first, so that the program sees its end), waits for the program to end and returns how it ended. Consumes the child. An interruption by a signal is retried; any other failure (rare: the process was waited for by other means) panics (*since 0.0.9*, D218). |
| `@nopanic pub ExitStatus try_wait(Self c) !ProcessErr` | Like `wait`, returning the error. Consumes the child also then. |

## Example

```oof
use std.io
use std.process
use std.process::{ Command, ExitStatus }

u8 main() {
    mut echo := Command("echo")
    echo.arg("hello from a child")
    status := echo.status()!!
    io::println(f"echo: {status}, success {status.success()}")
    mut sh := Command("sh")
    sh.arg("-c")
    sh.arg("echo out; echo err >&2; exit 3")
    out := sh.output()!!
    io::println(f"{out.status}: {out.stdout.len} bytes out, {out.stderr.len} bytes err")
    missing := Command("no-such-program-for-oof").status() catch e {
        io::println(f"cannot start: {e}")
        ExitStatus::Exited(127)
    }
    io::println(f"{missing} {process::pid() > 0}")
    0
}
```

```text
hello from a child
echo: Exited(code: 0), success true
Exited(code: 3): 4 bytes out, 4 bytes err
cannot start: NotFound
Exited(code: 127) true
```

Writing to a program and reading its answer:

```oof
use std.io
use std.process::{ Command }

u8 main() {
    mut cat := Command("cat")
    cat.pipe_stdin()
    cat.pipe_stdout()
    mut child := cat.spawn()!!
    if some(input) = child.take_stdin() {
        mut f := input
        discard f.write("through two pipes\n") catch { 0 }
    }                                    // `f` is closed here: `cat` sees the end of its input
    if some(output) = child.take_stdout() {
        mut f := output
        mut [char; 64] buf = ['\0'; 64]
        n := f.read(&mut buf) catch { 0 }
        if n <= buf.len { io::print(buf[..n]) }
    }
    io::println(child->wait())
    0
}
```

```text
through two pipes
Exited(code: 0)
```

## Planned

Killing a child process.
