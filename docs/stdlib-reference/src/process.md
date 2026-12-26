# std.process

Starting other programs, waiting for them and reading what they print, and ending the own program.

```oof
use std.io
use std.process::{ Command }

u8 main() {
    mut cmd := Command("echo")
    cmd.arg("hello")
    status := cmd.status() catch e {
        io::eprintln(f"cannot start echo: {e}")
        return 1
    }
    io::println(status.success())
    0
}
```

```text
hello
true
```

Describe the program to start with a `Command`, then choose how to run it:

- `status` waits for the program to end. Its output appears where that of your program does.
- `output` waits as well and returns what the program printed.
- `spawn` returns at once, so that your program can do something else or talk to the other one meanwhile.

A program that runs and fails is not an error for `std.process`: its [`ExitStatus`](#ExitStatus) says how it ended.

## Describing the program: `Command`

### `Command` {#Command}

```oof,item
pub struct Command
```

A program to start, with its arguments. A command can be started several times. The program uses the standard input,
standard output and standard error of your program, except for those that are connected to a *pipe*, a channel between
the two programs.

### `Command()` {#command-init}

```oof,item
pub Self init([]char program)
```

The command that starts `program` without arguments: `Command("ls")`. The system searches the program in the directories
of the environment variable `PATH`, unless the name contains a `/`.

### `arg` {#command-arg}

```oof,item
pub u0 mut.arg([]char a)
```

Adds an argument. The program receives it exactly as given: there is no shell in between, so nothing needs quotes, and
`*` or `$HOME` are not replaced.

### `pipe_stdin`, `pipe_stdout`, `pipe_stderr` {#command-pipe_stdin}

```oof,item
pub u0 mut.pipe_stdin()
pub u0 mut.pipe_stdout()
pub u0 mut.pipe_stderr()
```

Connect the standard input, standard output or standard error of the program to a pipe. After `spawn`, take your end of
it from the [`Child`](#Child).

## Running it

### `status` {#command-status}

```oof,item
pub ExitStatus .status() !ProcessErr
```

Starts the program, waits for it to end and returns how it ended.

### `output` {#command-output}

```oof,item
pub Output .output() !ProcessErr
```

Starts the program, waits for it to end and returns how it ended together with everything it wrote to standard output and
standard error.

```oof
use std.io
use std.process::{ Command }

u8 main() {
    mut sh := Command("sh")
    sh.arg("-c")
    sh.arg("echo out; echo error >&2; exit 3")
    out := sh.output()!!
    io::println(out.status)
    io::println(f"{out.stdout.len} bytes of output, {out.stderr.len} bytes of errors")
    0
}
```

```text
Exited(code: 3)
4 bytes of output, 6 bytes of errors
```

### `Output` {#Output}

```oof,item
@impl(Fmt)
pub struct Output(pub ExitStatus status, pub [u8] stdout, pub [u8] stderr)
```

What `output` returns. Printed with `{o}`, it shows the bytes as numbers.

### `spawn` {#command-spawn}

```oof,item
pub Child .spawn() !ProcessErr
```

Starts the program and returns without waiting for it. What your program printed before appears before the output of the
other one.

## A running program: `Child`

### `Child` {#Child}

```oof,item
@linear
pub struct Child
```

A program started with `spawn`. `Child` is a [linear type](../../language-reference/book/ownership/lifecycle.html): the
compiler makes sure that you wait for the program with `wait` or `try_wait`, so that no ended process is left over in the
system.

This program sends a line to `cat` and reads it back:

```oof
use std.io
use std.process::{ Command }

u8 main() {
    mut cat := Command("cat")
    cat.pipe_stdin()
    cat.pipe_stdout()
    mut child := cat.spawn()!!

    if some(mut input) = child.take_stdin() {
        input.write_line("through two pipes")!!
    }                                   // `input` is closed here, so `cat` sees the end of its input
    if some(mut output) = child.take_stdout() {
        mut text := new [char]
        output.read_text_to_end(&mut text)!!
        io::print(text)
    }
    io::println(child->wait())
    0
}
```

```text
through two pipes
Exited(code: 0)
```

### `take_stdin`, `take_stdout`, `take_stderr` {#child-take_stdin}

```oof,item
pub ?fs::File mut.take_stdin()
pub ?fs::File mut.take_stdout()
pub ?fs::File mut.take_stderr()
```

Your end of the pipe to the program's standard input, or from its standard output or standard error, as an open
[file](fs.md#File). The result is `none` if the command did not connect that stream, or if the pipe was taken before.

The file is closed when it goes out of scope. For standard input, that is how the program notices the end of its input.

### `Child::wait`, `Child::try_wait` {#child-wait}

```oof,item
pub ExitStatus wait(Self c)
@nopanic pub ExitStatus try_wait(Self c) !ProcessErr
```

Wait for the program to end and return how it ended: `child->wait()`. Pipes that were not taken are closed first. Both
use up the child. Waiting only fails if the system already gave the result to someone else; `wait` panics then, and
`try_wait` returns the error.

### `pid` {#child-pid}

```oof,item
pub u32 .pid()
```

The number by which the system identifies the process.

## Results and errors

### `ExitStatus` {#ExitStatus}

```oof,item
@copy @impl(Fmt, Eq)
pub enum ExitStatus(
    /// The process exited with the status `code` (0 means success).
    Exited(u8 code),
    /// The process was killed by the signal number `signal`.
    Signaled(u8 signal),
)
```

How a program ended. A program usually exits with the code 0 if it was successful. The type is declared in
[`sal.process`](sal.md#salprocess).

### `success` {#exitstatus-success}

```oof,item
pub u1 .success()
```

Whether the program exited with the code 0.

### `ProcessErr` {#ProcessErr}

```oof,item
@copy
pub enum ProcessErr(
    /// The program was not found (in `PATH`, or at the given path).
    NotFound,
    /// The program is not executable, or permission was denied.
    Denied,
    /// A signal interrupted the operation.
    Interrupted,
    /// An invalid argument, for example an argument list that is not zero-terminated.
    Invalid,
    /// Too many processes or open files.
    TooMany,
    /// Any other failure of the system.
    Other,
)
```

Why a program could not be started or waited for. The type is declared in [`sal.process`](sal.md#salprocess).

```oof
use std.io
use std.process::{ Command }

u8 main() {
    discard Command("no-such-program").status() catch e {
        io::println(f"cannot start: {e}")
        return 0
    }
    0
}
```

```text
cannot start: NotFound
```

Reading from and writing to pipes fails with [`FsErr`](fs.md#FsErr), which `std.process` re-exports.

## The running program

### `pid` {#pid}

```oof,item
pub u32 pid()
```

The number by which the system identifies the running program.

### `exit` {#exit}

```oof,item
pub never exit(u8 code)
```

Ends the program at once with the exit code `code`. Buffered output is still written, but nothing is destroyed: the
destructors of existing values do not run.
