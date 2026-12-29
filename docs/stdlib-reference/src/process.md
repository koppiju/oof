# std.process

Starting other programs, waiting for them and reading what they print. And the running program: its command-line
arguments, its environment variables and its current directory.

```oof
use std.io
use std.process

u8 main() {
    status := process::run(["echo", "hello"]) catch e {
        io::eprintln(f"cannot start echo: {e}")
        return 1
    }
    io::println(status.success())

    out := process::capture(["echo", "captured"])!!
    io::println(f"it printed '{out.text().trim()}'")
    0
}
```

```text
hello
true
it printed 'captured'
```

The first element of the list is the program, the others are its arguments.

- `run` waits for the program to end. Its output appears where that of your program does.
- `capture` waits as well and returns what the program printed.
- A [`Command`](#Command) describes the program step by step. It can connect single streams, and it can start the program
  without waiting for it, so that your program does something else or talks to the other one meanwhile.

A program that runs and fails is not an error for `std.process`: its [`ExitStatus`](#ExitStatus) says how it ended.

## Running a program

### `run` {#run}

```oof,item
pub ExitStatus run([][]char argv: argv.len > 0) !ProcessErr
```

Starts the program `argv[0]` with the other elements as arguments, waits for it to end and returns how it ended. The
system searches the program in the directories of the environment variable `PATH`, unless its name contains a `/`. The
program receives the arguments exactly as given: there is no shell in between, so nothing needs quotes, and `*` or
`$HOME` are not replaced. Fails with a [`ProcessErr`](#ProcessErr) if the program cannot be started.

The list must not be empty. For a list written in the call, the compiler proves that. A growable list of slices can be
passed too:

```oof
use std.io
use std.process

u8 main() {
    mut argv := new [[]char]
    argv.push("echo")
    for word in ["one", "two"] { argv.push(word) }
    io::println(process::run(argv)!!)
    0
}
```

```text
one two
Exited(code: 0)
```

### `capture` {#capture}

```oof,item
pub Output capture([][]char argv: argv.len > 0) !ProcessErr
```

Like `run`, but what the program writes to standard output and standard error is not shown but returned as an
[`Output`](#Output).

## Command-line arguments

Argument 0 is the name of the program as it was started; the arguments the user wrote start at 1.

```oof
use std.io
use std.process

u8 main() {
    // `greet Ada` prints "Hello, Ada!"
    name := process::arg(1) else "World".copy()
    io::println(f"Hello, {name}!")
    0
}
```

```text
Hello, World!
```

### `arg` {#arg}

```oof,item
pub ?[char] arg(usize i)
```

A copy of argument `i`, or `none` if there are fewer arguments.

### `args` {#args}

```oof,item
pub [[char]] args()
```

Copies of all arguments, starting with the name of the program.

```oof
use std.io
use std.process

u8 main() {
    args := process::args()
    for &a in args[1..] { io::println(f"argument: {a}") }
    io::println(f"{args.len - 1} arguments")
    0
}
```

```text
0 arguments
```

### `arg_count` {#arg_count}

```oof,item
pub usize arg_count()
```

The number of arguments, including the name of the program.

## Environment variables

### `env_var` {#env_var}

```oof,item
pub ?[char] env_var([]char name)
```

A copy of the value of the environment variable `name`, or `none` if it is not set:
`home := process::env_var("HOME") else "/".copy()`.

## The current directory

### `current_dir`, `try_current_dir` {#current_dir}

```oof,item
pub [char] current_dir()
@nopanic pub [char] try_current_dir() !EnvErr | HeapErr
```

The absolute path of the current directory, against which relative paths are resolved. The system may not be able to tell
it, for example because the directory was removed. `current_dir` panics then, and `try_current_dir` returns the error; it
also returns `HeapErr::OutOfMemory` if no memory is left for the path.

### `EnvErr` {#EnvErr}

```oof,item
@copy
pub enum EnvErr(
    /// The current directory no longer exists.
    NotFound,
    /// A directory on the path to the current directory cannot be read.
    Denied,
    /// The request is invalid on this system.
    Invalid,
    /// Any other failure of the system.
    Other,
)
```

Why the current directory cannot be determined. The type is declared in [`sal.env`](sal.md#salenv).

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

What `capture` and `output` return: how the program ended, and the bytes it wrote. Printed with `{o}`, it shows the bytes
as numbers.

### `Output::text` {#output-text}

```oof,item
pub [char] .text()
```

A copy of the standard output as text. The text is not checked to be valid UTF-8. Most programs end their output with a
line break; `out.text().trim()` removes it.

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

Wait for the program to end and return how it ended: `child->wait()`. Both use up the child. Waiting only
fails if the system already gave the result to someone else; `wait` panics then, and `try_wait` returns the error.

Pipes that were not taken do not disturb the program. Its standard input is closed first, so that the program sees the
end of its input. What it writes to standard output and standard error is read and discarded, until the program closes
them. A program that never stops writing therefore blocks `wait` for ever.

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
