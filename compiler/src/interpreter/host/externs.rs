//! The externs of liboof that the interpreter implements (the interpreter's sal), and the panic of every other one.

use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::interpreter::eval::{Machine, OrFault};
use crate::interpreter::host::files::Code;
use crate::interpreter::host::system::parse_float;
use crate::interpreter::host::{Stream, Text, libc};
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::{Addr, AllocKind};
use crate::interpreter::values::Val;

impl<'a> Machine<'a> {
    /// Calls the function without body `def` (an `extern` function) with the argument values `args` at `span`.
    pub(crate) fn call_extern(&mut self, def: DefId, args: &[Val], span: Span) -> Run<Val> {
        let name = self.program.def(def).name.clone();
        let arg = |i: usize| args.get(i).map_or(0, Val::bits);
        if let Some(result) = self.call_computation(&name, &arg) {
            return result;
        }
        self.only_at_run_time(|| use_of_the_system(&name))?;
        if let Some(result) = self.call_system(&name, &arg) {
            return result;
        }
        let library = self.is_library(def);
        if !library && let Some(result) = self.call_libc(&name, &arg) {
            return result;
        }
        match name.as_str() {
            // the host writes everything it is given, and standard output keeps its order with standard error
            "oofrt_console_flush" => Ok(Val::Scalar(0)),
            "oofrt_console_print_error" => Ok(Val::Scalar(std::mem::take(&mut self.streams.print_error) as u64)),
            // the arguments reach the program through the host, not through `main`'s `argv`
            "oofsal_set_args" => Ok(Val::Zst),
            "oofsal_arg_count" => Ok(Val::Scalar(self.args.len() as u64)),
            "oofsal_arg" => self.arg(arg(0), Addr(arg(1))),
            "oofrt_executor_new" => self.executor_new(arg(0), arg(1) & 1 != 0),
            // the queued tasks still run; the interpreter frees nothing
            "oofrt_executor_release" => Ok(Val::Zst),
            "oofrt_cancelled" => Ok(Val::bool(self.cancelled())),
            _ => Err(self.panic_at(&cannot_run(&name, library), span)),
        }
    }

    /// Calls the extern `name` with the arguments `arg(i)` if it needs nothing of the system: it computes with its
    /// arguments and the program's memory, or ends the run. Only these run at compile time, where every other one stops the
    /// evaluation (the console is the host's: at compile time it records the attempt, as for `print`).
    fn call_computation(&mut self, name: &str, arg: &dyn Fn(usize) -> u64) -> Option<Run<Val>> {
        Some(match name {
            "oofrt_text_new" => self.text_new(),
            "oofrt_text_len" => self.text(arg(0)).map(|t| Val::Scalar(t.bytes.len() as u64)),
            "oofrt_text_data" => self.text_data(arg(0)),
            "oofrt_text_free" => self.text_free(arg(0)),
            "oofport_alloc" | "oofport_zalloc" => self.heap_alloc(arg(0)),
            "oofport_realloc" => self.heap_realloc(Addr(arg(0)), arg(1)),
            "oofport_free" => self.heap_free(Addr(arg(0))),
            "oofrt_block_alloc" => self.block_alloc(arg(0), arg(1)),
            "oofrt_block_resize" => self.block_resize(Addr(arg(0)), arg(1), arg(2)),
            "oofrt_block_free" => {
                self.roots.leave_alloc(Addr(arg(0)));
                self.heap_free(Addr(arg(0)))
            }
            "oofrt_console_write" => self.console_write(arg(0), Addr(arg(1)), arg(2)),
            "oofrt_console_read" => self.console_read(Addr(arg(0)), arg(1)),
            "oofsal_on_windows" => Ok(Val::bool(cfg!(windows))),
            "exit" => Err(Stop::Exit(i32::from(arg(0) as u8))),
            "oofrt_trace_copy" => self.trace_copy(arg(0) as u32, Addr(arg(1)), arg(2), Addr(arg(3))),
            "oofrt_trace_fmt" => self.trace_fmt(arg(0), Addr(arg(1)), arg(2), arg(3) as u8),
            // the C library functions of the runtime's system table (`rt.sys`): `rt.decimal` passes a validated,
            // zero-terminated number and no end pointer (with one, they are foreign code like any other)
            "strtod" if arg(1) == 0 => self.c_string(Addr(arg(0))).map(|t| Val::Scalar(parse_float::<f64>(&t).to_bits())),
            "strtof" if arg(1) == 0 => self.c_string(Addr(arg(0))).map(|t| Val::Scalar(u64::from(parse_float::<f32>(&t).to_bits()))),
            "oofrt_parse_f64" => self.read_text(arg(0), arg(1)).map(|t| Val::Scalar(parse_float::<f64>(&t).to_bits())),
            "oofrt_parse_f32" => {
                self.read_text(arg(0), arg(1)).map(|t| Val::Scalar(u64::from(parse_float::<f32>(&t).to_bits())))
            }
            _ => return None,
        })
    }

    /// Whether `def` is declared by liboof (not by the program).
    fn is_library(&self, def: DefId) -> bool {
        (def.0 as usize) < self.program.defs.len() && self.program.module(self.program.def(def).module).is_library()
    }

    /// `oofrt_text_new()`: a new, empty text buffer (its handle is a heap object of its own).
    fn text_new(&mut self) -> Run<Val> {
        let handle = self.mem.alloc(AllocKind::Heap, 1).or_fault(self)?;
        self.texts.texts.insert(handle.0, Text::default());
        Ok(Val::addr(handle))
    }

    /// The text buffer with the handle `handle`.
    fn text(&self, handle: u64) -> Run<&Text> {
        self.texts.texts.get(&handle).ok_or_else(|| self.no_text(handle))
    }

    fn no_text(&self, handle: u64) -> Stop {
        self.fault(crate::interpreter::memory::Fault(format!("{handle:#x} is no text buffer")))
    }

    /// `oofrt_text_data(t)`: the address of a copy of the text (freed with the buffer).
    fn text_data(&mut self, handle: u64) -> Run<Val> {
        let bytes = self.text(handle)?.bytes.clone();
        let data = self.mem.alloc(AllocKind::Heap, bytes.len() as u64).or_fault(self)?;
        self.mem.write(data, &bytes).or_fault(self)?;
        let Some(text) = self.texts.texts.get_mut(&handle) else { return Err(self.no_text(handle)) };
        let old = text.data.replace(data.0);
        if let Some(old) = old {
            self.mem.free(Addr(old)).or_fault(self)?;
        }
        Ok(Val::addr(data))
    }

    /// `oofrt_text_free(t)`: frees the buffer and the copy of its text.
    fn text_free(&mut self, handle: u64) -> Run<Val> {
        let text = self.texts.texts.remove(&handle).ok_or_else(|| self.no_text(handle))?;
        if let Some(data) = text.data {
            self.mem.free(Addr(data)).or_fault(self)?;
        }
        self.mem.free(Addr(handle)).or_fault(self)?;
        Ok(Val::Zst)
    }

    /// `oofport_alloc(size)`: a new zeroed heap block (at least one byte), or null if the heap limit is reached.
    pub(super) fn heap_alloc(&mut self, size: u64) -> Run<Val> {
        if !self.heap_has_room(size)? {
            return Ok(Val::addr(Addr::NULL));
        }
        Ok(Val::addr(self.mem.alloc(AllocKind::Heap, size.max(1)).or_fault(self)?))
    }

    /// `oofport_realloc(p, size)`: the block `p` (null: none) moved into a new one of `size` bytes, or null (and `p`
    /// unchanged) if the heap limit is reached.
    pub(super) fn heap_realloc(&mut self, p: Addr, size: u64) -> Run<Val> {
        let new = self.heap_alloc(size)?;
        if p.is_null() || new.bits() == 0 {
            return Ok(new);
        }
        let kept = self.mem.size_of(p).or_fault(self)?.min(size);
        self.mem.copy(Addr(new.bits()), p, kept).or_fault(self)?;
        self.mem.free(p).or_fault(self)?;
        Ok(new)
    }

    /// `oofport_free(p)`: frees the block `p` (null: nothing).
    pub(super) fn heap_free(&mut self, p: Addr) -> Run<Val> {
        if !p.is_null() {
            self.mem.free(p).or_fault(self)?;
        }
        Ok(Val::Zst)
    }

    /// `oofrt_block_alloc(size, value)`: a block of `sal.heap`, a root if the program counts the links into blocks.
    fn block_alloc(&mut self, size: u64, value: u64) -> Run<Val> {
        let block = self.heap_alloc(size)?;
        self.enter_block(block.bits(), size, value);
        Ok(block)
    }

    /// `oofrt_block_resize(p, size, value)`: the block `p` with `size` bytes, whose links are counted anew.
    fn block_resize(&mut self, p: Addr, size: u64, value: u64) -> Run<Val> {
        let block = self.heap_realloc(p, size)?;
        if block.bits() != 0 {
            self.roots.leave_alloc(p);
            self.enter_block(block.bits(), size, value);
        }
        Ok(block)
    }

    /// Registers the block of `size` bytes at `p` (0: none) as a root if the program counts the links into blocks: per
    /// value if one of several values of the size `value` can end alone (otherwise `value` is 0).
    fn enter_block(&mut self, p: u64, size: u64, value: u64) {
        if p != 0 && self.layouts.cx.headers.blocks() {
            self.enter_alloc_root(Addr(p), 0);
            if value != 0 && size / value > 1 {
                self.roots.count_by_value(Addr(p), value);
            }
        }
    }

    /// `oofrt_console_write(fd, bytes, len)`: writes to standard output (1) or error (2); the number written, or
    /// `-INVALID` if the program closed the stream.
    fn console_write(&mut self, fd: u64, bytes: Addr, len: u64) -> Run<Val> {
        if self.streams.is_closed(fd) {
            return Ok(Val::Scalar((-(Code::Invalid as i64)) as u64));
        }
        let text = self.mem.read(bytes, len).or_fault(self)?.to_vec();
        let stream = if fd == 2 { Stream::Stderr } else { Stream::Stdout };
        self.host.write(stream, &text);
        Ok(Val::Scalar(len))
    }

    /// `oofrt_console_read(buf, len)`: reads up to `len` bytes of standard input; the number read, 0 at its end.
    fn console_read(&mut self, buf: Addr, len: u64) -> Run<Val> {
        let mut bytes = vec![0; len.min(1 << 20) as usize];
        let n = self.host.read(&mut bytes);
        self.mem.write(buf, &bytes[..n]).or_fault(self)?;
        Ok(Val::Scalar(n as u64))
    }

    /// `oofsal_arg(i, &len)`: the bytes of the command-line argument `i`, with its length stored at `len`.
    fn arg(&mut self, i: u64, len: Addr) -> Run<Val> {
        let Some(text) = self.args.get(i as usize).cloned() else { return Ok(Val::addr(Addr::NULL)) };
        self.mem.write_uint(len, 8, text.len() as u64).or_fault(self)?;
        Ok(Val::addr(self.literal(text.as_bytes())?))
    }
}

/// What code does that calls the extern `name` of the system, for messages: "reads the clock".
fn use_of_the_system(name: &str) -> &'static str {
    let helper = name.trim_start_matches("oofsal_").trim_start_matches("oofrt_");
    match helper {
        "arg_count" | "arg" | "set_args" => "reads the command-line arguments",
        "var" => "reads the environment variables",
        "clock" => "reads the clock",
        "sleep" => "waits",
        "random" => "asks the system for random bytes",
        "getpid" => "asks for the id of the process",
        "spawn" | "wait" => "starts or awaits a process",
        "cancelled" => "asks whether its task is cancelled",
        "executor_new" | "executor_release" => "uses threads",
        "current_dir" => "reads the current directory",
        _ if helper.starts_with("net_") || helper == "wait_readable" => "uses the network",
        _ if helper.starts_with("term_") => "uses the terminal",
        _ if helper.starts_with("console_") => "uses the console",
        _ if name.starts_with("oofsal_") => "uses the file system",
        _ => "calls a function of the system",
    }
}

/// The message of the panic of an extern the interpreter does not offer: one of liboof's (`library`) or the
/// program's own foreign function `name`, with why it cannot run.
fn cannot_run(name: &str, library: bool) -> String {
    let why = if !library {
        format!("it is foreign code; the interpreter offers only these functions of the C library: {}", libc::OFFERED)
    } else if name.starts_with("oofsal_net_") || name == "oofsal_wait_readable" {
        "the interpreted program has no network".to_string()
    } else if matches!(name, "oofsal_spawn" | "oofsal_wait") {
        "the interpreted program cannot start processes".to_string()
    } else if matches!(name, "oofsal_hard_link" | "oofsal_symlink" | "oofsal_read_link") {
        "the interpreter's file system has no links between files".to_string()
    } else {
        "the interpreter does not offer this function of the system".to_string()
    };
    format!("cannot run in the interpreter: `{name}` ({why})")
}
