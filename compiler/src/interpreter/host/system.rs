//! The helpers of the SAL port `posix` (`sal_posix.c`) the interpreter implements on its own system: the in-memory
//! file system (`files.rs`), an empty environment, a deterministic clock and a deterministic source of random
//! bytes. Every run of a program sees the same system, so its output depends only on its input.
//!
//! The clock is virtual: it advances by [`NS_PER_STEP`] with every step the program executes and by the time it
//! sleeps (a sleep returns at once). The wall clock starts at [`EPOCH_NS`].

use super::files::{ACCOUNT_NAME, Code, FsResult, GROUP_ID, Metadata, USER_ID};
use crate::interpreter::eval::{Machine, OrFault};
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::interpreter::values::Val;

/// The virtual nanoseconds a step takes.
const NS_PER_STEP: u64 = 10;

/// The wall clock at the start of every run: 2026-01-01 00:00:00 UTC.
const EPOCH_NS: i64 = 1_767_225_600 * 1_000_000_000;

/// The process id every run has.
const PID: u64 = 4242;

/// The error code of terminal control without a terminal (`OOFSAL_ENOT_TERMINAL`).
const NOT_TERMINAL: i64 = 24;

/// The longest byte sequence raw mode may write when it ends (`OOFRT_TERM_LEAVE_CAP`).
const TERM_LEAVE_CAP: u64 = 256;

/// The handles of directory listings, in the null allocation (no access can use them).
const LISTING_BASE: u64 = 0x2000;

/// The deterministic parts of the system: the time slept so far and the state of the random source.
#[derive(Debug)]
pub(crate) struct System {
    slept_ns: u64,
    random: u64,
}

impl Default for System {
    fn default() -> Self {
        System { slept_ns: 0, random: 0x9e37_79b9_7f4a_7c15 }
    }
}

impl System {
    /// The next random word (xorshift64*).
    fn next_random(&mut self) -> u64 {
        let mut x = self.random;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.random = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

/// The result of a helper: the value, or `-code`.
fn helper(r: FsResult<i64>) -> Val {
    Val::Scalar(match r {
        Ok(n) => n as u64,
        Err(code) => (-(code as i64)) as u64,
    })
}

impl<'a> Machine<'a> {
    /// Calls the helper `name` with the arguments `arg(i)`, if the interpreter implements it.
    pub(crate) fn call_system(&mut self, name: &str, arg: &dyn Fn(usize) -> u64) -> Option<Run<Val>> {
        let fd = arg(0) as i32;
        Some(match name {
            "oofsal_open" => self.with_path(arg(0), arg(1), |m, p| m.files.open(p, arg(2) as u32, arg(3) as u32, m.now())),
            "oofsal_read" => self.fs_read(fd, Addr(arg(1)), arg(2), None),
            "oofsal_read_at" => self.fs_read(fd, Addr(arg(1)), arg(2), Some(arg(3))),
            "oofsal_write" => self.fs_write(fd, Addr(arg(1)), arg(2), None),
            "oofsal_write_at" => self.fs_write(fd, Addr(arg(1)), arg(2), Some(arg(3))),
            "oofsal_seek" => Ok(helper(self.files.seek(fd, arg(1) as i64, arg(2) as i32))),
            "oofsal_set_len" => {
                let now = self.now();
                Ok(helper(self.files.set_len(fd, arg(1), now)))
            }
            "oofsal_sync" => Ok(helper(self.files.fstat(fd).map(|_| 0))),
            "oofsal_copy_range" => {
                let now = self.now();
                Ok(helper(self.files.copy_range(fd, arg(1) as i32, arg(2), now)))
            }
            "oofsal_duplicate" => Ok(helper(self.files.duplicate(fd))),
            "oofsal_close" => Ok(helper(self.files.close(fd))),
            "oofsal_stat" => match self.read_path(arg(0), arg(1)) {
                Ok(path) => {
                    let meta = path.and_then(|p| self.files.stat(&p));
                    self.store_metadata(meta, arg)
                }
                Err(stop) => Err(stop),
            },
            "oofsal_fstat" => {
                let meta = self.files.fstat(fd);
                self.store_metadata(meta, &|i| arg(i - 2))
            }
            "oofsal_user_name" => self.account_name(arg, USER_ID),
            "oofsal_group_name" => self.account_name(arg, GROUP_ID),
            "oofsal_set_permissions" => self.with_path(arg(0), arg(1), |m, p| m.files.set_permissions(Some(p), 0, arg(2) as u32)),
            "oofsal_set_fd_permissions" => Ok(helper(self.files.set_permissions(None, fd, arg(1) as u32))),
            "oofsal_create_dir" => self.with_path(arg(0), arg(1), |m, p| m.files.create_dir(p, m.now())),
            "oofsal_remove_file" => self.with_path(arg(0), arg(1), |m, p| m.files.remove_file(p)),
            "oofsal_remove_dir" => self.with_path(arg(0), arg(1), |m, p| m.files.remove_dir(p)),
            "oofsal_rename" => self.rename(arg),
            "oofsal_real_path" => self.real_path(arg),
            "oofsal_open_dir" => self.open_dir(arg),
            "oofsal_read_dir" => self.read_dir(arg),
            "oofsal_close_dir" => Ok(helper(self.files.close_dir(arg(0).wrapping_sub(LISTING_BASE)))),
            "oofsal_current_dir" => self.copy_out(self.files.current_dir().as_bytes(), Addr(arg(0)), arg(1)),
            // the environment is empty
            "oofsal_var" => Ok(Val::addr(Addr::NULL)),
            "oofsal_clock" => Ok(Val::Scalar(self.clock(arg(0) != 0) as u64)),
            "oofsal_sleep" => {
                self.system.slept_ns += arg(0);
                Ok(Val::Scalar(0))
            }
            "oofsal_random" => self.random(Addr(arg(0)), arg(1)),
            "getpid" => Ok(Val::Scalar(PID)),
            // the interpreted program never runs in a terminal: its console is a pipe (or the playground's text)
            "oofrt_term_is_terminal" | "oofrt_term_take_resized" => Ok(Val::Scalar(0)),
            "oofrt_term_size" => Ok(Val::Scalar((-(NOT_TERMINAL)) as u64)),
            "oofrt_term_enter_raw" if arg(1) > TERM_LEAVE_CAP => Ok(Val::Scalar((-(Code::Invalid as i64)) as u64)),
            "oofrt_term_enter_raw" => Ok(Val::Scalar((-(NOT_TERMINAL)) as u64)),
            "oofrt_term_leave_raw" => Ok(Val::Scalar(0)),
            // standard input is all there from the start: input (or its end) is always ready
            "oofrt_term_wait_input" => Ok(Val::Scalar(1)),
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

    /// The virtual time of the wall clock (`monotonic`: since the start of the run) in nanoseconds.
    fn clock(&self, monotonic: bool) -> i64 {
        let elapsed = (self.steps().saturating_mul(NS_PER_STEP) + self.system.slept_ns) as i64;
        if monotonic { elapsed } else { EPOCH_NS + elapsed }
    }

    /// The wall clock, for modification times.
    fn now(&self) -> i64 {
        self.clock(false)
    }

    /// The `len` bytes at `text`.
    fn read_text(&self, text: u64, len: u64) -> Run<Vec<u8>> {
        self.mem.read(Addr(text), len).map(<[u8]>::to_vec).or_fault(self)
    }

    /// The path of `len` bytes at `path` (no zero byte, at most 4095 bytes: `OOFSAL_PATH`).
    fn read_path(&self, path: u64, len: u64) -> Run<FsResult<Vec<u8>>> {
        if len > 4095 {
            return Ok(Err(Code::Invalid));
        }
        let bytes = self.read_text(path, len)?;
        Ok(if bytes.contains(&0) { Err(Code::Invalid) } else { Ok(bytes) })
    }

    /// Runs `op` on the path of `len` bytes at `path`.
    fn with_path(&mut self, path: u64, len: u64, op: impl FnOnce(&mut Self, &[u8]) -> FsResult<i64>) -> Run<Val> {
        Ok(helper(self.read_path(path, len)?.and_then(|p| op(self, &p))))
    }

    fn fs_read(&mut self, fd: i32, buf: Addr, len: u64, at: Option<u64>) -> Run<Val> {
        match self.files.read(fd, len, at) {
            Ok(bytes) => {
                self.mem.write(buf, &bytes).or_fault(self)?;
                Ok(Val::Scalar(bytes.len() as u64))
            }
            Err(code) => Ok(helper(Err(code))),
        }
    }

    fn fs_write(&mut self, fd: i32, bytes: Addr, len: u64, at: Option<u64>) -> Run<Val> {
        let data = self.read_text(bytes.0, len)?;
        let now = self.now();
        Ok(helper(self.files.write(fd, &data, at, now)))
    }

    /// `oofsal_stat` / `oofsal_fstat`: stores the metadata at the addresses `arg(3..10)` (size, kind, permissions,
    /// modification time in seconds and nanoseconds, owner, group).
    fn store_metadata(&mut self, meta: FsResult<Metadata>, arg: &dyn Fn(usize) -> u64) -> Run<Val> {
        let meta = match meta {
            Ok(m) => m,
            Err(code) => return Ok(helper(Err(code))),
        };
        self.mem.write_uint(Addr(arg(3)), 8, meta.size).or_fault(self)?;
        self.mem.write_uint(Addr(arg(4)), 1, u64::from(meta.kind)).or_fault(self)?;
        self.mem.write_uint(Addr(arg(5)), 4, u64::from(meta.mode)).or_fault(self)?;
        self.mem.write_uint(Addr(arg(6)), 8, meta.mtime.div_euclid(1_000_000_000) as u64).or_fault(self)?;
        self.mem.write_uint(Addr(arg(7)), 4, meta.mtime.rem_euclid(1_000_000_000) as u64).or_fault(self)?;
        self.mem.write_uint(Addr(arg(8)), 4, u64::from(USER_ID)).or_fault(self)?;
        self.mem.write_uint(Addr(arg(9)), 4, u64::from(GROUP_ID)).or_fault(self)?;
        Ok(Val::Scalar(0))
    }

    /// `oofsal_user_name(id, out, cap)` / `oofsal_group_name`: the name of the only account, whose number is
    /// `known`.
    fn account_name(&mut self, arg: &dyn Fn(usize) -> u64, known: u32) -> Run<Val> {
        if arg(0) as u32 != known {
            return Ok(helper(Err(Code::NotFound)));
        }
        self.copy_out(ACCOUNT_NAME.as_bytes(), Addr(arg(1)), arg(2))
    }

    fn rename(&mut self, arg: &dyn Fn(usize) -> u64) -> Run<Val> {
        let (from, to) = (self.read_path(arg(0), arg(1))?, self.read_path(arg(2), arg(3))?);
        Ok(helper(from.and_then(|f| to.and_then(|t| self.files.rename(&f, &t)))))
    }

    fn real_path(&mut self, arg: &dyn Fn(usize) -> u64) -> Run<Val> {
        match self.read_path(arg(0), arg(1))?.and_then(|p| self.files.real_path(&p)) {
            Ok(path) => self.copy_out(path.as_bytes(), Addr(arg(2)), arg(3)),
            Err(code) => Ok(helper(Err(code))),
        }
    }

    fn open_dir(&mut self, arg: &dyn Fn(usize) -> u64) -> Run<Val> {
        match self.read_path(arg(0), arg(1))?.and_then(|p| self.files.open_dir(&p)) {
            Ok(handle) => {
                self.mem.write_uint(Addr(arg(2)), 8, LISTING_BASE + handle).or_fault(self)?;
                Ok(Val::Scalar(0))
            }
            Err(code) => Ok(helper(Err(code))),
        }
    }

    /// `oofsal_read_dir(dir, name, cap, kind)`: the length of the next name, 0 at the end.
    fn read_dir(&mut self, arg: &dyn Fn(usize) -> u64) -> Run<Val> {
        match self.files.read_dir(arg(0).wrapping_sub(LISTING_BASE)) {
            Ok(Some((name, kind))) => {
                if name.len() as u64 > arg(2) {
                    return Ok(helper(Err(Code::Invalid)));
                }
                self.mem.write(Addr(arg(1)), name.as_bytes()).or_fault(self)?;
                self.mem.write_uint(Addr(arg(3)), 1, u64::from(kind)).or_fault(self)?;
                Ok(Val::Scalar(name.len() as u64))
            }
            Ok(None) => Ok(Val::Scalar(0)),
            Err(code) => Ok(helper(Err(code))),
        }
    }

    /// Copies `bytes` into the buffer of `cap` bytes at `buf`: their length, `-INVALID` if they do not fit.
    fn copy_out(&mut self, bytes: &[u8], buf: Addr, cap: u64) -> Run<Val> {
        if bytes.len() as u64 > cap {
            return Ok(helper(Err(Code::Invalid)));
        }
        self.mem.write(buf, bytes).or_fault(self)?;
        Ok(Val::Scalar(bytes.len() as u64))
    }

    /// `oofsal_random(buf, len)`: deterministic pseudo-random bytes.
    fn random(&mut self, buf: Addr, len: u64) -> Run<Val> {
        let mut bytes = Vec::with_capacity(len as usize);
        while (bytes.len() as u64) < len {
            bytes.extend_from_slice(&self.system.next_random().to_le_bytes());
        }
        bytes.truncate(len as usize);
        self.mem.write(buf, &bytes).or_fault(self)?;
        Ok(Val::Scalar(0))
    }
}

/// The float nearest to the decimal number `text` (`oofrt_parse_f64`, `oofrt_parse_f32`, `strtod`, `strtof`: rounded
/// once, directly to the type; `std` passes only valid numbers), 0 with the sign of the text if it has no nonzero
/// digit.
fn parse_float<F: std::str::FromStr + std::ops::Neg<Output = F> + Default>(text: &[u8]) -> F {
    let text = String::from_utf8_lossy(text);
    text.parse::<F>().unwrap_or_else(|_| if text.starts_with('-') { -F::default() } else { F::default() })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats_parse_correctly_rounded() {
        assert_eq!(parse_float::<f64>(b"0.1"), 0.1);
        assert_eq!(parse_float::<f64>(b"-2.5e3"), -2500.0);
        assert!(parse_float::<f64>(b"1e99999").is_infinite());
        assert!(parse_float::<f64>(b"-0").is_sign_negative());
        // rounded once, to the nearest `f32` (not through `f64`)
        assert_eq!(parse_float::<f32>(b"1.0000000596046447753906250001").to_bits(), 0x3f80_0001);
    }

    #[test]
    fn helper_results_are_negative_codes() {
        assert_eq!(helper(Err(Code::NotFound)), Val::Scalar((-2i64) as u64));
        assert_eq!(helper(Ok(7)), Val::Scalar(7));
    }
}
