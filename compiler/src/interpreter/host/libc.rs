//! The part of the C library the interpreter offers to a program's own `extern "C"` declarations: the memory and
//! string functions (`memset`, `memcpy`, `memcmp`, `strlen`, `strtol`, ...), `abs`, the heap (`malloc`, `free`, ...),
//! `qsort` (which calls back into the program), and `write` and `close` on the standard streams. They work on the
//! interpreter's memory, so a wrong pointer stops the run as undefined behaviour instead of corrupting memory. Every
//! other foreign function cannot run in the interpreter.

use crate::interpreter::eval::{Machine, OrFault};
use crate::interpreter::host::Stream;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::interpreter::values::Val;

/// The functions [`Machine::call_libc`] implements, for the message of the others.
pub(crate) const OFFERED: &str = "abs, labs, llabs, malloc, calloc, realloc, free, memset, memcpy, memmove, memcmp, \
                                  memchr, strlen, strcmp, strncmp, strtol, strtoul, qsort, write, close";

/// `-1`, the failure of `write` and `close`.
const FAILED: u64 = u64::MAX;

/// The standard streams a program has closed (`close(0..=2)`) and the first failed write of the `try_` prints.
#[derive(Debug, Default)]
pub(crate) struct Streams {
    closed: [bool; 3],
    /// the first write error of the `try_` prints since `oofrt_console_print_error` last read it (`-code`), or 0
    pub(crate) print_error: i64,
}

impl Streams {
    /// Whether the standard stream `fd` (0, 1 or 2) has been closed.
    pub(crate) fn is_closed(&self, fd: u64) -> bool {
        self.closed.get(fd as usize).copied().unwrap_or(false)
    }
}

impl<'a> Machine<'a> {
    /// Calls the C library function `name` with the arguments `arg(i)`, if the interpreter offers it.
    pub(crate) fn call_libc(&mut self, name: &str, arg: &dyn Fn(usize) -> u64) -> Option<Run<Val>> {
        let p = |i: usize| Addr(arg(i));
        Some(match name {
            "abs" => Ok(Val::Scalar(u64::from((arg(0) as i32).unsigned_abs()))),
            "labs" | "llabs" => Ok(Val::Scalar((arg(0) as i64).unsigned_abs())),
            "malloc" => self.heap_alloc(arg(0)),
            "calloc" => match arg(0).checked_mul(arg(1)) {
                Some(n) => self.heap_alloc(n),
                None => Ok(Val::addr(Addr::NULL)),
            },
            "realloc" => self.heap_realloc(p(0), arg(1)),
            "free" => self.heap_free(p(0)),
            "memset" => match self.mem.write_slice(p(0), arg(2)) {
                Ok(bytes) => {
                    bytes.fill(arg(1) as u8);
                    Ok(Val::addr(p(0)))
                }
                Err(fault) => Err(self.fault(fault)),
            },
            "memcpy" | "memmove" => self.mem.copy(p(0), p(1), arg(2)).or_fault(self).map(|()| Val::addr(p(0))),
            "memcmp" => self.memcmp(p(0), p(1), arg(2)),
            "memchr" => self.memchr(p(0), arg(1) as u8, arg(2)),
            "strlen" => self.c_string(p(0)).map(|s| Val::Scalar(s.len() as u64)),
            "strcmp" => self.strncmp(p(0), p(1), u64::MAX),
            "strncmp" => self.strncmp(p(0), p(1), arg(2)),
            "strtol" => self.strtol(p(0), p(1), arg(2) as u32, true),
            "strtoul" => self.strtol(p(0), p(1), arg(2) as u32, false),
            "qsort" => self.qsort(p(0), arg(1), arg(2), p(3)),
            "write" => self.libc_write(arg(0), p(1), arg(2)),
            "close" => Ok(self.libc_close(arg(0) as i32)),
            _ => return None,
        })
    }

    /// The bytes of the zero-terminated string at `s`, without the zero.
    pub(super) fn c_string(&self, s: Addr) -> Run<Vec<u8>> {
        let mut bytes = Vec::new();
        loop {
            let b = self.mem.read(s.offset_by(bytes.len() as u64), 1).or_fault(self)?[0];
            if b == 0 {
                return Ok(bytes);
            }
            bytes.push(b);
        }
    }

    /// `memcmp(a, b, n)`: the sign of the first difference of the `n` bytes.
    fn memcmp(&self, a: Addr, b: Addr, n: u64) -> Run<Val> {
        let (x, y) = (self.mem.read(a, n).or_fault(self)?, self.mem.read(b, n).or_fault(self)?);
        Ok(c_int(x.cmp(y) as i64))
    }

    /// `strncmp(a, b, n)`: the sign of the first difference of the strings, comparing at most `n` bytes.
    fn strncmp(&self, a: Addr, b: Addr, n: u64) -> Run<Val> {
        for i in 0..n {
            let x = self.mem.read(a.offset_by(i), 1).or_fault(self)?[0];
            let y = self.mem.read(b.offset_by(i), 1).or_fault(self)?[0];
            if x != y || x == 0 {
                return Ok(c_int(x.cmp(&y) as i64));
            }
        }
        Ok(c_int(0))
    }

    /// `memchr(s, c, n)`: the address of the first byte `c` among the `n` bytes at `s`, or null.
    fn memchr(&self, s: Addr, c: u8, n: u64) -> Run<Val> {
        let bytes = self.mem.read(s, n).or_fault(self)?;
        Ok(Val::addr(bytes.iter().position(|b| *b == c).map_or(Addr::NULL, |i| s.offset_by(i as u64))))
    }

    /// `strtol(s, end, base)` (`strtoul` if not `signed`): the number at the start of `s` after white space, clamped
    /// to the range of the result; `*end` (if not null) is set past the digits read, or to `s` if there are none.
    fn strtol(&mut self, s: Addr, end: Addr, base: u32, signed: bool) -> Run<Val> {
        let text = self.c_string(s)?;
        let (value, used) = parse_c_integer(&text, base, signed);
        if !end.is_null() {
            self.mem.write_uint(end, 8, s.offset_by(used as u64).0).or_fault(self)?;
        }
        Ok(Val::Scalar(value))
    }

    /// `qsort(base, n, size, compare)`: sorts the `n` elements of `size` bytes at `base` by calling the program's
    /// function `compare` (an insertion sort: stable and with few calls on the short arrays of tests).
    fn qsort(&mut self, base: Addr, n: u64, size: u64, compare: Addr) -> Run<Val> {
        let compare = self.mem.function(compare).or_fault(self)?;
        let at = |i: u64| base.offset_by(i * size);
        for i in 1..n {
            let mut j = i;
            while j > 0 {
                let (order, _) = self.call_nested(compare, vec![Val::addr(at(j - 1)), Val::addr(at(j))], None)?;
                if order.bits() as i32 <= 0 {
                    break;
                }
                let (left, right) = (self.mem.read(at(j - 1), size).or_fault(self)?.to_vec(), self.mem.read(at(j), size).or_fault(self)?.to_vec());
                self.mem.write(at(j - 1), &right).or_fault(self)?;
                self.mem.write(at(j), &left).or_fault(self)?;
                j -= 1;
            }
        }
        Ok(Val::Zst)
    }

    /// `write(fd, buf, n)` on standard output or error: the number of bytes written, -1 for another descriptor or a
    /// closed stream.
    fn libc_write(&mut self, fd: u64, buf: Addr, n: u64) -> Run<Val> {
        let stream = match fd {
            1 => Stream::Stdout,
            2 => Stream::Stderr,
            _ => return Ok(Val::Scalar(FAILED)),
        };
        if self.streams.is_closed(fd) {
            return Ok(Val::Scalar(FAILED));
        }
        let bytes = self.mem.read(buf, n).or_fault(self)?.to_vec();
        self.host.write(stream, &bytes);
        Ok(Val::Scalar(n))
    }

    /// `close(fd)`: closes a standard stream (later writes to it fail) or a file of the program's file system; 0, or
    /// -1 if `fd` is not open.
    fn libc_close(&mut self, fd: i32) -> Val {
        let closed = match fd {
            0..=2 => !std::mem::replace(&mut self.streams.closed[fd as usize], true),
            _ => self.files.close(fd).is_ok(),
        };
        Val::Scalar(if closed { 0 } else { FAILED })
    }
}

/// The C `int` with the value `v`.
fn c_int(v: i64) -> Val {
    Val::Scalar(v as i32 as u32 as u64)
}

/// The integer `strtol` (`strtoul` if not `signed`) reads at the start of `text` in `base` (0: by its prefix, `0x`
/// hexadecimal, `0` octal, else decimal), and the number of bytes it used (0 if there are no digits).
fn parse_c_integer(text: &[u8], base: u32, signed: bool) -> (u64, usize) {
    let mut i = text.iter().take_while(|b| b.is_ascii_whitespace()).count();
    let negative = text.get(i) == Some(&b'-');
    if matches!(text.get(i), Some(b'-' | b'+')) {
        i += 1;
    }
    let hex_prefix = text.get(i) == Some(&b'0')
        && matches!(text.get(i + 1), Some(b'x' | b'X'))
        && text.get(i + 2).is_some_and(u8::is_ascii_hexdigit);
    let base = match base {
        0 if hex_prefix => 16,
        0 if text.get(i) == Some(&b'0') => 8,
        0 => 10,
        b => b,
    };
    if base == 16 && hex_prefix {
        i += 2;
    }
    let start = i;
    let mut magnitude: u128 = 0;
    while let Some(d) = text.get(i).and_then(|b| (*b as char).to_digit(36)).filter(|d| *d < base) {
        magnitude = (magnitude * u128::from(base) + u128::from(d)).min(u128::from(u64::MAX) + 1);
        i += 1;
    }
    if i == start {
        return (0, 0);
    }
    let value = if signed {
        let limit = if negative { 1u128 << 63 } else { (1u128 << 63) - 1 };
        let m = magnitude.min(limit) as i128;
        (if negative { -m } else { m }) as i64 as u64
    } else {
        let m = magnitude.min(u128::from(u64::MAX)) as u64;
        if negative { m.wrapping_neg() } else { m }
    };
    (value, i)
}

#[cfg(test)]
mod tests {
    use super::parse_c_integer;

    #[test]
    fn integers_are_read_as_strtol_reads_them() {
        assert_eq!(parse_c_integer(b"  42abc", 10, true), (42, 4));
        assert_eq!(parse_c_integer(b"-17", 10, true), (-17i64 as u64, 3));
        assert_eq!(parse_c_integer(b"0x1F", 0, true), (31, 4));
        assert_eq!(parse_c_integer(b"0x", 16, true), (0, 1));
        assert_eq!(parse_c_integer(b"017", 0, true), (15, 3));
        assert_eq!(parse_c_integer(b"zz", 10, true), (0, 0));
        assert_eq!(parse_c_integer(b"99999999999999999999", 10, true), (i64::MAX as u64, 20));
        assert_eq!(parse_c_integer(b"-99999999999999999999", 10, true), (i64::MIN as u64, 21));
    }
}
