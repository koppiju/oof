//! Functions of the library that were removed or changed their signature. The type checker explains a call written the
//! old way with this table (`type_checker::retired`), the resolver a `use` that still names the function.

use crate::datastructures::span::Span;
use crate::utils::diag::{Diag, Fix};

/// A function of the library that was removed or whose signature changed.
pub(crate) struct Retired {
    /// the module that declares (or declared) it
    pub(crate) module: &'static str,
    pub(crate) name: &'static str,
    /// why a call written the old way fails: what replaced the function
    pub(crate) why: &'static str,
    pub(crate) change: Change,
}

/// How a function of the library changed.
pub(crate) enum Change {
    /// it was replaced by the function of the same module with this name, which takes the same arguments
    Renamed(&'static str),
    /// it takes other arguments or returns another result; `hint` says how a call is written now
    Signature { hint: &'static str },
    /// it was removed; `hint` says what to write instead, with `{}` for the module prefix of the call (`fp::`)
    Removed { hint: &'static str },
}

/// The typed heap of `sal.heap` (D229) and the typed raw memory operations of `cix.mem` (D231) replaced their
/// byte-level functions; `std.random` and `std.time` have one name for each thing (D-2026-12-29g).
const RETIRED: &[Retired] = &[
    Retired {
        module: "cix.float",
        name: "mul_add",
        why: MUL_ADD_WHY,
        change: Change::Removed { hint: "write `{}fma(a, b, c)` to round once, or `a * b + c` to round twice" },
    },
    Retired {
        module: "sal.heap",
        name: "free",
        why: "`sal.heap` is typed: `free(#own u8 p)` was replaced by `dealloc[T](#own T p)`, which gives back a block \
              of any element type",
        change: Change::Renamed("dealloc"),
    },
    Retired {
        module: "sal.heap",
        name: "alloc",
        why: "`sal.heap` is typed: `alloc[T](usize count)` takes a number of elements of type `T` (no size and \
              alignment in bytes), returns `#own T` and fails with `HeapErr::OutOfMemory` instead of returning \
              `none`",
        change: Change::Signature {
            hint: "allocate `count` elements with `unsafe heap::alloc[T](count)!` (or handle the error with `catch`)",
        },
    },
    Retired {
        module: "sal.heap",
        name: "realloc",
        why: "`sal.heap` is typed: `realloc[T](&mut #own T p, usize count)` resizes the block in place through a \
              link to the owning pointer and fails with `HeapErr::OutOfMemory`, leaving `p` unchanged; it returns \
              no block and no flag",
        change: Change::Signature { hint: "resize with `unsafe heap::realloc(&mut p, count)!` and keep using `p`" },
    },
    Retired {
        module: "cix.mem",
        name: "copy",
        why: "`cix.mem` is typed: `copy[T](#mut T dst, #T src, usize count)` copies `count` values of type `T` (not \
              bytes) between pointers to the same element type",
        change: Change::Signature { hint: MEM_HINT },
    },
    Retired {
        module: "cix.mem",
        name: "move",
        why: "`cix.mem` is typed: `move[T](#mut T dst, #T src, usize count)` moves `count` values of type `T` (not \
              bytes) between pointers to the same element type",
        change: Change::Signature { hint: MEM_HINT },
    },
    Retired {
        module: "cix.mem",
        name: "set",
        why: "`cix.mem` is typed: `set[T](#mut T dst, u8 byte, usize count)` sets every byte of `count` values of type \
              `T` (not `count` bytes)",
        change: Change::Signature { hint: MEM_HINT },
    },
    Retired {
        module: "std.random",
        name: "u64_value",
        why: "`random::u64_value()` is now `random::next()`, like `next` of the generator `Rng`",
        change: Change::Renamed("next"),
    },
    Retired {
        module: "std.random",
        name: "try_u64_value",
        why: "`random::try_u64_value()` is now `random::try_next()`, like `next` of the generator `Rng`",
        change: Change::Renamed("try_next"),
    },
    Retired {
        module: "std.time",
        name: "unix_secs",
        why: "`time::unix_secs()` was removed: the date and time `time::now()` has the method `unix_secs`",
        change: Change::Renamed("now().unix_secs"),
    },
    Retired {
        module: "std.time",
        name: "unix_nanos",
        why: "`time::unix_nanos()` was removed: the date and time `time::now()` has the method `unix_nanos`",
        change: Change::Renamed("now().unix_nanos"),
    },
    Retired {
        module: "std.thread",
        name: "serial",
        why: "`thread::serial()` was removed: a serial executor is created by its constructor, `Serial()`",
        change: Change::Renamed("Serial"),
    },
    Retired {
        module: "std.thread",
        name: "pool",
        why: "`thread::pool(n)` was removed: a pool of threads is created by its constructor, `Pool(n)`",
        change: Change::Renamed("Pool"),
    },
];

/// Why `mul_add` of the floating point types is not found.
pub(crate) const MUL_ADD_WHY: &str = "`mul_add` was removed: whether it rounded once or twice depended on the processor and the \
                           optimizer, so the same arguments could give two different results";

/// How a call of a function of `cix.mem` is written now.
const MEM_HINT: &str = "pass pointers to the elements (`#own T` and `#mut T` lend themselves where `#T` is expected) \
                        and count elements, not bytes; for raw bytes, convert both pointers with `as #u8`";

/// The entry of the function `name` of the module named `module`.
pub(crate) fn retired(module: &str, name: &str) -> Option<&'static Retired> {
    RETIRED.iter().find(|r| r.module == module && r.name == name)
}

/// `d`, the error of a `use` that names the item `name` (written at `span`), which `module` does not have, with why it is
/// gone and what to write instead; `Err(d)` unchanged if the module never had it.
pub(super) fn explain_import(d: Diag, module: &str, name: &str, span: Span) -> Result<Diag, Diag> {
    let Some(r) = retired(module, name) else { return Err(d) };
    Ok(match r.change {
        // (some replacements are calls, `now().unix_secs`: there is nothing to import under that name)
        Change::Renamed(new) if new.contains('.') => d.note(r.why),
        Change::Renamed(new) => d.note(r.why).fix(Fix::replace(format!("import `{new}`"), span, new)),
        Change::Removed { hint } => d.note(r.why).hint(hint.replace("{}", "")),
        Change::Signature { .. } => d.note(r.why),
    })
}
