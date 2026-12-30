//! Functions of the library that were removed or changed their signature: a call written the old way is an error
//! that says what replaced the function and how the call is written now, with a fix where only the name changed.
//!
//! The table lists the functions by module and name; the type checker consults it when a call names a function a
//! module no longer has ([`Checker::retired_rename_hint`]) and when a call of a changed function fails to check
//! ([`Checker::note_changed_signature`]). Renamed and removed methods of the integer types have tables of their
//! own ([`Checker::former_int_method`]), consulted when a method call finds no method.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Fix};

/// A function of the library that was removed or whose signature changed.
struct Retired {
    /// the module that declares (or declared) it
    module: &'static str,
    name: &'static str,
    /// why a call written the old way fails: what replaced the function
    why: &'static str,
    change: Change,
}

/// How a function of the library changed.
enum Change {
    /// it was replaced by the function of the same module with this name, which takes the same arguments
    Renamed(&'static str),
    /// it takes other arguments or returns another result; `hint` says how a call is written now
    Signature { hint: &'static str },
}

/// The typed heap of `sal.heap` (D229) and the typed raw memory operations of `cix.mem` (D231) replaced their
/// byte-level functions; `std.random` and `std.time` have one name for each thing (D-2026-12-29g).
const RETIRED: &[Retired] = &[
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

/// The methods of the integer types (`std.num`) that were renamed, by their old names: the methods that return `none`
/// instead of panicking follow the `try_` convention of the library (D-2026-12-17c).
const RENAMED_INT_METHODS: &[(&str, &str)] = &[
    ("checked_add", "try_add"),
    ("checked_sub", "try_sub"),
    ("checked_mul", "try_mul"),
    ("checked_neg", "try_neg"),
    ("checked_div", "try_div"),
    ("checked_rem", "try_rem"),
    ("checked_shl", "try_shl"),
    ("checked_shr", "try_shr"),
    ("checked_abs", "try_abs"),
    ("checked_pow", "try_pow"),
];

/// The methods of the integer types (`std.num`) that were removed, each with what is written now for `x.name(y)`: their
/// result carried the wrapped value, which is easily taken for the exact one.
const REMOVED_INT_METHODS: &[(&str, &str)] = &[
    ("overflowing_add", "arith::add_overflow(x, y)` (`use cix.arith`)"),
    ("overflowing_sub", "arith::sub_overflow(x, y)` (`use cix.arith`)"),
    ("overflowing_mul", "arith::mul_overflow(x, y)` (`use cix.arith`)"),
    ("overflowing_pow", "x.wrapping_pow(y)` for the wrapped power"),
];

/// Why a removed method of the integer types is not found.
const REMOVED_INT_METHOD_WHY: &str = "the `overflowing_` methods of the integer types were removed: the `value` of \
                                      their result was the wrapped one, which looks like the exact result";

/// The method of every slice that text does not have: `copy` of `std.str` does the same.
const NOT_ON_TEXT: &str = "to_array";

/// The methods of text (`std.str`) that were removed, each with what is written now: text has the methods of every slice
/// for a single element.
const REMOVED_TEXT_METHODS: &[(&str, &str)] = &[
    ("find_char", "`t.index_of(&c)`, or `t.position(\":\")` for a text"),
    ("rfind_char", "`t.last_index_of(&c)`"),
];

/// Why a renamed method of the integer types is not found.
const RENAMED_INT_METHOD_WHY: &str = "the methods of the integer types that return `none` instead of panicking were \
                                      renamed after the `try_` convention of the standard library: `checked_add` is \
                                      `try_add` now, and so on for every `checked_` method";

/// How a call of a function of `cix.mem` is written now.
const MEM_HINT: &str = "pass pointers to the elements (`#own T` and `#mut T` lend themselves where `#T` is expected) \
                        and count elements, not bytes; for raw bytes, convert both pointers with `as #u8`";

impl Checker<'_> {
    /// The entry of [`RETIRED`] for the function `name` of the module named `module`.
    fn retired(module: &str, name: &str) -> Option<&'static Retired> {
        RETIRED.iter().find(|r| r.module == module && r.name == name)
    }

    /// The renaming of the call path `path` if it names a function its module replaced by another one; `None` if it
    /// names no such function.
    pub(super) fn retired_rename(&self, path: &ast::Path) -> Option<Rename> {
        let [prefix @ .., last] = path.segments.as_slice() else { return None };
        if prefix.is_empty() {
            return None;
        }
        let module_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let Some(Binding::Module(m)) = self.program.resolve_path(self.module, &module_path) else { return None };
        let r = Self::retired(self.program.module(m).display_name(), &last.name)?;
        let Change::Renamed(new) = r.change else { return None };
        let prefix: String = prefix.iter().map(|s| format!("{}::", s.name)).collect();
        Some(Rename { why: r.why, callee: format!("{prefix}{new}") })
    }

    /// Adds why and how to the first error a call of `fs` emitted (the errors from index `before` on) if the called
    /// function changed its signature: the call is probably written the old way.
    pub(super) fn note_changed_signature(&mut self, fs: &[DefId], before: usize) {
        let [f] = fs else { return };
        let def = self.program.def(*f);
        let Some(r) = Self::retired(self.program.module(def.module).display_name(), &def.name) else { return };
        let Change::Signature { hint } = r.change else { return };
        if let Some(d) = self.diags.list.get_mut(before) {
            d.notes.push(r.why.to_string());
            d.notes.push(format!("hint: {hint}"));
        }
    }
}

impl Checker<'_> {
    /// `d`, the error that a value of type `ty` has no method `name`, with why and what to write instead if `name` is a
    /// method the integer types had: a fix renames a renamed one. `Err(d)` unchanged otherwise.
    pub(super) fn former_int_method(&mut self, d: Diag, ty: TyId, name: &ast::Ident) -> Result<Diag, Diag> {
        if !matches!(self.kind_of(ty), TyKind::Int(_)) {
            return Err(d);
        }
        let entry = |table: &[(&str, &'static str)]| table.iter().find(|(old, _)| *old == name.name).map(|(_, new)| *new);
        if let Some(new) = entry(RENAMED_INT_METHODS) {
            let fix = Fix::replace(format!("rename the method to `{new}`"), name.span, new.to_string());
            return Ok(d.note(RENAMED_INT_METHOD_WHY).fix(fix));
        }
        match entry(REMOVED_INT_METHODS) {
            Some(now) => Ok(d
                .note(REMOVED_INT_METHOD_WHY)
                .hint(format!("write `{now}, or `x.{}` for `none` on overflow", name.name.replace("overflowing", "try")))),
            None => Err(d),
        }
    }
}

impl Checker<'_> {
    /// `d`, the error that text has no method `name`, with what to write instead if text had it; `Err(d)` unchanged
    /// otherwise.
    pub(super) fn former_text_method(&self, d: Diag, name: &ast::Ident) -> Result<Diag, Diag> {
        if name.name == NOT_ON_TEXT {
            let fix = Fix::replace("write `copy`", name.span, "copy");
            return Ok(d.note("a copy of a text is made with `copy`; `to_array` copies the elements of other slices").fix(fix));
        }
        match REMOVED_TEXT_METHODS.iter().find(|(old, _)| *old == name.name) {
            Some((old, now)) => Ok(d
                .note(format!("`{old}` was removed: text has the methods of every slice for a single element"))
                .hint(format!("write {now}"))),
            None => Err(d),
        }
    }

    /// Whether the method or function `name` of a slice impl of the library is left out for the type `ty`: a text has
    /// one name for its copy. (Generic code calls the method on a slice `[]T`, so it works for text too.)
    pub(super) fn left_out_for_text(&mut self, ty: TyId, name: &str) -> bool {
        name == NOT_ON_TEXT && self.is_text(ty)
    }

    /// Adds to the first error of a call of the method `name` on a value of type `ty` (the errors from index `before`
    /// on) that `find` with a text is `position` now: `find` takes a function, on text as on every slice.
    pub(super) fn note_text_find(&mut self, ty: TyId, name: &ast::Ident, args: &[ast::Arg], before: usize) {
        let takes_fn = matches!(args, [arg] if matches!(arg.value.kind, ast::ExprKind::Lambda { .. }));
        if name.name != "find" || takes_fn || self.diags.list.len() == before || !self.is_text(ty) {
            return;
        }
        let fix = Fix::replace("rename the method to `position`", name.span, "position");
        let d = self.diags.list.remove(before);
        let why = "`find` returns the first element for which a function holds; the position of a text in a text is \
                   returned by `position`";
        self.diags.list.insert(before, d.note(why).fix(fix));
    }
}

/// A call of a removed function that is written with the name of its replacement.
pub(super) struct Rename {
    /// what replaced the removed function
    why: &'static str,
    /// the call path of the replacement, with the module prefix as written (`heap::dealloc`)
    callee: String,
}

impl Rename {
    /// `d`, the error about the unknown function written at `span`, with why it is gone and the fix that renames it.
    pub(super) fn explain(self, d: Diag, span: Span) -> Diag {
        let title = format!("rename the call to `{}`", self.callee);
        d.note(self.why).fix(Fix::replace(title, span, self.callee))
    }
}
