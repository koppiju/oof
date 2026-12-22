//! Functions of the library that were removed or changed their signature: a call written the old way is an error
//! that says what replaced the function and how the call is written now, with a fix where only the name changed.
//!
//! The table lists the functions by module and name; the type checker consults it when a call names a function a
//! module no longer has ([`Checker::retired_rename_hint`]) and when a call of a changed function fails to check
//! ([`Checker::note_changed_signature`]).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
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
/// byte-level functions.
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
              alignment in bytes), returns `#own T` and fails with `HeapErr::OUT_OF_MEMORY` instead of returning \
              `none`",
        change: Change::Signature {
            hint: "allocate `count` elements with `unsafe heap::alloc[T](count)!` (or handle the error with `catch`)",
        },
    },
    Retired {
        module: "sal.heap",
        name: "realloc",
        why: "`sal.heap` is typed: `realloc[T](&mut #own T p, usize count)` resizes the block in place through a \
              link to the owning pointer and fails with `HeapErr::OUT_OF_MEMORY`, leaving `p` unchanged; it returns \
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
];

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
