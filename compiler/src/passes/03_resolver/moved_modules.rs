//! The modules of the library that are part of another module now (D-2026-12-29g): the error of a `use` that still
//! names one says where its contents are.

use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::utils::diag::Diag;

/// The former modules, each with the module it is part of now, and how a program is adapted.
const MOVED: &[(&str, &str, &str)] = &[
    ("std.fs.path", "std.fs", "write `use std.fs::{ Path }`"),
    ("std.slice", "std.array", "remove this `use`: the methods of arrays and slices need none"),
    ("std.string", "std.str", "remove this `use`: the methods of texts need none"),
];

/// The error of the `use` at `span` in `module` that names the former module `name`; `None` if `name` was never one.
pub(super) fn moved(name: &str, module: ModuleId, span: Span) -> Option<Diag> {
    let (_, into, hint) = MOVED.iter().find(|(old, ..)| *old == name)?;
    let d = Diag::error(module, span, format!("there is no module '{name}'"))
        .label(module, span, format!("now part of '{into}'"))
        .note(format!("`{name}` is now part of `{into}`"))
        .hint(*hint);
    Some(d)
}
