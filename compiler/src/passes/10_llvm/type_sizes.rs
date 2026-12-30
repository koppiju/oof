//! The size limit of types: a value occupies at most 2^60 - 1 bytes ([`Layout::MAX_SIZE`]). A program with a larger
//! type is rejected here, the one place that reports it.
//!
//! *Why a limit.* The size of a value in bits, every offset into it and the distance between two of its parts fit
//! a signed 64-bit integer; the C compiler, which compiles the C parts of every program, accepts no larger array.
//! The compiler relies on the limit: its own layouts add and multiply sizes in `u64` (they saturate above the
//! limit, [`super::layout::padded`]), debug information gives sizes in bits, and the overflow analyses take a fixed
//! array whose elements occupy memory to have at most `isize::MAX` elements (`hbc::length_bound::MAX_LEN`).
//!
//! *Which types.* The types of the variables (and temporaries) of every function and of the globals, with the types
//! they consist of: elements, fields, payloads, and the targets of owners, links and raw pointers. The sizes are
//! those of the layout the generated code uses, which depends on what hybrid borrow checking decided (headers, the
//! representation of links), so the check follows it. Of a type that is too large because of one of its parts,
//! only the part is reported.

use std::collections::HashMap;

use super::layout::{Layout, Layouts};
use crate::datastructures::ir::mir;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::{Cx, Diagnostics};
use crate::passes::hbc::HbcOutput;
use crate::passes::report::failures::Failures;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

/// Where a type is mentioned: a variable, a global, a field or a variant.
type At = (ModuleId, Span);

/// The errors for the types of the checked program that are larger than [`Layout::MAX_SIZE`].
pub(crate) fn check(program: &Program, typed: &Typed, bodies: &FxHashMap<DefId, mir::Body>, hbc: &HbcOutput) -> Vec<Diag> {
    let diagnostics = Diagnostics { stack: &hbc.stack, error_traces: false, failures: &Failures::default() };
    let cx = Cx::prepared(program, typed, bodies, (&hbc.ownership, &hbc.headers, &hbc.mirrors), diagnostics);
    let mut sizes = Sizes { cx: &cx, layouts: Layouts::default(), contains_too_large: HashMap::new(), diags: Vec::new() };
    let at = |def: DefId| (program.def(def).module, program.def(def).span);
    let mut globals: Vec<(DefId, TyId)> = typed.statics.iter().map(|(def, (ty, _))| (*def, *ty)).collect();
    globals.sort_by_key(|(def, _)| *def);
    for (def, ty) in globals {
        sizes.visit(ty, at(def));
    }
    let mut functions: Vec<DefId> = bodies.keys().copied().collect();
    functions.sort();
    for f in functions {
        let module = program.def(f).module;
        for local in &bodies[&f].locals {
            sizes.visit(local.ty, (module, local.span));
        }
    }
    sizes.diags
}

struct Sizes<'c, 'a> {
    cx: &'c Cx<'a>,
    layouts: Layouts,
    /// the types visited, with whether they or a type they consist of are too large
    contains_too_large: HashMap<TyId, bool>,
    diags: Vec<Diag>,
}

impl Sizes<'_, '_> {
    /// Whether `ty`, mentioned at `at`, or a type it consists of is too large; reports the innermost such types
    /// (each once, where it is met first).
    fn visit(&mut self, ty: TyId, at: At) -> bool {
        if let Some(known) = self.contains_too_large.get(&ty) {
            return *known;
        }
        // a type that contains itself (behind an owner or a link) is not too large by itself
        self.contains_too_large.insert(ty, false);
        let mut found = false;
        for (part, at) in self.parts(ty, at) {
            found |= self.visit(part, at);
        }
        let layout = self.layouts.repr(self.cx, ty).layout();
        if !found && layout.too_large() {
            self.diags.push(too_large(self.cx, ty, layout, at));
            found = true;
        }
        self.contains_too_large.insert(ty, found);
        found
    }

    /// The types `ty` consists of, with where they are mentioned: at the field or variant that names them, else
    /// where `ty` is.
    fn parts(&self, ty: TyId, at: At) -> Vec<(TyId, At)> {
        let program = self.cx.program;
        let named = |def: DefId| (program.def(def).module, program.def(def).span);
        match self.cx.kind(ty) {
            TyKind::Struct { def, .. } => {
                let fields = self.cx.typed.structs.get(def).map(|s| s.fields.as_slice()).unwrap_or_default();
                fields.iter().map(|f| (f.ty, named(f.def))).collect()
            }
            TyKind::Enum { def, .. } => {
                let variants = self.cx.typed.enums.get(def).map(|e| e.variants.as_slice()).unwrap_or_default();
                variants.iter().flat_map(|v| v.fields.iter().map(|f| (*f, named(v.def)))).collect()
            }
            TyKind::Result { ok, err } => vec![(*ok, at), (*err, at)],
            TyKind::Array { elem: t, .. }
            | TyKind::Optional(t)
            | TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Link { target: t, .. }
            | TyKind::Slice { elem: t, .. }
            | TyKind::Raw { target: t, .. }
            | TyKind::Future(t)
            | TyKind::Sync { inner: t, .. } => vec![(*t, at)],
            _ => Vec::new(),
        }
    }
}

/// The error for the type `ty` of the layout `layout`, which is too large, mentioned at `at`.
fn too_large(cx: &Cx, ty: TyId, layout: Layout, (module, span): At) -> Diag {
    // sizes saturate: the largest number stands for itself and for every size beyond it
    let needs = if layout.size == u64::MAX { format!("at least {} bytes", u64::MAX) } else { format!("{} bytes", layout.size) };
    Diag::error(module, span, format!("type is too large: `{}` needs {needs}", cx.ty_text(ty)))
        .note(format!(
            "a value occupies at most {} bytes (2^60 - 1), so that its size in bits fits a signed 64-bit integer",
            Layout::MAX_SIZE
        ))
        .hint("use fewer elements")
}
