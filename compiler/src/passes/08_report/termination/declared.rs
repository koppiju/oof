//! What the functions of a program declare about halting (D-2026-12-13b): `@halts`, `@halts(input)`, `@diverges`, the return type
//! `never`; and which functions belong to the program itself.

use crate::datastructures::capabilities::Capability;
use crate::datastructures::dependencies::package_of;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FnSig;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::items::def_module;

/// The declarations of the functions of a program.
#[derive(Clone, Copy)]
pub(super) struct Declared<'d> {
    tcx: &'d TyCx<'d>,
}

impl<'d> Declared<'d> {
    pub fn new(tcx: &'d TyCx<'d>) -> Declared<'d> {
        Declared { tcx }
    }

    fn sig(&self, f: DefId) -> Option<&'d FnSig> {
        self.tcx.typed.fns.get(&f)
    }

    /// Whether `f` promises to halt: it is declared `@halts`, or it is a lambda converted to a `@halts` function
    /// type.
    pub fn halts(&self, f: DefId) -> bool {
        self.sig(f).is_some_and(|s| s.caps.caps.contains(Capability::Halts))
    }

    /// Where `f` is declared `@halts` (nowhere for a lambda that promises it by its type).
    pub fn halts_attr(&self, f: DefId) -> Option<Span> {
        self.sig(f).and_then(|s| s.caps.attr(Capability::Halts))
    }

    /// The `@halts` trait member that `f` implements, which makes it `@halts` without an attribute of its own, with
    /// where the member is declared `@halts`.
    pub fn halts_member(&self, f: DefId) -> Option<(DefId, Span)> {
        self.sig(f).and_then(|s| s.caps.halts_member)
    }

    /// Where `f` is declared `@diverges`.
    pub fn diverges(&self, f: DefId) -> Option<Span> {
        self.sig(f).and_then(|s| s.diverges)
    }

    /// Where `f` is declared `@halts(input)`: it halts once its inputs arrive.
    pub fn halts_input(&self, f: DefId) -> Option<Span> {
        self.sig(f).and_then(|s| s.caps.halts_input)
    }

    /// Whether `f` says whether it halts: `@halts`, `@halts(input)` or `@diverges`.
    pub fn says(&self, f: DefId) -> bool {
        self.halts(f) || self.halts_input(f).is_some() || self.diverges(f).is_some()
    }

    /// Whether `f` has the return type `never`.
    pub fn never(&self, f: DefId) -> bool {
        self.sig(f).is_some_and(|s| matches!(self.tcx.kind(s.ret), TyKind::Never))
    }

    /// Whether `f` is a foreign function.
    pub fn foreign(&self, f: DefId) -> bool {
        self.sig(f).is_some_and(|s| s.is_extern)
    }
}

/// Whose code a function is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Group {
    /// the package's own modules (the program being compiled)
    Program,
    Dependencies,
    Std,
}

impl Group {
    /// The group of the function `f`.
    pub fn of(program: &Program, f: DefId) -> Group {
        let name = &program.module(def_module(program, f)).name;
        match () {
            _ if program.module(def_module(program, f)).is_library() => Group::Std,
            _ if package_of(name).is_some() => Group::Dependencies,
            _ => Group::Program,
        }
    }

    /// The name of the group in the counts of the report.
    pub fn name(self) -> &'static str {
        match self {
            Group::Program => "program",
            Group::Dependencies => "dependencies",
            Group::Std => "std",
        }
    }
}
