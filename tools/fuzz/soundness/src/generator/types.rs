//! The typed subset of oof the generator produces: types, struct/enum declarations and function signatures.

use std::fmt;

/// A type of the generated subset.
///
/// Invariants kept by the generator: `Owner` wraps a `Struct`; `Opt` wraps an `Owner` or a `Link`; `Buf` holds
/// `Int`, owners or links; `Slice` holds `Int`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Int,
    Bool,
    Struct(usize),
    Enum(usize),
    /// `*mut T`: the generated programs only use owners of mutable targets
    Owner(Box<Ty>),
    /// `?T`
    Opt(Box<Ty>),
    /// `&T` (`false`) / `&mut T` (`true`)
    Link(bool, Box<Ty>),
    /// `*[T]`
    Buf(Box<Ty>),
    /// `&[T]` / `&mut [T]`
    Slice(bool, Box<Ty>),
    /// a shared-mutable `i32` (`sync i32 x`): only accessed in `lock` blocks
    Sync,
}

impl Ty {
    pub fn owner(t: Ty) -> Ty {
        Ty::Owner(Box::new(t))
    }

    pub fn opt(t: Ty) -> Ty {
        Ty::Opt(Box::new(t))
    }

    pub fn link(mutable: bool, t: Ty) -> Ty {
        Ty::Link(mutable, Box::new(t))
    }

    pub fn buf(t: Ty) -> Ty {
        Ty::Buf(Box::new(t))
    }

    pub fn slice(mutable: bool, t: Ty) -> Ty {
        Ty::Slice(mutable, Box::new(t))
    }

    /// The type of a part of a frozen value: its mutable links and slices only read.
    pub fn frozen(self) -> Ty {
        match self {
            Ty::Link(_, t) => Ty::Link(false, t),
            Ty::Slice(_, t) => Ty::Slice(false, t),
            Ty::Opt(t) => Ty::opt(t.frozen()),
            t => t,
        }
    }

    /// Copy types are duplicated by transfers; every other type is moved.
    pub fn is_copy(&self) -> bool {
        match self {
            Ty::Int | Ty::Bool | Ty::Link(..) | Ty::Slice(..) => true,
            Ty::Opt(inner) => inner.is_copy(),
            Ty::Struct(_) | Ty::Enum(_) | Ty::Owner(_) | Ty::Buf(_) | Ty::Sync => false,
        }
    }

    /// The struct a value of this type gives field access to (through owners and links), if any.
    pub fn struct_behind(&self) -> Option<usize> {
        match self {
            Ty::Struct(s) => Some(*s),
            Ty::Owner(t) | Ty::Link(_, t) => t.struct_behind(),
            _ => None,
        }
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Int | Ty::Sync => write!(f, "i32"),
            Ty::Bool => write!(f, "u1"),
            Ty::Struct(s) => write!(f, "{}", struct_name(*s)),
            Ty::Enum(e) => write!(f, "{}", enum_name(*e)),
            Ty::Owner(t) => write!(f, "*mut {t}"),
            Ty::Opt(t) => write!(f, "?{t}"),
            Ty::Link(false, t) => write!(f, "&{t}"),
            Ty::Link(true, t) => write!(f, "&mut {t}"),
            Ty::Buf(t) => write!(f, "[{t}]"),
            Ty::Slice(false, t) => write!(f, "[]{t}"),
            Ty::Slice(true, t) => write!(f, "[]mut {t}"),
        }
    }
}

pub fn struct_name(s: usize) -> String {
    format!("S{s}")
}

pub fn enum_name(e: usize) -> String {
    format!("E{e}")
}

/// A struct declaration. Field 0 is always `i32 v`, which destructors and prints read and which is never moved.
#[derive(Debug, Clone)]
pub struct StructDef {
    pub fields: Vec<(String, Ty)>,
    pub has_drop: bool,
}

/// The variants of a generated enum: `A(i32)`, `B(*S)`, `C` and, if `linked`, `D(&S)`.
#[derive(Debug, Clone)]
pub struct EnumDef {
    /// the struct owned by the payload of variant `B`
    pub owned: usize,
    /// the struct the payload of variant `D` links to
    pub linked: Option<usize>,
    pub has_drop: bool,
}

/// The global variables of a generated program.
#[derive(Debug, Clone, Default)]
pub struct Globals {
    /// `i32 FZ_K`: immutable, a link to it is valid forever
    pub constant: bool,
    /// `sync i64 fz_shared`: of a type no other variable has, so that no remaining check on an `i32` keeps its lock
    pub shared: bool,
    /// `@tls mut ?*mut S fz_slot`: owns heap storage that no local owns
    pub slot: Option<usize>,
    /// `sync FzWorld fz_world`: a shared value whose parts are locked by inner locks (D142)
    pub world: bool,
}

pub const CONSTANT: &str = "FZ_K";
pub const SHARED: &str = "fz_shared";
pub const SLOT: &str = "fz_slot";

/// The receiver of a method: `.m()` (shared) or `mut.m()` (exclusive).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Receiver {
    pub of_struct: usize,
    pub mutable: bool,
}

/// The signature of a generated function or method.
#[derive(Debug, Clone)]
pub struct FnSig {
    pub name: String,
    /// name, type, declared `mut`
    pub params: Vec<(String, Ty, bool)>,
    /// `None` is `u0`
    pub ret: Option<Ty>,
    /// may fail with an error of the program's error type
    pub fallible: bool,
    pub receiver: Option<Receiver>,
}

impl FnSig {
    /// The declaration line without the body, e.g. `&S0 f1(&mut S1 p0, i32 p1) !Err`.
    pub fn header(&self) -> String {
        let ret = self.ret.as_ref().map_or("u0".to_string(), Ty::to_string);
        let params: Vec<String> =
            self.params.iter().map(|(n, t, m)| format!("{}{t} {n}", if *m { "mut " } else { "" })).collect();
        let recv = match self.receiver {
            Some(Receiver { mutable: true, .. }) => "mut.",
            Some(Receiver { mutable: false, .. }) => ".",
            None => "",
        };
        let err = if self.fallible { " !Err" } else { "" };
        format!("{ret} {recv}{}({}){err}", self.name, params.join(", "))
    }
}
