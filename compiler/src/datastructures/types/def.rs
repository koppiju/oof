//! Definitions: every named entity of a program (items, fields, variants, modules).

use crate::datastructures::span::Span;

/// A named definition of the program (item, field, variant, member, ...): an index into [`Defs`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefId(pub u32);

/// A module of the program, by its index in the program's module list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct ModuleId(pub u32);

/// What a definition is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefKind {
    Module,
    Struct,
    Field,
    Enum,
    Variant,
    Fn,
    /// a method or associated function inside an `impl`
    AssocFn,
    Static,
    Trait,
    Impl,
    /// a type created by `ext`
    Extension,
    /// another name for a type (`use <type> as Name`, D150)
    TypeAlias,
    /// a union enum (`enum X = A | B`, D234): an enum whose variants are those of its members
    UnionEnum,
    /// a primitive type (`u8`, `u1`, ...)
    Primitive,
    /// the default value of a parameter or field (`T name = value`), named like it; its parent is the function,
    /// struct or variant
    Default,
}

impl DefKind {
    /// The kind with an article, as diagnostics name it: `a struct`, `an enum variant`, ...
    pub fn described(self) -> &'static str {
        match self {
            DefKind::Module => "a module",
            DefKind::Struct => "a struct",
            DefKind::Field => "a field",
            DefKind::Enum | DefKind::UnionEnum => "an enum",
            DefKind::Variant => "an enum variant",
            DefKind::Fn | DefKind::AssocFn => "a function",
            DefKind::Static => "a global variable",
            DefKind::Trait => "a trait",
            DefKind::Impl => "an impl",
            DefKind::Extension => "an extension type",
            DefKind::TypeAlias => "a type alias",
            DefKind::Primitive => "a primitive type",
            DefKind::Default => "a default value",
        }
    }
}

/// A named definition: its kind, name, module and source location.
#[derive(Debug, Clone)]
pub struct Def {
    pub kind: DefKind,
    pub name: String,
    pub module: ModuleId,
    /// enclosing definition (the struct of a field, the enum of a variant, the impl of a method, ...)
    pub parent: Option<DefId>,
    pub is_pub: bool,
    pub span: Span,
}

/// All definitions of a program, indexed by `DefId`.
#[derive(Debug, Clone, Default)]
pub struct Defs {
    defs: Vec<Def>,
}

impl Defs {
    /// Adds the definition `def` and returns its id.
    pub fn add(&mut self, def: Def) -> DefId {
        self.defs.push(def);
        DefId(self.defs.len() as u32 - 1)
    }

    /// The definition `id`.
    pub fn get(&self, id: DefId) -> &Def {
        &self.defs[id.0 as usize]
    }

    /// The number of definitions; ids are `0..len()`.
    pub fn len(&self) -> usize {
        self.defs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    /// All definitions with their ids.
    pub fn iter(&self) -> impl Iterator<Item = (DefId, &Def)> {
        self.defs.iter().enumerate().map(|(i, d)| (DefId(i as u32), d))
    }
}
