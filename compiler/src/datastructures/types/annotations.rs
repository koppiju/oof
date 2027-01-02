//! Annotations written as library code (D239, `docs/language-reference/src/items/annotations.md`): the generators a
//! program declares (`@implements(Trait)`), the `@impl(Trait)` requests that ask them for an impl, and the helper
//! attributes (`attr(field) for Trait name(..)`) with their checked uses, the data a generator reads.
//!
//! The type checker records and checks all of them; running a generator needs compile-time evaluation and is not
//! part of the front end, so a request produces no impl yet.

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::ast::Arg;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyId;

/// What a generator takes: the description of a struct, of an enum or of either (`std.meta::Item`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GeneratorInput {
    Struct,
    Enum,
    Item,
}

impl GeneratorInput {
    /// The name of the `std.meta` type the generator takes a link to.
    pub fn meta_type(self) -> &'static str {
        match self {
            GeneratorInput::Struct => "Struct",
            GeneratorInput::Enum => "Enum",
            GeneratorInput::Item => "Item",
        }
    }

    /// Whether a request on a struct (`is_struct`) or an enum can be served.
    pub fn accepts(self, is_struct: bool) -> bool {
        match self {
            GeneratorInput::Struct => is_struct,
            GeneratorInput::Enum => !is_struct,
            GeneratorInput::Item => true,
        }
    }
}

/// A function declared `@implements(Trait)`: it produces the impl of `Trait` for each type that requests it.
#[derive(Debug, Clone, PartialEq)]
pub struct Generator {
    /// the generator function
    pub func: DefId,
    /// the module declaring it, where the names of its templates resolve (hygiene)
    pub module: ModuleId,
    /// declared `@implements(unsafe Trait)`: its output may contain `unsafe` code
    pub allows_unsafe: bool,
    /// the `@implements(..)` attribute
    pub span: Span,
    /// what it takes; `None` while its signature is not checked or if the signature is wrong
    pub input: Option<GeneratorInput>,
    /// the settings that `@impl(Trait(name = value))` gives it, its parameters after the description; each has a
    /// default value
    pub settings: Vec<DataParam>,
}

/// An `@impl(Trait)` on a struct or enum whose trait has a generator.
#[derive(Debug, Clone, PartialEq)]
pub struct GeneratorRequest {
    /// the module of the requesting type
    pub module: ModuleId,
    /// the trait's name in the attribute
    pub span: Span,
    pub is_struct: bool,
    /// the settings for the generator, as written after the trait
    pub settings: Vec<Arg>,
}

/// A kind of place a helper attribute may be written on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HelperTarget {
    Struct,
    Enum,
    Field,
    Variant,
    Fn,
    Param,
}

impl HelperTarget {
    pub const ALL: [HelperTarget; 6] = [
        HelperTarget::Struct,
        HelperTarget::Enum,
        HelperTarget::Field,
        HelperTarget::Variant,
        HelperTarget::Fn,
        HelperTarget::Param,
    ];

    /// The name written in a declaration: `attr(field, variant) for ..`.
    pub fn keyword(self) -> &'static str {
        match self {
            HelperTarget::Struct => "struct",
            HelperTarget::Enum => "enum",
            HelperTarget::Field => "field",
            HelperTarget::Variant => "variant",
            HelperTarget::Fn => "fn",
            HelperTarget::Param => "param",
        }
    }

    /// "structs", "fields", ..., for messages.
    pub fn describe(self) -> &'static str {
        match self {
            HelperTarget::Struct => "structs",
            HelperTarget::Enum => "enums",
            HelperTarget::Field => "fields",
            HelperTarget::Variant => "enum variants",
            HelperTarget::Fn => "methods",
            HelperTarget::Param => "parameters",
        }
    }

    pub fn from_keyword(name: &str) -> Option<HelperTarget> {
        HelperTarget::ALL.into_iter().find(|t| t.keyword() == name)
    }
}

/// A parameter that takes a constant: one of a helper attribute, or a setting of a generator.
#[derive(Debug, Clone, PartialEq)]
pub struct DataParam {
    pub name: String,
    pub ty: TyId,
    /// the value if the argument is left out: the default value, or `none` for an optional type; `None` if it must be
    /// given
    pub default: Option<AttrValue>,
}

/// A helper attribute `attr(targets) for Trait name(params)`: data for the generator of `Trait`, written on the
/// items of a type declared `@impl(Trait)`.
#[derive(Debug, Clone, PartialEq)]
pub struct HelperAttr {
    /// the traits whose generators read it, at least one
    pub traits: Vec<DefId>,
    pub name: String,
    pub targets: Vec<HelperTarget>,
    pub params: Vec<DataParam>,
    pub module: ModuleId,
    /// the declaration's name
    pub span: Span,
}

impl HelperAttr {
    /// Whether the generator of one of the traits `requested` reads it.
    pub fn is_for(&self, requested: &BTreeSet<DefId>) -> bool {
        self.traits.iter().any(|t| requested.contains(t))
    }
}

/// A place a helper attribute is written on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum HelperSite {
    /// a struct, enum, field, variant or method
    Def(DefId),
    /// a value of a variant, by its position
    Payload(DefId, usize),
    /// a parameter of a method, by its position among the declared parameters (the receiver `this` is none)
    Param(DefId, usize),
}

/// A constant argument of a helper attribute or a setting of a generator.
#[derive(Debug, Clone, PartialEq)]
pub enum AttrValue {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(u8),
    Text(String),
    /// `none` for an optional parameter, also when the argument is left out
    None,
    Some(Box<AttrValue>),
    List(Vec<AttrValue>),
}

/// A checked use `@name(args)` of a helper attribute.
#[derive(Debug, Clone, PartialEq)]
pub struct HelperUse {
    /// the attribute, an index into [`Annotations::helpers`]
    pub helper: usize,
    pub site: HelperSite,
    pub module: ModuleId,
    pub span: Span,
    /// the value of each parameter, in declaration order
    pub args: Vec<AttrValue>,
}

/// The library-defined annotations of a program.
#[derive(Debug, Clone, Default)]
pub struct Annotations {
    /// the generator of each trait that has one, by trait
    pub generators: BTreeMap<DefId, Generator>,
    /// the requests, by `(type, trait)`
    pub requests: BTreeMap<(DefId, DefId), GeneratorRequest>,
    /// the declared helper attributes
    pub helpers: Vec<HelperAttr>,
    /// the uses of helper attributes
    pub helper_uses: Vec<HelperUse>,
}
