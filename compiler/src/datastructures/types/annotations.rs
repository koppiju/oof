//! Annotations written as library code (D239, `docs/language-reference/src/items/annotations.md`): the generators a
//! program declares (`@implements(Trait)`) and the `@impl(Trait)` requests that ask them for an impl.
//!
//! The type checker records and checks both; running a generator needs compile-time evaluation and is not part of
//! the front end, so a request produces no impl yet.

use std::collections::BTreeMap;

use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};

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
#[derive(Debug, Clone, PartialEq, Eq)]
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
}

/// An `@impl(Trait)` on a struct or enum whose trait has a generator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratorRequest {
    /// the module of the requesting type
    pub module: ModuleId,
    /// the trait's name in the attribute
    pub span: Span,
    pub is_struct: bool,
}

/// The library-defined annotations of a program.
#[derive(Debug, Clone, Default)]
pub struct Annotations {
    /// the generator of each trait that has one, by trait
    pub generators: BTreeMap<DefId, Generator>,
    /// the requests, by `(type, trait)`
    pub requests: BTreeMap<(DefId, DefId), GeneratorRequest>,
}
