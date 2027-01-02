//! The types of constant arguments (those of helper attributes and the settings of generators) as the declarations write
//! them, with the type aliases in them resolved: `Big` with `use u64 as Big` takes the literals of a `u64`.

use crate::datastructures::ir::ast::{self, ItemKind, TypeKind};
use crate::datastructures::types::def::{DefKind, ModuleId};
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::{Binding, Program};
use crate::passes::type_checker::primitive;

/// The longest chain of aliases that is followed (a cycle is an error of the declarations).
const MAX_ALIASES: usize = 32;

/// A type that a parameter takes constants of.
pub(super) enum DataType<'p> {
    /// a number, `u1` or `char`
    Primitive(TyKind),
    /// `?T`
    Optional(TypeAt<'p>),
    /// `[T]`
    Buffer(TypeAt<'p>),
}

/// The type `ty`, written in `module`.
#[derive(Clone, Copy)]
pub(super) struct TypeAt<'p> {
    pub(super) program: &'p Program,
    pub(super) module: ModuleId,
    pub(super) ty: &'p ast::Type,
}

impl<'p> TypeAt<'p> {
    /// What the type is behind its aliases; `None` if it is no type of constants, which the type checker reports.
    pub(super) fn data(self) -> Option<DataType<'p>> {
        let mut at = self;
        for _ in 0..MAX_ALIASES {
            match &at.ty.kind {
                TypeKind::Optional(ty) => return Some(DataType::Optional(TypeAt { ty, ..at })),
                TypeKind::Buffer(ty) => return Some(DataType::Buffer(TypeAt { ty, ..at })),
                TypeKind::Path { path, args } if args.is_empty() => {
                    if let [name] = path.segments.as_slice()
                        && let Some(kind) = primitive(&name.name)
                    {
                        return Some(DataType::Primitive(kind));
                    }
                    at = at.alias_target(path)?;
                }
                _ => return None,
            }
        }
        None
    }

    /// The type that the alias `path` stands for.
    fn alias_target(self, path: &ast::Path) -> Option<TypeAt<'p>> {
        let Binding::Def(alias) = self.program.resolve_path(self.module, path)? else { return None };
        let def = self.program.def(alias);
        if def.kind != DefKind::TypeAlias {
            return None;
        }
        let target = self.program.module(def.module).ast.items.iter().find_map(|item| match &item.kind {
            ItemKind::Alias(named) if named.name.span == def.span => Some(&named.target),
            _ => None,
        })?;
        Some(TypeAt { module: def.module, ty: target, ..self })
    }

    /// Whether the type is `char`.
    pub(super) fn is_char(self) -> bool {
        matches!(self.data(), Some(DataType::Primitive(TyKind::Char)))
    }
}
