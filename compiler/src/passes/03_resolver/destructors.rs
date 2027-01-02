//! Provided destructors (book: `ownership/lifecycle.md`, "Destructors"; D82b, D137): a struct or enum declared
//! `linear` is a linear type. If its module does not declare a destructor for it, the compiler provides one: an
//! explicit, private, field-wise `u0 drop(Self self) {}`, so that values can be destroyed with `T::drop(x)` inside the
//! declaring module.
//!
//! The destructor is added to the module's syntax tree as an inherent impl marked [`ast::ImplItem::provided`]
//! before definitions are created, so it is an ordinary associated function for all later passes. (An affine type
//! without a written destructor needs no function: its implicit destruction is field-wise.)

use crate::datastructures::ir::ast::{
    self, Block, FnItem, FnSig, ImplItem, Item, ItemKind, NodeId, Param, Path, Type, TypeKind,
};
use crate::datastructures::span::Span;
use crate::passes::parser::renumber_module;

/// The name of destructors.
pub const DROP: &str = "drop";

/// The id of a synthesized node before the module is renumbered.
const UNNUMBERED: NodeId = NodeId(u32::MAX);

/// Appends the provided destructor of every linear struct and enum of `module` that has no written one, and
/// renumbers the module's nodes (the new items come last, so existing ids are unchanged).
pub(super) fn add_provided_destructors(module: &mut ast::Module) {
    let written: Vec<String> = written_destructors(module);
    let provided: Vec<Item> = module
        .items
        .iter()
        .filter_map(|item| linear_type_head(item))
        .filter(|(name, _)| !written.contains(&name.name))
        .map(|(name, generics)| provided_destructor(name, generics))
        .collect();
    if !provided.is_empty() {
        module.items.extend(provided);
        renumber_module(module);
    }
}

/// The name and type parameters of a struct or enum item declared `@linear`.
fn linear_type_head(item: &Item) -> Option<(&ast::Ident, &[ast::GenericParam])> {
    let (linear, name, generics) = match &item.kind {
        ItemKind::Struct(s) => (s.kind.linear, &s.name, &s.generics),
        ItemKind::Enum(e) => (e.kind.linear, &e.name, &e.generics),
        _ => return None,
    };
    linear.map(|_| (name, generics.as_slice()))
}

/// The names of the types for which an inherent impl of the module declares a `drop` function (the self type of
/// an inherent impl names a type of the same module; the type checker reports other self types).
fn written_destructors(module: &ast::Module) -> Vec<String> {
    module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Impl(imp) if imp.trait_.is_none() && declares_drop(imp) => match &imp.self_ty.kind {
                TypeKind::Path { path, .. } => written_name(module, path),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// The name of the type of `module` that the self type `path` of an impl names: the path of a type declared inside a
/// struct (`LexerErr::Kind`), otherwise the last segment.
fn written_name(module: &ast::Module, path: &Path) -> Option<String> {
    let names: Vec<&str> = path.segments.iter().map(|s| s.name.as_str()).collect();
    let full = names.join("::");
    let declared = |item: &Item| match &item.kind {
        ItemKind::Struct(s) => s.name.name == full,
        ItemKind::Enum(e) => e.name.name == full,
        _ => false,
    };
    if module.items.iter().any(declared) { Some(full) } else { names.last().map(|n| n.to_string()) }
}

fn declares_drop(imp: &ImplItem) -> bool {
    imp.items.iter().any(|m| matches!(&m.kind, ItemKind::Fn(f) if f.sig.name.name == DROP))
}

/// `impl Name[T, ..] { u0 drop(Self self) {} }`, located at the type's name.
fn provided_destructor(name: &ast::Ident, generics: &[ast::GenericParam]) -> Item {
    let span = name.span;
    let ident = |s: &str| ast::Ident { name: s.to_string(), span };
    let path_ty = |segment: &ast::Ident, args: Vec<Type>| Type {
        kind: TypeKind::Path { path: Path { segments: vec![segment.clone()], span }, args },
        span,
    };
    let args = generics.iter().map(|g| path_ty(&g.name, vec![])).collect();
    let param = Param {
        id: UNNUMBERED,
        attrs: vec![],
        is_mut: false,
        ty: Type { kind: TypeKind::SelfType, span },
        name: ident("self"),
        cond: None,
        default: None,
        span,
    };
    let sig = FnSig {
        is_override: false,
        is_unsafe: false,
        ret: path_ty(&ident("u0"), vec![]),
        receiver: None,
        name: ident(DROP),
        generics: vec![],
        params: vec![param],
        error_ty: None,
        ensure: None,
        decreases: None,
        span,
    };
    let body = Block { id: UNNUMBERED, stmts: vec![], tail: None, span, arrow: false };
    let drop = item(ItemKind::Fn(FnItem { sig, body: Some(body), constant: false }), span);
    let imp = ImplItem {
        provided: true,
        generics: generics.to_vec(),
        header_bounds: vec![],
        trait_: None,
        trait_args: vec![],
        self_ty: path_ty(name, args),
        items: vec![drop],
    };
    item(ItemKind::Impl(imp), span)
}

fn item(kind: ItemKind, span: Span) -> Item {
    Item { id: UNNUMBERED, attrs: vec![], is_pub: false, kind, span }
}

#[cfg(test)]
mod tests {
    use crate::datastructures::ir::ast::{ItemKind, Type, TypeKind};
    use crate::passes::resolver::{Binding, Program, load_source};
    use crate::utils::diag::Diags;

    fn load(src: &str) -> Program {
        let mut diags = Diags::default();
        let p = load_source(src, &mut diags);
        assert!(!diags.has_errors(), "{:?}", diags.list);
        p
    }

    /// For each `drop` function of the type `name` (resolved as an associated function), whether it is provided.
    fn drops(p: &Program, name: &str) -> Vec<bool> {
        let Some(Binding::Def(d)) = p.lookup(p.root, name) else { panic!("no type {name}") };
        let fns = p.assoc_fns(d, super::DROP);
        let provided = p.module(p.root).ast.items.iter().filter_map(|item| match &item.kind {
            ItemKind::Impl(imp) if imp.provided && is_named(&imp.self_ty, name) => Some(true),
            ItemKind::Impl(imp) if is_named(&imp.self_ty, name) && super::declares_drop(imp) => Some(false),
            _ => None,
        });
        let provided: Vec<bool> = provided.collect();
        assert_eq!(fns.len(), provided.len());
        provided
    }

    fn is_named(ty: &Type, name: &str) -> bool {
        matches!(&ty.kind, TypeKind::Path { path, .. } if path.segments[0].name == name)
    }

    #[test]
    fn linear_types_without_destructor_get_one() {
        let p = load("@linear struct L(i32 v)\n@linear enum E(A, B)\n@linear struct G[T, U: Eq](T t, U u)\nimpl L { u0 f() {} }\n");
        assert_eq!(drops(&p, "L"), [true]);
        assert_eq!(drops(&p, "E"), [true]);
        assert_eq!(drops(&p, "G"), [true]);
    }

    #[test]
    fn copy_affine_and_written_destructors_get_none() {
        let p = load(
            "@copy struct C(i32 v)\nstruct A(i32 v)\n@copy enum K(X)\n@linear struct W(i32 v)\n\
             impl W { u0 drop(Self self) {} }\nstruct V[T](T v)\nimpl V[T] { @implicit pub u0 drop(Self self) {} }\n",
        );
        assert!(drops(&p, "C").is_empty());
        assert!(drops(&p, "A").is_empty());
        assert!(drops(&p, "K").is_empty());
        assert_eq!(drops(&p, "W"), [false]);
        assert_eq!(drops(&p, "V"), [false]);
    }
}
