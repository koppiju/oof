//! Which tests test an item: those whose systems under test (`@test(sut = ..)`, D-2026-12-21i) cover it. A function
//! or type covers itself, a type also its methods, a module every item in it. `oofc test --sut <path>` runs the
//! tests of the item at the path; hover on a function names its tests.

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::test_plans::SutTarget;
use crate::passes::resolver::{Binding, Program};
use crate::utils::items::def_module;

/// Whether the system under test `target` covers the item `def`.
pub fn covers(program: &Program, target: SutTarget, def: DefId) -> bool {
    match target {
        SutTarget::Module(m) => def_module(program, def) == m,
        SutTarget::Item(item) => def == item || method_type(program, def) == Some(item),
    }
}

/// The tests of `typed` whose systems under test cover the item `def`, in declaration order.
pub fn tests_of(program: &Program, typed: &Typed, def: DefId) -> Vec<DefId> {
    let covered = |t: &DefId| typed.test_suts.get(t).is_some_and(|suts| suts.iter().any(|s| covers(program, *s, def)));
    typed.tests.iter().copied().filter(covered).collect()
}

/// Whether the test `t` tests the item or module at `path` (`stack::Stack::push`, written as in the root module,
/// private items included): one of its systems under test covers the item (or one overload of a function), or is
/// the module.
pub fn tests_path(program: &Program, typed: &Typed, t: DefId, path: &str) -> bool {
    let Some(suts) = typed.test_suts.get(&t) else { return false };
    let segments = path.split("::").map(|name| ast::Ident { name: name.to_string(), span: Span::default() }).collect();
    let path = ast::Path { segments, span: Span::default() };
    let every_module: Vec<ModuleId> = (0..program.modules.len() as u32).map(ModuleId).collect();
    let tested = |def: &DefId| suts.iter().any(|s| covers(program, *s, *def));
    match program.resolve_path_seeing(program.root, &every_module, &path) {
        Some(Binding::Def(d)) => tested(&d),
        Some(Binding::Fns(fs)) => fs.iter().any(tested),
        Some(Binding::Module(m)) => suts.contains(&SutTarget::Module(m)),
        None => false,
    }
}

/// The type whose `impl` block declares the method `def`, if it is a method of a struct or enum declared by name.
fn method_type(program: &Program, def: DefId) -> Option<DefId> {
    let parent = program.def(def).parent?;
    if program.def(parent).kind != DefKind::Impl {
        return None;
    }
    let info = program.impls.iter().find(|i| i.def == parent)?;
    let ast::TypeKind::Path { path, .. } = &info.self_ty.kind else { return None };
    match program.resolve_path(info.module, path)? {
        Binding::Def(d) => Some(d),
        _ => None,
    }
}
