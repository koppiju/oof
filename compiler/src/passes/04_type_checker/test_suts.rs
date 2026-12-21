//! The systems under test of tests (`@test(sut = path)` or `@test(sut = [path, ..])`, D-2026-12-21i; book:
//! `items/functions.md#systems-under-test`): functions, methods, types or modules. A test sees the private items of
//! the modules of its systems under test as if they were public (functions, types, fields, constructors); their
//! conditions and invariants still hold. Tests exist only in builds for testing, so no program code gains access.
//! The systems under test are resolved before the bodies are checked, which use them (`Checker::privileged`).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::test_plans::SutTarget;
use crate::passes::resolver::Binding;

/// The hint of a malformed `sut`, with the forms it takes.
const SUT_FORMS: &str = "name a function (`sut = stack::push`), a type (`sut = stack::Stack`) or a module \
                         (`sut = stack`), or a list of them (`sut = [stack::push, stack::pop]`)";

impl Checker<'_> {
    /// Resolves the systems under test of every test that names them (reporting malformed ones) into
    /// [`Checker::test_suts`].
    pub(super) fn resolve_test_suts(&mut self) {
        let tests: Vec<DefId> = self
            .fn_items
            .iter()
            .filter(|(_, info)| Self::has_attr(&info.item.attrs, "test"))
            .map(|(d, _)| *d)
            .collect();
        for t in tests {
            let info = &self.fn_items[&t];
            let (module, item) = (info.module, info.item);
            let Some(attr) = item.attrs.iter().find(|a| a.name.name == "test") else { continue };
            let values: Vec<&ast::Expr> = attr.args.iter().filter_map(sut_value).collect();
            let Some((first, again)) = values.split_first() else { continue };
            self.enter_module(module);
            if let Some(second) = again.first() {
                let d = self
                    .err(second.span, "`sut` is given twice")
                    .label(module, first.span, "the systems under test are given here first")
                    .hint("name every system under test in one list: `sut = [a, b]`");
                self.emit(d);
            }
            let suts = self.sut_targets(first);
            if !suts.is_empty() {
                self.test_suts.insert(t, suts);
            }
        }
    }

    /// The systems under test that the value of `sut` names; reports the paths that name none.
    fn sut_targets(&mut self, value: &ast::Expr) -> Vec<SutTarget> {
        let paths = match &value.kind {
            ast::ExprKind::List(items) => items.iter().collect(),
            _ => vec![value],
        };
        if paths.is_empty() {
            let d = self
                .err(value.span, "`sut` lists no system under test")
                .note("a test with `sut` sees the private items of the modules of its systems under test")
                .hint(SUT_FORMS);
            self.emit(d);
        }
        let mut suts = Vec::new();
        for p in paths {
            let found = match &p.kind {
                ast::ExprKind::Path { path, type_args } if type_args.is_empty() => self.sut_of_path(p, path),
                _ => {
                    let d = self
                        .err(p.span, "`sut` takes the path of a function, type or module")
                        .note("the systems under test are code of the program, named by their paths")
                        .hint(SUT_FORMS);
                    self.emit(d);
                    Vec::new()
                }
            };
            for s in found {
                if !suts.contains(&s) {
                    suts.push(s);
                }
            }
        }
        suts
    }

    /// The systems under test at `path` (written as `expr`): a module, a type, or every overload of a function. A
    /// private item counts, which is what a test names them for. Reports a path that names none of these.
    fn sut_of_path(&mut self, expr: &ast::Expr, path: &ast::Path) -> Vec<SutTarget> {
        let every_module: Vec<ModuleId> = (0..self.program.modules.len() as u32).map(ModuleId).collect();
        let binding = self.program.resolve_path_seeing(self.module, &every_module, path);
        let named = super::path_str(path);
        let what = match binding {
            Some(Binding::Module(m)) => return vec![SutTarget::Module(m)],
            Some(Binding::Fns(fs)) => return fs.into_iter().map(SutTarget::Item).collect(),
            Some(Binding::Def(d)) => match self.program.def(d).kind {
                DefKind::Fn
                | DefKind::AssocFn
                | DefKind::Struct
                | DefKind::Enum
                | DefKind::UnionEnum
                | DefKind::Trait => return vec![SutTarget::Item(d)],
                kind => format!("`{named}` is {}", kind.described()),
            },
            None => format!("no item or module `{named}` is declared or imported in this module"),
        };
        let d = self
            .err(expr.span, format!("`sut` names `{named}`, which is not a function, type or module"))
            .note(what)
            .note("a test sees the private items of the modules of its systems under test, which are code")
            .hint(SUT_FORMS);
        self.emit(d);
        Vec::new()
    }

    /// The modules whose private items a test with the systems under test `suts` sees.
    pub(super) fn sut_modules(&self, suts: &[SutTarget]) -> Vec<ModuleId> {
        let mut modules: Vec<ModuleId> = suts
            .iter()
            .map(|s| match s {
                SutTarget::Module(m) => *m,
                SutTarget::Item(d) => self.program.def(*d).module,
            })
            .collect();
        modules.sort();
        modules.dedup();
        modules
    }
}

/// The value of the argument `sut = <value>` of `@test`, if `arg` is one.
pub(super) fn sut_value(arg: &ast::Expr) -> Option<&ast::Expr> {
    let ast::ExprKind::Assign { op: None, place, value } = &arg.kind else { return None };
    let ast::ExprKind::Path { path, .. } = &place.kind else { return None };
    (path.segments.len() == 1 && path.segments[0].name == "sut").then_some(value)
}
