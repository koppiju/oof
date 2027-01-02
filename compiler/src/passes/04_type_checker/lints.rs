//! Lints: the warnings about code that is accepted but most likely not what the program means, and the errors about
//! operations on constants that always fail (`docs/compiler-reference/src/warnings.md`).
//!
//! [`lint_program`] runs after type checking and the symbol table, over the code of the program's own modules only
//! (never over liboof). In a program with errors, it leaves out the broken code ([`Damage`]) and takes every name that
//! occurs in it as used, so that no warning is there only because of an error:
//!
//! - `locals`: unused variables, `mut` that is never needed, and changes to a value a pattern moved out of a place
//!   that are lost (D173),
//! - `items`: private functions, structs, enums and globals that nothing uses,
//! - `imports`: `use` items whose names nothing uses,
//! - `unreachable`: statements after an expression that never completes (`return`, `break`, a call of a function
//!   returning `never`, ...),
//! - `duplicate_keys`: map literals that give a constant key twice,
//! - `loops`: loop conditions that take a copied value out of a place that the loop never changes,
//! - `inferred_copies`: code that relies on values being moved whose type is copied only because all its fields can be,
//! - `constants`: arithmetic on constants that always overflows, divisions by a constant zero and shifts by a
//!   constant amount not below the width (errors: the operation would panic whenever it runs).
//!
//! Every warning has a name; `@allow(name, ..)` on a function, type, global or `impl` block, or `@!allow(..)` on a
//! module, silences it there ([`Allows`]). Names starting with `_` silence the warnings about unused names.

pub(crate) mod constants;
mod duplicate_keys;
mod imports;
mod inferred_copies;
mod items;
mod locals;
mod loops;
mod places;
mod templates;
mod unreachable;

use std::collections::HashMap;

use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::SymbolTable;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::{ModuleData, Program};
use crate::utils::diag::Diag;
use crate::utils::suggest::closest;

use super::damage::Damage;

/// A warning that `@allow` can silence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Lint {
    UnusedVariable,
    UnusedMut,
    UnusedImport,
    UnusedItem,
    UnreachableCode,
    DuplicateKey,
    /// a `cancel` of a task that never observes the cancellation (reported by hybrid borrow checking, which knows
    /// the spawned code after monomorphization: `hbc::concurrency::cancels`)
    CancelWithoutCheck,
    /// a `pub` function of a library that infers its error set (D249, reported by the type checker:
    /// `inferred_errors.rs`)
    InferredErrorSet,
    /// a loop condition that takes a value out of a place that keeps it, because the value is copied (`loops`)
    UnchangedCondition,
    /// a move in a generic item that empties an optional for some type arguments only (reported on its check instance:
    /// `mir_build::type_dependent_takes`)
    TypeDependentMove,
    /// code that is most likely written for values that are moved, although their type is copied by inference
    /// (`inferred_copies`)
    InferredCopy,
}

impl Lint {
    pub const ALL: [Lint; 11] = [
        Lint::UnusedVariable,
        Lint::UnusedMut,
        Lint::UnusedImport,
        Lint::UnusedItem,
        Lint::UnreachableCode,
        Lint::DuplicateKey,
        Lint::CancelWithoutCheck,
        Lint::InferredErrorSet,
        Lint::UnchangedCondition,
        Lint::TypeDependentMove,
        Lint::InferredCopy,
    ];

    /// The name of the lint in `@allow(..)`.
    pub fn name(self) -> &'static str {
        match self {
            Lint::UnusedVariable => "unused_variable",
            Lint::UnusedMut => "unused_mut",
            Lint::UnusedImport => "unused_import",
            Lint::UnusedItem => "unused_item",
            Lint::UnreachableCode => "unreachable_code",
            Lint::DuplicateKey => "duplicate_key",
            Lint::CancelWithoutCheck => "cancel_without_check",
            Lint::InferredErrorSet => "inferred_error_set",
            Lint::UnchangedCondition => "unchanged_condition",
            Lint::TypeDependentMove => "type_dependent_move",
            Lint::InferredCopy => "inferred_copy",
        }
    }

    fn named(name: &str) -> Option<Lint> {
        Lint::ALL.into_iter().find(|l| l.name() == name)
    }

    /// The note naming the lint and how to silence it in the code around (`@allow`).
    pub fn allow_note(self) -> String {
        match self {
            Lint::UnusedImport => {
                format!("`@!allow({})` at the start of the module silences this warning", self.name())
            }
            _ => format!("`@allow({})` on the enclosing function or item silences this warning", self.name()),
        }
    }
}

/// Whether `lint` is silenced at `span` of `module` by the `@allow` attributes of the items enclosing it (an
/// `impl` block's apply to its functions) or `@!allow` of the module. For the warnings of later passes, whose code
/// (instances, lifted `thread::spawn` blocks) is found by its location; unknown names were reported by the lints.
pub fn allowed_at(program: &Program, module: ModuleId, span: Span, lint: Lint) -> bool {
    let ast = &program.module(module).ast;
    let mut attrs: Vec<&ast::Attribute> = ast.attrs.iter().collect();
    let mut items = ast.items.as_slice();
    while let Some(item) = items.iter().find(|i| i.span.lo <= span.lo && span.hi <= i.span.hi) {
        attrs.extend(&item.attrs);
        items = match &item.kind {
            ast::ItemKind::Impl(imp) => &imp.items,
            ast::ItemKind::Trait(t) => &t.items,
            _ => &[],
        };
    }
    attrs.iter().filter(|a| a.name.name == "allow").flat_map(|a| &a.args).any(|arg| arg_name(arg) == Some(lint.name()))
}

/// Checks the program's own modules of `program`, type-checked into `typed`, except for the code that `damage`
/// spoils, and returns the warnings (and the errors about constants) in module order.
pub fn lint_program(program: &Program, typed: &Typed, symbols: &SymbolTable, damage: &Damage) -> Vec<Diag> {
    lint_modules(program, typed, symbols, damage, &|m| !m.is_library())
}

/// [`lint_program`] for the modules `select` accepts (the tests of liboof check the library itself).
pub fn lint_modules(
    program: &Program,
    typed: &Typed,
    symbols: &SymbolTable,
    damage: &Damage,
    select: &dyn Fn(&ModuleData) -> bool,
) -> Vec<Diag> {
    let mut cx = Lints { program, typed, symbols, damage, select, allows: Allows::default(), diags: Vec::new() };
    let owned = cx.collect_allows();
    for def in owned {
        let d = program.def(def);
        if let Some(body) = cx.body(def).filter(|_| !damage.covers(d.module, d.span)) {
            cx.check_body(def, body);
        }
    }
    for m in program.modules.iter().filter(|m| select(m)) {
        let in_templates = cx.names_in_templates(m.id);
        cx.unused_items(m.id, &in_templates);
        cx.copies_after_consumption(m.id);
        cx.unused_imports(m.id, &in_templates);
    }
    cx.diags
}

/// The state of [`lint_program`].
struct Lints<'a> {
    program: &'a Program,
    typed: &'a Typed,
    symbols: &'a SymbolTable,
    damage: &'a Damage,
    /// the modules checked
    select: &'a dyn Fn(&ModuleData) -> bool,
    allows: Allows,
    diags: Vec<Diag>,
}

/// The lints silenced by `@allow` attributes: per item (an `impl` block's apply to its functions) and per module.
#[derive(Debug, Default)]
struct Allows {
    items: HashMap<DefId, Vec<Lint>>,
    modules: HashMap<ModuleId, Vec<Lint>>,
}

impl<'a> Lints<'a> {
    /// Records the `@allow` attributes of the program's own modules and returns the definitions with bodies written
    /// in them (functions, methods, global initializers), in source order.
    fn collect_allows(&mut self) -> Vec<DefId> {
        let mut owners = Vec::new();
        for m in self.program.modules.iter().filter(|m| (self.select)(m)) {
            let lints = self.allowed_lints(m.id, &m.ast.attrs);
            self.allows.modules.insert(m.id, lints);
            self.collect_items(m.id, &m.ast.items, &[], &mut owners);
        }
        owners
    }

    /// See [`Self::collect_allows`]; `outer` are the lints the enclosing `impl` block allows.
    fn collect_items(&mut self, module: ModuleId, items: &[ast::Item], outer: &[Lint], owners: &mut Vec<DefId>) {
        for item in items {
            let mut lints = self.allowed_lints(module, &item.attrs);
            lints.extend_from_slice(outer);
            let def = self.program.node_defs.get(&(module, item.id)).copied();
            match &item.kind {
                ast::ItemKind::Impl(imp) if !imp.provided => self.collect_items(module, &imp.items, &lints, owners),
                ast::ItemKind::Trait(t) => self.collect_items(module, &t.items, &lints, owners),
                ast::ItemKind::Fn(f) if f.body.is_some() => owners.extend(def),
                ast::ItemKind::Static(_) => owners.extend(def),
                _ => {}
            }
            if let Some(def) = def {
                for d in self.default_values_of(def) {
                    self.allows.items.insert(d, lints.clone());
                    owners.push(d);
                }
                self.allows.items.insert(def, lints);
            }
        }
    }

    /// The default values of the parameters or fields of `def` (of an enum: of its variants).
    fn default_values_of(&self, def: DefId) -> Vec<DefId> {
        let owners = std::iter::once(def).chain(self.program.children(def).iter().copied());
        owners.flat_map(|d| self.typed.defaults.values_of(d)).map(|v| v.def).collect()
    }

    /// The lints named by the `@allow` attributes among `attrs`; unknown names are errors.
    fn allowed_lints(&mut self, module: ModuleId, attrs: &[ast::Attribute]) -> Vec<Lint> {
        let mut lints = Vec::new();
        for a in attrs.iter().filter(|a| a.name.name == "allow") {
            if a.args.is_empty() {
                let d = Diag::error(module, a.span, "`@allow` needs the names of the warnings to silence")
                    .note(format!("the warnings are {}", names_text()))
                    .hint("write e.g. `@allow(unused_variable)`");
                self.diags.push(d);
            }
            for arg in &a.args {
                match arg_name(arg).and_then(Lint::named) {
                    Some(lint) => lints.push(lint),
                    None => self.diags.push(unknown_lint(module, arg)),
                }
            }
        }
        lints
    }

    /// Whether `lint` is silenced for the code of `def` (by the item, an enclosing `impl` block or the module).
    fn allowed(&self, def: DefId, lint: Lint) -> bool {
        let module = self.program.def(def).module;
        let by_item = self.allows.items.get(&def).is_some_and(|l| l.contains(&lint));
        by_item || self.module_allows(module, lint)
    }

    /// Whether the module allows `lint` (`@!allow(..)`).
    fn module_allows(&self, module: ModuleId, lint: Lint) -> bool {
        self.allows.modules.get(&module).is_some_and(|l| l.contains(&lint))
    }

    /// The type-checked body of `def` (a function, generic or not, the initializer of a global or a default value).
    fn body(&self, def: DefId) -> Option<&'a hir::Body> {
        self.typed.body(def)
    }

    fn check_body(&mut self, def: DefId, body: &hir::Body) {
        self.check_locals(def, body);
        if !self.allowed(def, Lint::UnreachableCode) {
            self.unreachable_code(def, body);
        }
        if !self.allowed(def, Lint::DuplicateKey) {
            self.duplicate_keys(def, body);
        }
        let unchanged = match self.allowed(def, Lint::UnchangedCondition) {
            true => Vec::new(),
            false => self.unchanged_conditions(def, body),
        };
        if !self.allowed(def, Lint::InferredCopy) {
            self.inferred_copies(def, body, &unchanged);
        }
        self.constant_failures(def, body);
    }

    /// The source text of `span` in `module`.
    fn text(&self, module: ModuleId, span: Span) -> &'a str {
        self.program.module(module).source.get(span.lo..span.hi).unwrap_or_default()
    }

    /// The source of `module`.
    fn source(&self, module: ModuleId) -> &'a str {
        &self.program.module(module).source
    }
}

/// The name an argument of `@allow` gives (a plain identifier).
fn arg_name(arg: &ast::Expr) -> Option<&str> {
    match &arg.kind {
        ast::ExprKind::Path { path, .. } if path.segments.len() == 1 => Some(&path.segments[0].name),
        _ => None,
    }
}

/// The error for an argument of `@allow` that names no warning.
fn unknown_lint(module: ModuleId, arg: &ast::Expr) -> Diag {
    let d = Diag::error(module, arg.span, "`@allow` names a warning that does not exist")
        .note(format!("the warnings are {}", names_text()));
    match arg_name(arg).and_then(|n| closest(n, Lint::ALL.map(Lint::name))) {
        Some(near) => d.hint(format!("did you mean `{near}`?")),
        None => d.hint("name one of the warnings above"),
    }
}

/// "`unused_variable`, `unused_mut`, .. and `unreachable_code`".
fn names_text() -> String {
    let names: Vec<String> = Lint::ALL.iter().map(|l| format!("`{}`", l.name())).collect();
    let (last, rest) = names.split_last().expect("lints exist");
    format!("{} and {last}", rest.join(", "))
}

#[cfg(test)]
mod tests {
    use super::Lint;
    use crate::datastructures::attributes::attribute;

    #[test]
    fn the_allow_attribute_takes_the_names_of_the_lints() {
        let names: Vec<&str> = Lint::ALL.iter().map(|l| l.name()).collect();
        assert_eq!(attribute("allow").expect("`@allow` exists").args, names.as_slice());
    }
}
