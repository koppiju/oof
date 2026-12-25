//! The parts of a program that its errors spoil ([`Damage`]), so that the warnings and the advice for the rest still
//! show (`docs/compiler-reference/src/editors.md`).
//!
//! An error spoils the function it is in, and every function whose code mentions something that has no type because of
//! an error (the type checker reports that error once, where it is, and takes the uses as valid). An error outside of
//! the functions, in a type, a trait, a global variable or a `use`, may spoil code anywhere: [`Damage::functions`]
//! then knows no intact function.
//!
//! What broken code uses is known only by the names in it: they may be unresolved, or the parser skipped them. So a
//! name in broken code counts as a use of everything with that name ([`Damage::names`]).

use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::{FnSig, Typed};
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The functions declared in the source of a program: which one a location lies in.
#[derive(Debug, Default)]
pub struct Functions {
    /// by module, the functions and methods with bodies in source order; `true` for a member of a trait or of the
    /// implementation of one
    by_module: FxHashMap<ModuleId, Vec<(Span, DefId, bool)>>,
}

impl Functions {
    /// The functions of all modules of `program`.
    pub fn of(program: &Program) -> Functions {
        let mut out = Functions::default();
        for m in &program.modules {
            out.collect(program, m.id, &m.ast.items, false);
        }
        out
    }

    fn collect(&mut self, program: &Program, module: ModuleId, items: &[ast::Item], of_trait: bool) {
        for item in items {
            match &item.kind {
                ast::ItemKind::Impl(i) if !i.provided => self.collect(program, module, &i.items, i.trait_.is_some()),
                ast::ItemKind::Trait(t) => self.collect(program, module, &t.items, true),
                ast::ItemKind::Fn(f) if f.body.is_some() => {
                    let def = program.node_defs.get(&(module, item.id));
                    let functions = self.by_module.entry(module).or_default();
                    functions.extend(def.map(|d| (item.span, *d, of_trait)));
                }
                _ => {}
            }
        }
    }

    /// The function whose source contains `offset` of `module`, with its span.
    fn entry(&self, module: ModuleId, offset: usize) -> Option<&(Span, DefId, bool)> {
        let functions = self.by_module.get(&module)?;
        functions.iter().find(|(s, ..)| s.lo <= offset && offset < s.hi.max(s.lo + 1))
    }

    /// The function whose source contains `offset` of `module`.
    pub fn at(&self, module: ModuleId, offset: usize) -> Option<DefId> {
        self.entry(module, offset).map(|(_, def, _)| *def)
    }

    /// The function `def` was made of: itself, the generic function of an instance, or the function that a lambda or
    /// a spawned block is written in. `None` for definitions outside of functions.
    pub fn source_of(&self, program: &Program, def: DefId) -> Option<DefId> {
        let d = program.def(def);
        self.at(d.module, d.span.lo)
    }

    fn all(&self) -> impl Iterator<Item = (ModuleId, &(Span, DefId, bool))> {
        self.by_module.iter().flat_map(|(m, fns)| fns.iter().map(|f| (*m, f)))
    }
}

/// What the errors of a program spoil.
#[derive(Debug, Default)]
pub struct Damage {
    /// the functions with errors and those that mention what has no type because of one
    functions: FxHashSet<DefId>,
    /// the source of the broken items
    regions: Vec<(ModuleId, Span)>,
    /// the source of the modules with an error outside of their items: the parser may have lost an item there
    incomplete: Vec<(ModuleId, Span)>,
    /// an error lies outside of the functions, or in a signature that a trait prescribes
    beyond_functions: bool,
}

impl Damage {
    /// The damage done by the errors among `diags`, with `typed`, what the type checker made of the program.
    pub fn of<'d>(
        program: &Program,
        typed: &Typed,
        functions: &Functions,
        diags: impl IntoIterator<Item = &'d Diag>,
    ) -> Damage {
        let mut out = Damage::default();
        for d in diags.into_iter().filter(|d| d.severity == Severity::Error) {
            out.add_error(program, functions, d);
        }
        out.add_untyped(typed, functions);
        out
    }

    /// Adds what the error `d` spoils; whether that is new.
    pub fn add_error(&mut self, program: &Program, functions: &Functions, d: &Diag) -> bool {
        if let Some((span, def, _)) = functions.entry(d.module, d.span.lo) {
            self.regions.push((d.module, *span));
            return self.functions.insert(*def);
        }
        let known = std::mem::replace(&mut self.beyond_functions, true);
        let Some(module) = program.modules.get(d.module.0 as usize) else { return !known };
        match module.ast.items.iter().find(|i| i.span.lo <= d.span.lo && d.span.lo < i.span.hi) {
            Some(item) => self.regions.push((d.module, item.span)),
            None => self.incomplete.push((d.module, Span::new(0, module.source.len()))),
        }
        !known
    }

    /// Adds the functions whose code or signature mentions something without a type, and those that use a function
    /// whose signature does.
    fn add_untyped(&mut self, typed: &Typed, functions: &Functions) {
        let errors = typed.types.with_errors();
        let untyped = |ty: TyId| errors.contains(&ty);
        let signature = |f: DefId| typed.fns.get(&f).or_else(|| typed.generic.fns.get(&f));
        let broken_signature = |s: &FnSig| untyped(s.result) || s.params.iter().any(|p| untyped(p.ty));
        let body = |f: DefId| typed.bodies.get(&f).or_else(|| typed.generic.bodies.get(&f));
        for (module, (span, def, of_trait)) in functions.all() {
            let own = signature(*def).is_none_or(broken_signature);
            self.beyond_functions |= own && *of_trait;
            let uses = |f: DefId| signature(f).is_some_and(broken_signature);
            if (own || body(*def).is_some_and(|b| mentions(b, &untyped, &uses))) && self.functions.insert(*def) {
                self.regions.push((module, *span));
            }
        }
        for (ty, initializer) in typed.statics.values() {
            let uses = |f: DefId| signature(f).is_some_and(broken_signature);
            self.beyond_functions |= untyped(*ty) || mentions(initializer, &untyped, &uses);
        }
    }

    /// The broken functions, if the others are intact.
    pub fn functions(&self) -> Option<&FxHashSet<DefId>> {
        (!self.beyond_functions).then_some(&self.functions)
    }

    /// Whether the code at `span` of `module` is broken.
    pub fn covers(&self, module: ModuleId, span: Span) -> bool {
        self.regions.iter().any(|(m, r)| *m == module && r.lo <= span.lo && span.lo < r.hi)
    }

    /// Whether `module` has broken code.
    pub fn is_in(&self, module: ModuleId) -> bool {
        self.unsure().any(|(m, _)| *m == module)
    }

    /// The source whose names may use anything: the broken items and the incomplete modules.
    fn unsure(&self) -> impl Iterator<Item = &(ModuleId, Span)> {
        self.regions.iter().chain(&self.incomplete)
    }

    /// Whether `name` occurs in the broken code of `module`, outside of the source `declaration`.
    pub fn names(&self, program: &Program, module: ModuleId, name: &str, declaration: Span) -> bool {
        let source = &program.module(module).source;
        let regions = self.unsure().filter(|(m, _)| *m == module);
        regions.filter_map(|(_, r)| Some((r.lo, source.get(r.lo..r.hi)?))).any(|(lo, text)| {
            words(text).any(|(at, word)| word == name && !(declaration.lo <= lo + at && lo + at < declaration.hi))
        })
    }

    /// The names in all broken code.
    pub fn all_names<'p>(&self, program: &'p Program) -> FxHashSet<&'p str> {
        let text = |(m, r): &(ModuleId, Span)| program.module(*m).source.get(r.lo..r.hi).unwrap_or_default();
        self.unsure().flat_map(|r| words(text(r)).map(|(_, w)| w)).collect()
    }
}

/// The identifiers and keywords of `text` with their offsets (also those in strings, where templates name variables).
pub fn words(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut rest = 0;
    std::iter::from_fn(move || {
        let start = rest + text[rest..].find(is_word)?;
        let end = text[start..].find(|c| !is_word(c)).map_or(text.len(), |n| start + n);
        rest = end;
        Some((start, &text[start..end]))
    })
}

/// Whether `body` mentions something without a type (`untyped`) or a function for which `uses` holds.
fn mentions(body: &hir::Body, untyped: &dyn Fn(TyId) -> bool, uses: &dyn Fn(DefId) -> bool) -> bool {
    let broken = |e: &hir::Expr| match &e.kind {
        hir::ExprKind::Error => true,
        hir::ExprKind::Call { callee: f, .. } | hir::ExprKind::FnRef { def: f, .. } => untyped(e.ty) || uses(*f),
        _ => untyped(e.ty),
    };
    !body.unresolved_names.is_empty() || body.locals.iter().any(|l| untyped(l.ty)) || body.exprs.iter().any(broken)
}
