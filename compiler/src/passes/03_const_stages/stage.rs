//! One stage of compile-time evaluation: the program's sources with a function added per site of the stage, which
//! returns the site's expression, run through the pipeline up to hybrid borrow checking, and the functions evaluated
//! by the MIR interpreter.
//!
//! The functions are appended to the module of their site, so the expression resolves its names as where it is
//! written and every span of the original text stays valid. The diagnostics of a stage are mapped back to the
//! original program: a location inside an added function lies in the copy of the site's expression, and is moved
//! to the site.

use std::io;
use std::path::{Path, PathBuf};

use super::STEP_LIMIT;
use super::evaluable;
use super::sites::{Site, SiteId};
use crate::datastructures::const_values::{CONST_FN_PREFIX, ConstValues, NotEvaluable};
use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::expansions::Expansions;
use crate::datastructures::library::{LibraryFns, PreludeModules};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::SymbolTable;
use crate::datastructures::types::def::ModuleId;
use crate::driver::{BackEnd, Checked, Options, back_end};
use crate::interpreter::{self, Limits, Sandbox, Stop};
use crate::passes::resolver::{Binding, Library, Program, SourceProvider, load_program_with};
use crate::passes::type_checker::check_program_with;
use crate::utils::diag::{Diag, Diags, Severity};
use crate::utils::fx_hash::FxHashMap;

/// Where the program comes from: what the driver loaded it with.
#[derive(Clone, Copy)]
pub struct Sources<'a> {
    pub path: &'a Path,
    pub deps: &'a Dependencies,
    pub provider: &'a dyn SourceProvider,
    pub prelude: PreludeModules,
    pub library: LibraryFns,
}

/// Why a site could not be computed.
#[derive(Debug, Clone)]
pub(super) enum Failure {
    /// its computation reaches code that compile-time evaluation does not run
    NotEvaluable(NotEvaluable),
    /// the evaluation stopped (a panic, the step limit, a construct the interpreter does not run)
    Stopped(Stop),
    /// the computation needs something only a run of the program has (its arguments, the clock, an address)
    OnlyAtRunTime(NotEvaluable),
    /// the computation tried input or output (what it tried first)
    Io(&'static str),
}

impl Failure {
    /// The code that needs what compile-time evaluation does not have, if that is why the site has no value.
    pub(super) fn reason(self) -> Option<NotEvaluable> {
        match self {
            Failure::NotEvaluable(n) | Failure::OnlyAtRunTime(n) => Some(n),
            Failure::Stopped(_) | Failure::Io(_) => None,
        }
    }
}

/// Why a stage computed nothing: its program does not compile.
pub(super) struct Rejected {
    /// the errors, located in the original program
    pub(super) errors: Vec<Diag>,
    /// the sites of the stage in whose own functions errors are
    pub(super) sites: Vec<SiteId>,
}

/// The result of evaluating a site: the bytes of its value, or why it has none.
pub(super) type Evaluation = Result<Vec<u8>, Failure>;

/// A function added for a site: where its copy of the site's expression lies in the extended source.
#[derive(Debug)]
struct Added {
    site: SiteId,
    /// the function's text in the extended source
    function: Span,
    /// the offset of the copied expression in the extended source
    copy: usize,
}

/// The original sources with text appended to some of their files (the functions a stage adds; the code generators
/// produced, `passes::expand`).
pub struct Extended<'a> {
    base: &'a dyn SourceProvider,
    /// the text appended to each file
    pub appended: FxHashMap<PathBuf, String>,
}

impl<'a> Extended<'a> {
    /// `base` with `appended` added to the end of its files.
    pub fn new(base: &'a dyn SourceProvider, appended: FxHashMap<PathBuf, String>) -> Extended<'a> {
        Extended { base, appended }
    }
}

impl SourceProvider for Extended<'_> {
    fn read(&self, path: &Path) -> io::Result<String> {
        let mut text = self.base.read(path)?;
        if let Some(more) = self.appended.get(path) {
            text.push_str(more);
        }
        Ok(text)
    }

    fn entries(&self, dir: &Path) -> Vec<(String, bool)> {
        self.base.entries(dir)
    }

    fn library(&self) -> &Library {
        self.base.library()
    }
}

/// The name of the function added for the site `id`.
fn function_name(id: SiteId) -> String {
    format!("{CONST_FN_PREFIX}{id}")
}

/// Computes the sites `ready` of `sites` in one stage, with what is `known` so far (values, and the pending sites the
/// type checker skips). The result bytes or the failure per site; the errors of the stage's pipeline if it rejected
/// the extended program.
pub(super) fn run(
    program: &Program,
    sources: Sources,
    sites: &[Site],
    ready: &[SiteId],
    known: &ConstValues,
) -> Result<Vec<(SiteId, Evaluation)>, Rejected> {
    let (extended, added) = extend(program, sources.provider, sites, ready);
    let checked = check_stage(sources, &extended, known.for_stage(), |_| Expansions::default()).map_err(
        |(stage_modules, diags)| Locator { program, sites, added: &added, stage_modules }.rejected(diags),
    )?;
    let stage_modules = checked.program.modules.iter().map(|m| m.name.clone()).collect();
    let locator = Locator { program, sites, added: &added, stage_modules };
    let result = |id: SiteId| evaluate(&checked, sites, id).map_err(|failure| locator.failure(failure, &sites[id]));
    Ok(ready.iter().map(|&id| (id, result(id))).collect())
}

/// The names of the modules of a stage's program by module id, and the diagnostics of a stage that failed.
pub type StageErrors = (Vec<String>, Vec<Diag>);

/// Loads the program from `extended` (the sources of `sources` with added text) with the values `consts` and the
/// scopes that `scopes` gives the loaded program, and runs it through the pipeline up to hybrid borrow checking, for
/// running functions at compile time. Only the bodies the added functions reach are checked
/// ([`ConstValues::staging`]).
pub fn check_stage(
    sources: Sources,
    extended: &Extended,
    consts: ConstValues,
    scopes: impl FnOnce(&Program) -> Expansions,
) -> Result<Checked, StageErrors> {
    let mut diags = Diags::default();
    let mut staged = load_program_with(sources.path, sources.deps, extended, sources.prelude, &mut diags);
    staged.consts = consts;
    staged.expansions = scopes(&staged);
    let stage_modules = || staged.modules.iter().map(|m| m.name.clone()).collect::<Vec<_>>();
    if diags.has_errors() {
        return Err((stage_modules(), diags.list));
    }
    let typed = check_program_with(&staged, &mut diags, sources.library);
    if diags.has_errors() {
        return Err((stage_modules(), diags.list));
    }
    let options = Options { library: sources.library, prelude: sources.prelude, ..Options::default() };
    let names = stage_modules();
    let BackEnd { typed, mir, hbc, warnings, .. } =
        back_end(&mut staged, typed, diags.list, options).map_err(|d| (names, d))?;
    Ok(Checked { program: staged, typed, symbols: SymbolTable::default(), mir, hbc, warnings })
}

/// Evaluates the function added for the site `id` in the stage `checked`.
fn evaluate(checked: &Checked, sites: &[Site], id: SiteId) -> Evaluation {
    let module = checked.program.module_named(&checked.program.module(sites[id].module).name);
    let def = module.and_then(|m| match checked.program.lookup(m, &function_name(id)) {
        Some(Binding::Def(d)) => Some(d),
        Some(Binding::Fns(fs)) => fs.first().copied(),
        _ => None,
    });
    let def = def.expect("a stage without errors declares the functions it added");
    evaluable::check(&checked.program, &checked.typed, def).map_err(Failure::NotEvaluable)?;
    let limits = Limits { steps: STEP_LIMIT, ..Limits::default() };
    let mut sandbox = Sandbox::default();
    let result = interpreter::evaluate(checked, def, limits, &mut sandbox);
    match sandbox.io {
        Some(what) => Err(Failure::Io(what)),
        None => result.map_err(|stop| match stop {
            Stop::OnlyAtRunTime(o) => Failure::OnlyAtRunTime(evaluable::reached(checked, &o)),
            stop => Failure::Stopped(stop),
        }),
    }
}

/// The sources with a function per site of `ready` appended to the site's module, and where the functions lie.
fn extend<'a>(
    program: &Program,
    base: &'a dyn SourceProvider,
    sites: &[Site],
    ready: &[SiteId],
) -> (Extended<'a>, Vec<Added>) {
    let mut appended: FxHashMap<PathBuf, String> = FxHashMap::default();
    let mut added = Vec::new();
    for &id in ready {
        let site = &sites[id];
        let m = program.module(site.module);
        let text = appended.entry(m.file.clone()).or_default();
        let start = m.source.len() + text.len();
        let (before, after) = site.function_around(program, &function_name(id));
        text.push_str(&before);
        let copy = m.source.len() + text.len();
        text.push_str(&m.source[site.span.lo..site.span.hi]);
        text.push_str(after);
        let function = Span::new(start, m.source.len() + text.len());
        added.push(Added { site: id, function, copy });
    }
    (Extended { base, appended }, added)
}

/// Locates the diagnostics of a stage in the original program (see the module documentation).
struct Locator<'a> {
    program: &'a Program,
    sites: &'a [Site],
    added: &'a [Added],
    /// the names of the stage's modules, by module id
    stage_modules: Vec<String>,
}

impl Locator<'_> {
    /// The errors among `diags`, which rejected the stage.
    fn rejected(&self, diags: Vec<Diag>) -> Rejected {
        let errors: Vec<Diag> = diags.into_iter().filter(|d| d.severity == Severity::Error).collect();
        let sites = errors.iter().filter_map(|d| self.added_at(self.original(d.module)?, d.span)).map(|a| a.site).collect();
        Rejected { errors: errors.into_iter().map(|d| self.locate(d)).collect(), sites }
    }

    /// The failure of `site`, with the code that prevents its evaluation located in the original program.
    fn failure(&self, failure: Failure, site: &Site) -> Failure {
        let located = |mut n: NotEvaluable| {
            n.at = self.location(n.at.0, n.at.1).unwrap_or((site.module, site.span));
            n
        };
        match failure {
            Failure::NotEvaluable(n) => Failure::NotEvaluable(located(n)),
            Failure::OnlyAtRunTime(n) => Failure::OnlyAtRunTime(located(n)),
            failure => failure,
        }
    }

    /// The diagnostic `d` located in the original program: a location the program does not have moves to the first
    /// site of the stage (the primary one) or is dropped (a label, a fix).
    fn locate(&self, mut d: Diag) -> Diag {
        let first = &self.sites[self.added[0].site];
        (d.module, d.span) = self.location(d.module, d.span).unwrap_or((first.module, first.span));
        d.labels.retain_mut(|l| match self.location(l.module, l.span) {
            Some(at) => {
                (l.module, l.span) = at;
                true
            }
            None => false,
        });
        let length = self.program.module(d.module).source.len();
        d.fixes.retain(|f| f.edits.iter().all(|e| e.span.hi <= length));
        d.parts = None;
        d
    }

    /// The module of the original program that the stage's module `module` is.
    fn original(&self, module: ModuleId) -> Option<ModuleId> {
        self.program.module_named(self.stage_modules.get(module.0 as usize)?)
    }

    /// The function added to the module `original` in which `span` starts.
    fn added_at(&self, original: ModuleId, span: Span) -> Option<&Added> {
        let in_function =
            |a: &&Added| self.sites[a.site].module == original && a.function.lo <= span.lo && span.lo < a.function.hi;
        self.added.iter().find(in_function)
    }

    /// The location in the original program of `span` in the stage's module `module`: the same module (by name) and
    /// span, or for a location in an added function, the site's expression. `None` for a module the program does
    /// not have.
    fn location(&self, module: ModuleId, span: Span) -> Option<(ModuleId, Span)> {
        let original = self.original(module)?;
        if span.lo < self.program.module(original).source.len() {
            return Some((original, span));
        }
        let a = self.added_at(original, span)?;
        let site = self.sites[a.site].span;
        let in_copy = span.lo >= a.copy && span.hi <= a.copy + (site.hi - site.lo);
        Some((original, if in_copy { Span::new(site.lo + span.lo - a.copy, site.lo + span.hi - a.copy) } else { site }))
    }
}
