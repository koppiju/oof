//! Expansion of library annotations (D239, `docs/language-reference/src/items/annotations.md#expansion`): runs the
//! generator of every `@impl(Trait)` whose trait a library function declares `@implements(Trait)`, and appends the
//! code it returns to the module of the requesting type. It runs after compile-time evaluation (03) and before the
//! type checker (04), so it shares the number of the passes it sits between.
//!
//! 1. **Requests** (`requests`): the generators, their helper attributes and the requests, found on the syntax trees.
//!    A program without requests costs one scan of its items.
//! 2. **Run**: one stage of the pipeline, as compile-time evaluation runs it (`const_stages::check_stage`): the
//!    program's sources with a function per request appended to the requesting module,
//!    `[char] __oofc_expand_3() { derive(&Struct(..)).text() }`, which describes the type (`describe`), calls the
//!    generator with the settings of the request (`settings`) and returns the text of the `Code` it returns. The added code resolves its names in `std.meta`, the
//!    generator's name in the generator's module (scopes, `datastructures::expansions`). Each function runs on the
//!    MIR interpreter, sandboxed (no input or output) and within [`STEP_LIMIT`] steps.
//! 3. **Splice** (`splice`): the text becomes a region appended to the requesting module's source; the parts
//!    that came from the user's declaration resolve in the user's module, the rest in the generator's module
//!    (hygiene). Each of these parts must stand for itself (`parts`). The driver loads the program again with the regions ([`Expanded`]), and the generated code goes
//!    through every later pass like the user's own: types, hybrid borrow checking, the report.
//!
//! A request whose generator fails or reports an error gets a [`placeholder`] instead, so that the uses of the type as
//! an implementation of the trait are not errors too.
//!
//! Requests are independent (a generator sees the user's declaration, not other generators' output), so the
//! generators run once, all in the same stage.

mod data_types;
mod describe;
mod parts;
mod placeholder;
mod report;
mod requests;
mod settings;
mod splice;
#[cfg(test)]
mod tests;

use std::path::PathBuf;

use self::report::Failure;
use self::requests::{Generator, Request};
use self::splice::{Output, UserPart};
use crate::datastructures::const_values::EXPAND_FN_PREFIX;
use crate::datastructures::expansions::{Expansion, Expansions, Origin, Scope};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::driver::Checked;
use crate::interpreter::{self, Limits, Sandbox, Stop};
use crate::passes::const_stages::{self, Extended, STEP_LIMIT, Sources};
use crate::passes::resolver::{Binding, Program};
use crate::utils::diag::{Diag, Diags, Severity};
use crate::utils::fx_hash::FxHashMap;

/// The module whose names the added functions use.
const META: &str = "std.meta";

/// The code generated for a program: the text appended to each file and where it lies.
#[derive(Debug, Clone, Default)]
pub struct Expanded {
    /// the text appended to each file
    pub appended: FxHashMap<PathBuf, String>,
    regions: Vec<Region>,
}

/// A part of the generated code that came from the user's declaration.
#[derive(Debug, Clone, Copy)]
struct SplicedPart {
    span: Span,
    origin: Origin,
    /// where the user wrote it, if that is known
    written: Option<Span>,
}

/// The code generated for one request, located by module names (the program is loaded again with it).
#[derive(Debug, Clone)]
struct Region {
    module: String,
    /// the module whose names the code uses
    names_of: String,
    /// the code in the module's extended source
    span: Span,
    /// the parts of `span` that came from the user's declaration
    user: Vec<SplicedPart>,
    request: Span,
    /// the name of the requesting type in its declaration
    declared: Span,
    trait_name: String,
    type_name: String,
    generator: String,
    /// it is a placeholder for code that was not generated
    missing: bool,
}

impl Expanded {
    /// The expansions of `program`, loaded with the appended text: the regions and their scopes.
    pub fn expansions(&self, program: &Program) -> Expansions {
        let (mut list, mut scopes) = (Vec::new(), Vec::new());
        for r in &self.regions {
            let (Some(module), Some(names_of)) = (program.module_named(&r.module), program.module_named(&r.names_of))
            else {
                continue;
            };
            scopes.push(Scope::own(module, r.span, names_of));
            scopes.extend(r.user.iter().map(|&SplicedPart { span, origin, written }| Scope {
                module,
                span,
                resolves_in: module,
                origin,
                written,
                declared_for: Some(r.declared),
            }));
            list.push(Expansion {
                module,
                region: r.span,
                request: r.request,
                trait_name: r.trait_name.clone(),
                type_name: r.type_name.clone(),
                generator: r.generator.clone(),
                missing: r.missing,
            });
        }
        Expansions::new(list, scopes)
    }
}

/// Runs the generators of the `@impl(..)` requests of `program` (loaded from `sources`, see the module
/// documentation). `None` if the program has no requests; else the generated code, with the errors in `diags`.
pub fn run(program: &Program, sources: Sources, diags: &mut Diags) -> Option<Expanded> {
    let generators = requests::generators(program);
    if generators.is_empty() {
        return None;
    }
    let requests = requests::requests(program, &generators);
    if requests.is_empty() {
        return None;
    }
    let helpers = requests::helpers(program);
    let stage = Stage::new(program, &generators, &requests, &helpers);
    let extended = Extended::new(sources.provider, stage.appended.clone());
    let checked = match const_stages::check_stage(sources, &extended, program.consts.for_stage(), |p| stage.scopes(p)) {
        Ok(checked) => checked,
        Err((modules, errors)) => {
            diags.list.extend(errors.into_iter().filter(|d| d.severity == Severity::Error).map(|d| stage.locate(&modules, d)));
            let mut expanded = Expanded::default();
            requests.iter().for_each(|r| expanded.add_placeholder(program, r, &generators[r.generator]));
            return Some(expanded);
        }
    };
    let mut expanded = Expanded::default();
    for (i, request) in requests.iter().enumerate() {
        let generator = &generators[request.generator];
        let trait_name = program.def(generator.trait_).name.clone();
        let produced = match run_one(&checked, program, request, i) {
            Ok(Output::Code { text, user }) => checked_code(program, request, generator, &trait_name, (text, user)),
            Ok(Output::Error { at, message }) => {
                let at = stage.descriptions[i].spans.get(at).copied().unwrap_or(request.span);
                Err(report::reported(request, generator, &trait_name, at, &message))
            }
            Err(failure) => {
                Err(report::failed(request, generator, &trait_name, generator_span(program, generator), &failure))
            }
        };
        match produced {
            Ok((text, user)) => expanded.add(program, request, generator, text, user),
            Err(d) => {
                // (what is wrong with the generator itself is reported once for all its requests)
                if !diags.list.iter().any(|e| (e.module, e.span, &e.msg) == (d.module, d.span, &d.msg)) {
                    diags.push(d);
                }
                expanded.add_placeholder(program, request, generator);
            }
        }
    }
    Some(expanded)
}

/// The code `text` that `generator` returned for `request`, with the parts `user` that came from the user, once each of them
/// stands for itself; or the error that it cannot be used.
fn checked_code(
    program: &Program,
    request: &Request,
    generator: &Generator,
    trait_name: &str,
    (text, mut user): (String, Vec<UserPart>),
) -> Result<(String, Vec<UserPart>), Diag> {
    let source = &program.module(request.module).source;
    parts::locate(request, source, &text, &mut user);
    let code = parts::isolate(&text, &user).map_err(|bad| report::bad_part(request, generator, trait_name, source, &bad))?;
    if !generator.allows_unsafe
        && let Some(at) = parts::own_unsafe(&code.0, &code.1)
    {
        let text = code.1.iter().find(|p| p.span.contains(at)).and_then(|p| p.written);
        return Err(report::undeclared_unsafe(request, generator, trait_name, text));
    }
    Ok(code)
}

impl Expanded {
    /// Appends the code `text` that `generator` produced for `request` (`user`: the ranges from the user's
    /// declaration) to the request's module.
    fn add(&mut self, program: &Program, request: &Request, generator: &Generator, text: String, user: Vec<UserPart>) {
        self.append(program, request, generator, (generator.module, text, user), false);
    }

    /// Appends the impl that stands in for the one that `generator` did not produce for `request`.
    fn add_placeholder(&mut self, program: &Program, request: &Request, generator: &Generator) {
        let (text, ty) = placeholder::placeholder(program, request, generator);
        self.append(program, request, generator, (program.def(generator.trait_).module, text, vec![UserPart { span: ty, is_expr: false, written: None, is_code: false }]), true);
    }

    /// Appends `text`, whose names are those of the module `names_of` except in the ranges `user`, to the module of
    /// `request`.
    fn append(
        &mut self,
        program: &Program,
        request: &Request,
        generator: &Generator,
        (names_of, text, user): (ModuleId, String, Vec<UserPart>),
        missing: bool,
    ) {
        let m = program.module(request.module);
        let appended = self.appended.entry(m.file.clone()).or_default();
        appended.push('\n');
        let lo = m.source.len() + appended.len();
        appended.push_str(&text);
        appended.push('\n');
        let user_part = |part: UserPart| {
            let span = Span::new(lo + part.span.lo, lo + part.span.hi);
            let origin = if part.is_expr { Origin::UserExpr(span.lo) } else { Origin::User };
            SplicedPart { span, origin, written: part.written }
        };
        self.regions.push(Region {
            module: m.name.clone(),
            names_of: program.module(names_of).name.clone(),
            span: Span::new(lo, lo + text.len()),
            user: user.into_iter().map(user_part).collect(),
            request: request.span,
            declared: request.type_ident().map_or(request.span, |name| name.span),
            trait_name: program.def(generator.trait_).name.clone(),
            type_name: request.type_name().to_string(),
            generator: generator.name.clone(),
            missing,
        });
    }
}

/// The name of the function the stage adds for the request `i`.
fn function_name(i: usize) -> String {
    format!("{EXPAND_FN_PREFIX}{i}")
}

/// Runs the function added for the request `i` (of `program`'s `request`) in the stage `checked`: the rendered code.
fn run_one(checked: &Checked, program: &Program, request: &Request, i: usize) -> Result<Output, Failure> {
    let module = checked.program.module_named(&program.module(request.module).name);
    let def = match module.and_then(|m| checked.program.lookup(m, &function_name(i))) {
        Some(Binding::Fns(fs)) => fs[0],
        Some(Binding::Def(d)) => d,
        _ => unreachable!("a stage without errors declares the functions it added"),
    };
    const_stages::check_evaluable(&checked.program, &checked.typed, def).map_err(Failure::NotEvaluable)?;
    let limits = Limits { steps: STEP_LIMIT, heap_bytes: 256 << 20, ..Limits::default() };
    let mut sandbox = Sandbox::default();
    let result = interpreter::evaluate_text(checked, def, limits, &mut sandbox);
    if let Some(what) = sandbox.io {
        return Err(Failure::Io(what));
    }
    let bytes = result.map_err(|stop| match stop {
        Stop::OnlyAtRunTime(o) => Failure::OnlyAtRunTime(const_stages::reached(checked, &o)),
        stop => Failure::Stopped(stop),
    })?;
    Ok(splice::read(&String::from_utf8_lossy(&bytes)))
}

/// The name of the generator's declaration.
fn generator_span(program: &Program, generator: &Generator) -> Span {
    let found = program.module(generator.module).ast.items.iter().find_map(|item| match &item.kind {
        crate::datastructures::ir::ast::ItemKind::Fn(f) if f.sig.name.name == generator.name => Some(f.sig.name.span),
        _ => None,
    });
    found.unwrap_or_default()
}

/// The stage that runs the generators: the text appended to each requesting module and where its parts resolve.
struct Stage<'p> {
    program: &'p Program,
    appended: FxHashMap<PathBuf, String>,
    descriptions: Vec<describe::Description>,
    /// per request: its module, the added function, and the generator's name in it (extended source)
    added: Vec<(ModuleId, Span, Span)>,
    generator_modules: Vec<ModuleId>,
    /// the requests' spans, by request
    requests: Vec<Span>,
}

impl<'p> Stage<'p> {
    /// The functions for `requests` of the `generators` (with the `helpers`) appended to the requesting modules.
    fn new(
        program: &'p Program,
        generators: &[Generator],
        requests: &[Request],
        helpers: &[requests::Helper],
    ) -> Stage<'p> {
        let mut stage = Stage {
            program,
            appended: FxHashMap::default(),
            descriptions: Vec::new(),
            added: Vec::new(),
            generator_modules: Vec::new(),
            requests: requests.iter().map(|r| r.span).collect(),
        };
        for (i, r) in requests.iter().enumerate() {
            let generator = &generators[r.generator];
            let m = program.module(r.module);
            let description = describe::describe(program, r, helpers, generator, &function_name(i));
            let text = stage.appended.entry(m.file.clone()).or_default();
            let start = m.source.len() + text.len();
            text.push_str(&description.functions);
            text.push_str(&format!("\n[char] {}() {{ ", function_name(i)));
            let name_lo = m.source.len() + text.len();
            text.push_str(&generator.name);
            let name = Span::new(name_lo, name_lo + generator.name.len());
            let settings = settings::settings(program, &m.source, r.settings, generator);
            text.push_str(&format!("(&{}{settings}).text() }}\n", description.text));
            let function = Span::new(start, m.source.len() + text.len());
            stage.added.push((r.module, function, name));
            stage.generator_modules.push(generator.module);
            stage.descriptions.push(description);
        }
        stage
    }

    /// The scopes of the added text in the loaded stage `staged`: `std.meta`, except the names of the generators and of the
    /// added functions.
    fn scopes(&self, staged: &Program) -> Expansions {
        let mut scopes = Vec::new();
        let Some(meta) = staged.module_named(META) else { return Expansions::default() };
        let staged_id = |m: ModuleId| staged.module_named(&self.program.module(m).name);
        for m in &self.program.modules {
            let Some(text) = self.appended.get(&m.file) else { continue };
            let Some(module) = staged_id(m.id) else { continue };
            let lo = m.source.len();
            scopes.push(Scope::own(module, Span::new(lo, lo + text.len()), meta));
            // (one in a text of the user is no name)
            scopes.extend(text.match_indices(EXPAND_FN_PREFIX).map(|(at, _)| {
                let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_';
                let len = text[at..].find(|c| !is_name(c)).unwrap_or(text.len() - at);
                Scope::own(module, Span::new(lo + at, lo + at + len), module)
            }));
        }
        for (&(module, _, name), &generator) in self.added.iter().zip(&self.generator_modules) {
            if let (Some(module), Some(generator)) = (staged_id(module), staged_id(generator)) {
                scopes.push(Scope::own(module, name, generator));
            }
        }
        Expansions::new(Vec::new(), scopes)
    }

    /// The error `d` of the stage (whose modules are named `modules`) located in the original program: a location in
    /// the added text moves to the request whose function contains it (the first request of the module otherwise).
    fn locate(&self, modules: &[String], mut d: Diag) -> Diag {
        let original = |m: ModuleId| modules.get(m.0 as usize).and_then(|name| self.program.module_named(name));
        let Some(module) = original(d.module) else { return d };
        d.module = module;
        if d.span.lo >= self.program.module(module).source.len() {
            let i = self.added.iter().position(|(m, f, _)| *m == module && f.contains(d.span));
            let i = i.or_else(|| self.added.iter().position(|(m, _, _)| *m == module)).unwrap_or(0);
            d.span = self.requests.get(i).copied().unwrap_or_default();
            d.notes.insert(0, "in the function the compiler adds to run the generator of this `@impl(..)`".into());
        }
        d.labels.retain_mut(|l| match original(l.module) {
            Some(m) if l.span.hi <= self.program.module(m).source.len() => {
                l.module = m;
                true
            }
            _ => false,
        });
        d.parts = None;
        d.fixes.clear();
        d
    }
}
