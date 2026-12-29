//! The stack in the report (book: `hbc/stack.md`): the entries of the stack checks (`P`) hybrid borrow checking
//! left ([`entries`]), the errors for them where the program requires a proven stack bound ([`violations`],
//! [`missing_bound`]) and the line about the bounds of a built program ([`summary_line`]).

use crate::datastructures::instrumentation::{CheckCategory, EntryKind, ModeRequest, ReportEntry};
use crate::datastructures::stack::{
    CycleCall, EntryStack, MeasuredRecursion, NeedCheck, STACK_CHECK_ID as CHECK_ID, StackCheck, StackPlan, StackUse, Through,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::hbc::foreign_calls::noescape_hint;
use crate::passes::hbc::stack::MAX_PROVEN_DEPTH;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::items::{def_module, item_path, short_location};

use super::static_mode::{Request, Requirements};

/// The letter of the ids of stack checks.
pub(super) const CODE: char = 'P';

const CHECKED: &str = "What is checked: when the function is entered, the program checks at run time that enough \
                       stack remains for everything that runs before the next such check. If not, the program panics \
                       instead of overflowing the stack.";

const HINT: &str = "bound the depth with a parameter: an unsigned integer with a precondition (`u32 depth: depth <= \
                    64`) that every recursive call passes as `depth - 1`; or by a cursor that the functions pass on by \
                    link and consume before every recursive call (`s.at += 1` after testing `s.at < s.toks.len`), with \
                    a precondition that bounds the sequence (`s.toks.len <= 4096`); or replace the recursion by a loop \
                    with an explicit work list.";

const DESTRUCTION_HINT: &str = "destroy the value outside of the destructor (for example, move it out to the \
                                 code that destroys the receiver), so that destroying one value runs the destructor \
                                 only once.";

const NEED_CHECKED: &str = "What is checked: before the call, the program checks once that the stack holds the \
                            deepest recursion the measure allows: one round of the recursion's functions per element \
                            of the sequence after the position, and one more. The functions of the recursion check \
                            nothing themselves. If the stack is too small, the program panics instead of overflowing \
                            it.";

/// "`f`" for the function or type `def`.
fn name(program: &Program, def: DefId) -> String {
    format!("`{}`", item_path(program, def))
}

/// Whether a call of the cycle of `check` is a destruction that runs a destructor.
fn through_destruction(check: &StackCheck) -> bool {
    check.calls.iter().any(|c| c.destroys.is_some())
}

/// The call `call` of `callee` in words: "calls `g`", or "destroys a value whose destruction runs `T::drop`".
fn step(program: &Program, call: &CycleCall, callee: DefId) -> String {
    match call.destroys {
        Some(_) => format!("destroys a value whose destruction runs {}", name(program, callee)),
        None => format!("calls {}", name(program, callee)),
    }
}

/// "`even` calls `odd`, which calls `even` again": the cycle of `check` in words.
fn cycle_text(program: &Program, check: &StackCheck) -> String {
    let head = name(program, check.func);
    let how = match check.through {
        Some(Through::Pointer) => " (through a function pointer)".to_string(),
        Some(Through::Foreign(f)) => format!(" (through the C function {})", name(program, f)),
        None => String::new(),
    };
    if check.cycle.len() <= 1 && !through_destruction(check) {
        return format!("{head} calls itself{how}");
    }
    let next = check.cycle.iter().skip(1).chain([&check.func]);
    let steps: Vec<String> = check.calls.iter().zip(next).map(|(call, callee)| step(program, call, *callee)).collect();
    format!("{head} {} again{how}", steps.join(", which "))
}

/// The calls of the cycle of `check`, each with its module and a label ("calls `odd` again here").
fn call_labels(program: &Program, check: &StackCheck) -> Vec<(ModuleId, Span, String)> {
    let next = check.cycle.iter().skip(1).chain([&check.func]);
    let label = |(call, callee): (&CycleCall, &DefId)| {
        let again = if *callee == check.func { " again" } else { "" };
        let what = match call.destroys {
            None if call.caller == *callee => "calls itself here".to_string(),
            None => format!("calls {}{again} here", name(program, *callee)),
            Some(ty) => format!(
                "destroys a value here whose destruction runs {}{again} (the destructor of {})",
                name(program, *callee),
                name(program, ty)
            ),
        };
        (def_module(program, call.caller), call.span, what)
    };
    check.calls.iter().zip(next).map(label).collect()
}

/// Why the depth of the cycle of `check` is not proven.
fn why_unproven(check: &StackCheck) -> &'static str {
    match (check.through, through_destruction(check), check.cycle.len()) {
        (Some(Through::Foreign(_)), _, _) => {
            "Why it can't be proven: the C function may call every function of the program that C code was given, also \
             one that leads back here."
        }
        (Some(Through::Pointer), _, _) => {
            "Why it can't be proven: the compiler does not know which function the function pointer holds, so the \
             call may reach every function whose address is taken, also one that leads back here."
        }
        (None, true, _) => {
            "Why it can't be proven: destroying a value runs the destructors of everything it contains, so a \
             destructor that destroys a value containing its own type runs again, as deep as such values nest in the data."
        }
        (None, false, 0 | 1) => {
            "Why it can't be proven: the stack a program needs has a bound only if the depth of every recursion has \
             one, and no measure with a known bound gets smaller in every recursive call: neither a parameter nor a \
             cursor over the fields behind a link (`s.toks.len - s.at`)."
        }
        (None, false, _) => {
            "Why it can't be proven: the stack a program needs has a bound only if the depth of every recursion has \
             one, and no measure with a known bound gets smaller on every cycle of these calls (the depth of \
             mutual recursion is proven only by a cursor over the fields behind a link the functions pass on, \
             `s.toks.len - s.at`)."
        }
    }
}

/// How to remove the stack check of `check`.
fn hint(program: &Program, check: &StackCheck) -> String {
    let general = if through_destruction(check) { DESTRUCTION_HINT } else { HINT };
    match check.through {
        Some(Through::Foreign(f)) => {
            noescape_hint(program, f).map_or(general.to_string(), |quiet| format!("{quiet}; else {general}"))
        }
        _ => general.to_string(),
    }
}

/// The headline of the stack check `check`.
fn message(program: &Program, check: &StackCheck) -> String {
    format!("{}, and the compiler cannot bound how deep the recursion goes", cycle_text(program, check))
}

/// "`f`" or "`f`, `g` and `h`": the functions of a recursion.
fn functions(program: &Program, funcs: &[DefId]) -> String {
    let names: Vec<String> = funcs.iter().map(|f| name(program, *f)).collect();
    match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => names.concat(),
    }
}

/// "`f` passes" or "`f` and `g` pass": the functions of a recursion as the subject of `verb` (in the plural).
fn functions_doing(program: &Program, funcs: &[DefId], verb: &str) -> String {
    let ending = if funcs.len() == 1 { if verb.ends_with('s') { "es" } else { "s" } } else { "" };
    format!("{} {verb}{ending}", functions(program, funcs))
}

/// The headline of the check `check` before a call that enters the measured recursion `m`.
fn need_message(program: &Program, m: &MeasuredRecursion, check: &NeedCheck) -> String {
    let callee = name(program, check.callee);
    match m.bound {
        Some(rounds) => format!(
            "the call of {callee} enters a recursion as deep as `{}`, which preconditions bound to {rounds} rounds: \
             more than the {MAX_PROVEN_DEPTH} nested calls a proven depth may have",
            m.measure
        ),
        None => format!(
            "the call of {callee} enters a recursion as deep as `{}`, which has no bound known when the program is \
             built",
            m.measure
        ),
    }
}

/// Why the depth of the measured recursion `m` is not proven.
fn need_why(program: &Program, m: &MeasuredRecursion) -> String {
    let unproven = match m.bound {
        Some(rounds) => format!(
            "but the preconditions bound the length of the sequence only to {rounds} rounds, and a proven depth has \
             at most {MAX_PROVEN_DEPTH} nested calls"
        ),
        None => "but nothing bounds the length of the sequence when the program is built".to_string(),
    };
    format!(
        "Why it can't be proven: {} on a link to a cursor that every cycle of calls consumes, so the depth is at \
         most `{} + 1` rounds of the recursion; {unproven}.",
        functions_doing(program, &m.funcs, "pass"),
        m.measure
    )
}

/// How to remove the check before a call that enters the measured recursion `m`.
fn need_hint(program: &Program, m: &MeasuredRecursion, check: &NeedCheck) -> String {
    let len = m.measure.split(" - ").next().unwrap_or(&m.measure);
    let how = if m.bound.is_some() { "bound the sequence more tightly" } else { "bound the sequence" };
    format!(
        "{how} by a precondition of {} (`{len} <= 4096`): the depth is then proven and the check disappears; or \
         replace the recursion by a loop with an explicit work list.",
        name(program, check.callee)
    )
}

/// The report entry of the check `check` before a call that enters the measured recursion `m`.
fn need_entry(program: &Program, m: &MeasuredRecursion, check: &NeedCheck) -> ReportEntry {
    let module = def_module(program, check.caller);
    let (file, line, col) = short_location(program, module, check.span.lo);
    ReportEntry {
        id: check.id.clone(),
        kind: EntryKind::Check,
        category: "stack".to_string(),
        location: format!("{file}:{line}:{col}"),
        operation: format!("calling `{}`", item_path(program, check.callee)),
        message: need_message(program, m, check),
        explanation: vec![NEED_CHECKED.to_string(), need_why(program, m)],
        checks: Some(format!("that the stack holds `{} + 1` rounds of the recursion", m.measure)),
        reasons: vec![format!("{} as deep as `{}` allows", functions_doing(program, &m.funcs, "recurse"), m.measure)],
        unproven: vec![format!("a bound of `{}`", m.measure)],
        hints: vec![need_hint(program, m, check)],
        observed_by: Vec::new(),
        rt: None,
        site: (module, check.span),
        related: Vec::new(),
        fixes: Vec::new(),
        inside: None,
        called_at: Vec::new(),
        links_from: Vec::new(),
        in_loop_copy: false,
    }
}

/// The report entries of the stack checks of `plan`, each with its function and source position.
pub(super) fn entries(program: &Program, plan: &StackPlan) -> Vec<(DefId, usize, ReportEntry)> {
    let entry = |check: &StackCheck| {
        let module = def_module(program, check.func);
        let (file, line, col) = short_location(program, module, check.span.lo);
        let entry = ReportEntry {
            id: CHECK_ID.to_string(),
            kind: EntryKind::Check,
            category: "stack".to_string(),
            location: format!("{file}:{line}:{col}"),
            operation: format!("entering `{}`", item_path(program, check.func)),
            message: message(program, check),
            explanation: vec![CHECKED.to_string(), why_unproven(check).to_string()],
            checks: Some("that enough stack remains for everything that runs before the next stack check".to_string()),
            reasons: vec![cycle_text(program, check)],
            unproven: vec!["how deep the recursion goes".to_string()],
            hints: vec![hint(program, check)],
            observed_by: Vec::new(),
            rt: None,
            site: (module, check.span),
            related: call_labels(program, check)
                .into_iter()
                .filter(|(m, _, _)| *m == module)
                .map(|(_, span, what)| (span, what))
                .collect(),
            fixes: Vec::new(),
            inside: None,
            called_at: Vec::new(),
            links_from: Vec::new(),
            in_loop_copy: false,
        };
        (check.func, check.span.lo, entry)
    };
    let needs = plan.need_checks().map(|(k, c)| (c.caller, c.span.lo, need_entry(program, &plan.measured[k], c)));
    plan.checks.iter().map(entry).chain(needs).collect()
}

/// One error per stack check of `plan` in a function that requires a proven stack bound (static or strict mode for
/// stack checks, `stack`: an `assume` cannot state how deep a recursion goes, so both modes require the proof).
pub fn violations(requirements: &Requirements, program: &Program, plan: &StackPlan) -> Vec<Diag> {
    let violation = |check: &StackCheck| {
        // a recursion through the program's own functions (a callback) is the program's, not the library's
        let decl = if check.cycle.iter().all(|f| requirements.in_library(*f)) {
            requirements.of(check.func)
        } else {
            requirements.without_library_rule(check.func)
        };
        let request = Request::for_category(&decl, CheckCategory::Stack)?;
        let item = item_path(program, check.func);
        let msg = format!("a proven stack bound forbids the runtime stack check {CHECK_ID} in `{item}`: {}", message(program, check));
        let module = def_module(program, check.func);
        let diag = Diag::new(Severity::Error, module, check.span, msg)
            .label(module, check.span, format!("`{item}` would check the stack here, when it is entered"));
        let diag = call_labels(program, check)
            .into_iter()
            .fold(diag, |d, (module, span, what)| d.label(module, span, what))
            .note(CHECKED)
            .note(why_unproven(check))
            .hint(hint(program, check));
        Some(request.explain(program, diag))
    };
    let need_violation = |(k, check): (usize, &NeedCheck)| {
        let m = &plan.measured[k];
        let decl = if m.funcs.iter().chain([&check.caller]).all(|f| requirements.in_library(*f)) {
            requirements.of(check.caller)
        } else {
            requirements.without_library_rule(check.caller)
        };
        let request = Request::for_category(&decl, CheckCategory::Stack)?;
        let item = item_path(program, check.caller);
        let message = need_message(program, m, check);
        let msg = format!("a proven stack bound forbids the runtime stack check {} in `{item}`: {message}", check.id);
        let module = def_module(program, check.caller);
        let diag = Diag::new(Severity::Error, module, check.span, msg)
            .label(module, check.span, "the stack would be checked here, before the call".to_string())
            .note(NEED_CHECKED)
            .note(need_why(program, m))
            .hint(need_hint(program, m, check));
        Some(request.explain(program, diag))
    };
    plan.checks.iter().filter_map(violation).chain(plan.need_checks().filter_map(need_violation)).collect()
}

/// Replaces the C names of the functions of the program (`oof_f_N`) in the reasons why an entry point of `stack`
/// has no bound by the paths and locations of the functions in the source.
pub fn name_functions(program: &Program, stack: &mut StackUse) {
    for why in stack.entries.iter_mut().filter_map(|e| e.unbounded.as_mut()) {
        *why = source_names(program, why);
    }
}

/// `text` with every C name `oof_f_N` of a declared function replaced by "`path` (file:line:col)".
fn source_names(program: &Program, text: &str) -> String {
    const PREFIX: &str = "oof_f_";
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(PREFIX) {
        let digits = rest[at + PREFIX.len()..].bytes().take_while(u8::is_ascii_digit).count();
        let end = at + PREFIX.len() + digits;
        let starts_word = !rest[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_');
        let ends_word = !rest[end..].starts_with(|c: char| c.is_alphanumeric() || c == '_');
        let def = rest[at + PREFIX.len()..end].parse::<u32>().ok().map(DefId);
        out.push_str(&rest[..at]);
        match def.filter(|d| starts_word && ends_word && (d.0 as usize) < program.defs.len()) {
            Some(def) => {
                let module = def_module(program, def);
                let (file, line, col) = short_location(program, module, program.def(def).span.lo);
                out.push_str(&format!("`{}` ({file}:{line}:{col})", item_path(program, def)));
            }
            None => out.push_str(&rest[at..end]),
        }
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

/// The error of a build that requires a proven stack bound for the whole program by `request` (`--static`,
/// `--strict=stack`) and has none: an entry point of `stack` has no bound. `None` if every entry point has one.
pub fn missing_bound(stack: &StackUse, request: ModeRequest) -> Option<String> {
    let (entry, why) = stack.entries.iter().find_map(|e| e.unbounded.as_ref().map(|why| (&e.entry, why)))?;
    let others = request.categories().without(CheckCategory::Stack).names().join(",");
    let keyword = request.mode.keyword();
    let without = if others.is_empty() { format!("without `--{keyword}=stack`") } else { format!("with `--{keyword}={others}`") };
    Some(format!(
        "error: a proven stack bound is requested (`{}`), but the generated code of `{entry}` has none: {why}\n  \
         note: the bound is computed on the generated code, which also contains the functions the compiler generates \
         (destruction, ownership walks: `oof_<what>_N`) and the runtime (`oofrt_*`); the stack checks of the program \
         cut only the recursions its own calls form, so a recursion through generated code keeps the stack use \
         unknown\n  \
         hint: the plan of the stack checks sees the calls of the program and the destructors that destruction \
         runs, so a cycle it misses is a defect of the compiler (please report it with the program); until it is \
         fixed, build {without}, where the guard page of the system catches an overflow",
        request.flag(CheckCategory::Stack)
    ))
}

/// The stack the main thread usually has: the default limit of Linux and macOS (`ulimit -s`).
const USUAL_MAIN_STACK: u64 = 8 << 20;

/// The line about the stack printed after a build: the bound of every entry point, or why there is none.
pub fn summary_line(stack: &StackUse) -> String {
    let unbounded = stack.entries.iter().find_map(|e| e.unbounded.as_ref().map(|why| (&e.entry, why)));
    if let Some((entry, why)) = unbounded {
        return format!("stack: no bound for {entry}: {why}");
    }
    let bytes = |e: &EntryStack| e.bytes.unwrap_or(0);
    let (main, contexts) = match stack.entries.split_first() {
        Some((main, contexts)) => (bytes(main), contexts),
        None => return "stack: no entry point".to_string(),
    };
    let contexts = match contexts.iter().map(bytes).max() {
        Some(most) => format!(", a task at most {most} bytes"),
        None => String::new(),
    };
    let external = match stack.stated {
        None => format!("{} bytes of each bound are the allowance for the C library", stack.external),
        Some(most) => format!(
            "C functions count with their `@stack_size`, at most {most} bytes, or with {} bytes",
            stack.external
        ),
    };
    match stack.reserve {
        Some(reserve) if !stack.proven() => format!(
            "stack: not bounded statically, the stack checks keep {reserve} bytes in reserve; up to its first check \
             main needs at most {main} bytes{contexts} ({external})"
        ),
        _ => {
            // (the program does not check the bound of main against the stack the system gives it)
            let excess = if main > USUAL_MAIN_STACK { ", more than the 8 MiB a main thread usually has" } else { "" };
            format!("stack: proven, main needs at most {main} bytes{excess}{contexts} ({external})")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::instrumentation::{CheckCategories, StaticMode, StaticOrigin};

    fn entry(name: &str, bytes: Option<u64>, checked: bool, unbounded: Option<&str>) -> EntryStack {
        EntryStack { entry: name.to_string(), bytes, checked, unbounded: unbounded.map(str::to_string) }
    }

    #[test]
    fn the_summary_names_the_bounds() {
        let stack = StackUse {
            entries: vec![entry("main", Some(500), false, None), entry("worker", Some(900), false, None)],
            reserve: None,
            external: 100, stated: None,
            budgets: Vec::new(),
        };
        let line = summary_line(&stack);
        assert!(line.starts_with("stack: proven, main needs at most 500 bytes, a task at most 900 bytes"), "{line}");
    }

    #[test]
    fn the_summary_says_when_main_needs_more_than_its_usual_stack() {
        let line = |bytes| {
            let entries = vec![entry("main", Some(bytes), false, None)];
            summary_line(&StackUse { entries, reserve: None, external: 100, stated: None, budgets: Vec::new() })
        };
        assert!(line((8 << 20) + 1).contains("8388609 bytes, more than the 8 MiB a main thread usually has ("));
        assert!(!line(8 << 20).contains("more than"));
    }

    #[test]
    fn the_summary_names_the_reserve_of_the_checks() {
        let stack = StackUse { entries: vec![entry("main", Some(64), true, None)], reserve: Some(312), external: 100, stated: None, budgets: Vec::new() };
        assert!(summary_line(&stack).contains("the stack checks keep 312 bytes in reserve"));
    }

    #[test]
    fn a_missing_bound_explains_itself() {
        let why = "recursion without a stack check: oof_check_1 -> oofrt_work_run -> oof_check_1";
        let stack = StackUse { entries: vec![entry("main", None, false, Some(why))], reserve: None, external: 100, stated: None, budgets: Vec::new() };
        let request = |named| ModeRequest { mode: StaticMode::Checks, named, origin: StaticOrigin::Program };
        let error = missing_bound(&stack, request(None)).expect("no bound");
        assert!(error.contains("(`--static`)") && error.contains("build with `--static=memory,bounds,arith,contract`"), "{error}");
        assert!(error.contains(&format!("the generated code of `main` has none: {why}")), "{error}");
        assert!(error.contains("\n  note: ") && error.contains("\n  hint: "), "{error}");
        let proven = StackUse { entries: vec![entry("main", Some(64), false, None)], reserve: None, external: 100, stated: None, budgets: Vec::new() };
        assert_eq!(missing_bound(&proven, request(None)), None);
        let only_stack = request(Some(CheckCategories::default().with(CheckCategory::Stack)));
        let error = missing_bound(&stack, only_stack).expect("no bound");
        assert!(error.contains("(`--static=stack`)") && error.contains("build without `--static=stack`"), "{error}");
    }

    #[test]
    fn the_summary_says_why_there_is_no_bound() {
        let why = "recursion without a stack check: a -> a";
        let stack = StackUse { entries: vec![entry("main", None, false, Some(why))], reserve: None, external: 100, stated: None, budgets: Vec::new() };
        assert_eq!(summary_line(&stack), format!("stack: no bound for main: {why}"));
    }
}
