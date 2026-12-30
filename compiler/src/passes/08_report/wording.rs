//! The plain-language texts of the report (D133): the headline of an entry, which says what happens and why it needs
//! a runtime operation ([`message`]), its explanation in complete sentences ([`explanation`]: what is checked, why it
//! can't be proven, why an old value may not be `none`), how to remove it ([`hints`]), and what a bookkeeping
//! operation does for the checks that need it ([`purpose`]). The texts avoid the internal
//! terms of the analysis (no "stored link", no "observed by"): they are read by programmers who want to drive their
//! program to zero runtime checks.

use std::collections::BTreeSet;

use crate::datastructures::instrumentation::{
    EntryKind, RECURSIVE_CALL, Reason, ReasonKind, ReportEntry, SourceSite, ViewHolder, is_distinct_locks,
    is_guard_claim, is_sync_move,
};
use crate::datastructures::ir::mir::RtKind;

/// The note of a check that states an invariant of the program's data structure (D187).
const INVARIANT: &str = "What kind of check: an invariant of your data structure rather than a gap of the \
                         compiler's analysis. An object removed from a structure must not stay linked from what \
                         remains, and whether it is depends on the data the program has built, not on the code \
                         around the removal (a C program would leave a dangling pointer here).";

/// How to remove a precondition check whose reasons carry no remedy of their own.
const PRECONDITION_HINT: &str = "test the condition before the call (`if .. { .. }`), or add it to the preconditions of \
                                 the calling function, so that its callers establish it; `@static(contract)` on the calling \
                                 function turns the check into an error that requires a proof.";

/// What a check (or the test of a memory predicate) of kind `kind` with these reasons verifies at run time; `None`
/// for bookkeeping and blocking operations.
pub fn checks(kind: RtKind, operation: &str, reasons: &[Reason]) -> Option<String> {
    Some(match kind {
        RtKind::LifetimeCheck => "that no link still points into the value when it is destroyed",
        RtKind::RelocationCheck => {
            "that no link or slice points into the elements of the growable array when they may move"
        }
        RtKind::AccessCheck if is_distinct_locks(operation) => DISTINCT_GOAL,
        RtKind::AccessCheck => return Some(access_goal(reasons)),
        RtKind::OwnershipCheck => "that the object does not end up owning itself (an ownership cycle)",
        RtKind::BoundsCheck => "that the index is smaller than the length",
        RtKind::IsolationCheck if is_sync_move(operation) => {
            "that no link points into the value when it moves into `sync` storage"
        }
        RtKind::IsolationCheck => "that nothing outside the task links into the value the task uses",
        RtKind::DeadlockCheck if is_order_check(reasons) => {
            "that the lock comes after every lock the thread holds in the lock order"
        }
        RtKind::DeadlockCheck => "that the thread holds no lock when it is about to wait (or, before a `lock`, only \
             locks that come earlier in the lock order)",
        RtKind::Assumption => "the condition of the `assume` statement",
        RtKind::Unreachable if is_guard_claim(operation) => "that the guard has not changed the matched value",
        RtKind::Unreachable => "that the `unreachable` is never reached",
        RtKind::MeasureCheck => "that the measure (`decreases`) decreased",
        RtKind::PreconditionCheck => "that the precondition of the called function holds",
        RtKind::FrozenCheck => "that the storage is not being destroyed by a destruction that has run its destructor",
        RtKind::LinkCount | RtKind::ViewRegistration | RtKind::ParentUpdate | RtKind::LockAcquire => return None,
    }
    .to_string())
}

const ALL_HOLDERS: [ViewHolder; 4] = [ViewHolder::Lock, ViewHolder::Arm, ViewHolder::Guard, ViewHolder::Context];

/// What may hold the views an access check with these reasons guards against: those its reasons name, else (full
/// instrumentation, which names none) every kind of view an access can conflict with.
fn view_holders(reasons: &[Reason]) -> BTreeSet<ViewHolder> {
    let named: BTreeSet<ViewHolder> = reasons.iter().flat_map(|r| r.views.iter().map(|(h, _)| *h)).collect();
    if named.is_empty() { ALL_HOLDERS.into() } else { named }
}

/// "a, b or c"
fn or_list(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [one] => one.to_string(),
        [init @ .., last] => format!("{} or {last}", init.join(", ")),
    }
}

/// What the access check of the targets of a `lock` block verifies.
const DISTINCT_GOAL: &str = "that the targets are different storage";

/// Whether a deadlock check with these reasons is the lock-order check of a `lock` block (D142).
fn is_order_check(reasons: &[Reason]) -> bool {
    reasons.iter().any(|r| matches!(r.kind, ReasonKind::LockOrder | ReasonKind::ElementOrder))
}

/// What an access check verifies, after the views it guards against: "that no match arm binding in place holds a
/// conflicting view of the value".
fn access_goal(reasons: &[Reason]) -> String {
    let holders = view_holders(reasons);
    let names: Vec<&str> = holders
        .iter()
        .map(|h| match h {
            ViewHolder::Lock => "`lock` block",
            ViewHolder::Arm => "match arm binding in place",
            ViewHolder::Guard => "guard linking to a matched value",
            ViewHolder::Context => "running task",
        })
        .collect();
    if names.is_empty() {
        return String::new();
    }
    format!("that no {} holds a conflicting view of the value", or_list(&names))
}

/// The sentence of "What is checked:" for an access check with these reasons.
fn access_checked(reasons: &[Reason]) -> String {
    let holders = view_holders(reasons);
    let instead = match holders.iter().collect::<Vec<_>>().as_slice() {
        [ViewHolder::Arm] => "letting a binding point into a payload that was overwritten or destroyed",
        [ViewHolder::Guard] => "letting the guard use a link into a payload that was overwritten or destroyed",
        _ => "letting the access conflict with the view",
    };
    format!(
        "before the access, the program checks at run time {}; if one does, it stops with a panic instead of {instead}.",
        access_goal(reasons)
    )
}

/// How to avoid the views of an access check with these reasons; `bindings`: the in-place bindings of the match
/// arms whose views it conflicts with.
fn access_hints(reasons: &[Reason], bindings: &[String]) -> Vec<String> {
    let names: Vec<String> = bindings.iter().map(|b| format!("`{b}`")).collect();
    view_holders(reasons)
        .into_iter()
        .map(|h| match h {
            ViewHolder::Arm if names.is_empty() => "copy what you need out of the in-place bindings of the arm before \
                                                    this access, or make the access after the arm ends: the arm keeps \
                                                    its view of the matched value while they point into it."
                .to_string(),
            ViewHolder::Arm => {
                let names = names.join(", ");
                format!(
                    "copy what you need out of {names} before this access, or make the access after the arm ends: the \
                     arm keeps its view of the matched value while {names} may point into it."
                )
            }
            ViewHolder::Guard => "write the value in the arm's body instead of the guard, or let the guard work on a copy \
                                  of the matched part: it keeps its view of the matched value while it links to a \
                                  part of it."
                .to_string(),
            ViewHolder::Lock => {
                "access the value through the binding of the `lock` block while the block runs, not through other \
                 paths."
                    .to_string()
            }
            ViewHolder::Context => "join the task's future before this access, or give the task a copy of the value \
                                    or move the value into it instead of a link."
                .to_string(),
        })
        .collect()
}

/// The reasons as sentence fragments, for the `reasons` of an entry (the missing facts are listed by [`unproven`]).
pub fn reasons(reasons: &[Reason]) -> Vec<String> {
    reasons.iter().filter(|r| r.kind != ReasonKind::MaybeSome).map(|r| r.detail.clone()).collect()
}

/// What the compiler does not know, so that it could not prove a check of kind `kind` with these reasons (one text
/// per kind of reason).
pub fn unproven(kind: RtKind, reasons: &[Reason]) -> Vec<String> {
    if checks(kind, "", reasons).is_none() {
        return Vec::new();
    }
    let facts = reasons.iter().filter(|r| r.kind == ReasonKind::MaybeSome).map(|r| r.detail.clone());
    let mut kinds: Vec<ReasonKind> = reasons.iter().map(|r| r.kind).collect();
    kinds.dedup();
    facts.chain(kinds.into_iter().filter_map(missing_fact).map(str::to_string)).collect()
}

/// What the analysis does not see when a reason of kind `kind` keeps a check: a clause that continues the reason
/// ("the field `Node.prev` can hold links into a `Node`, and ...").
fn missing_fact(kind: ReasonKind) -> Option<&'static str> {
    Some(match kind {
        ReasonKind::StoredLink => {
            "the compiler does not track which object a link points to once it is stored in another object or passed \
             on"
        }
        ReasonKind::HeapTarget => {
            "the compiler tracks links into a heap object only while it knows the variable that owns the object and \
             sees every link into it; here it does not, so the links into it are counted at run time"
        }
        ReasonKind::PathJoin => {
            "the compiler can rule this out on some of the paths to this point, but not on all of them"
        }
        ReasonKind::Loop => {
            "the compiler can rule this out in the first iteration of the loop, but not in the later ones"
        }
        ReasonKind::Parameter => "this depends on what the callers pass, which the compiler does not see here",
        ReasonKind::UnknownCallee => {
            "a function the compiler cannot see into (a function pointer or an extern function) may keep the link"
        }
        ReasonKind::Threads => "another thread may use the storage at the same time",
        ReasonKind::Assumed => "the program assumes the condition instead of establishing it",
        ReasonKind::MetadataUse => {
            "other runtime checks read what is recorded about this variable at run time, so links into it are counted"
        }
        ReasonKind::ElementOrder => "elements of one array are locked in the order of their indices",
        ReasonKind::LockOrder => {
            "the compiler orders only the locks of `sync` globals that `lock` blocks name and locks held on every path"
        }
        // the reason says it all
        ReasonKind::Destructor
        | ReasonKind::UnknownCaller
        | ReasonKind::DynamicIndex
        | ReasonKind::MaybeSome
        | ReasonKind::HeldView
        | ReasonKind::Removal
        | ReasonKind::MaybeReached
        | ReasonKind::GuardMayChange
        | ReasonKind::MaybeNotDecreasing
        | ReasonKind::UnprovenPrecondition
        | ReasonKind::HeldLink => return None,
        ReasonKind::RunByDestructor => {
            "the compiler does not track which storage a destruction has entered when its destructors run code that \
             changes ownership through a link or a global"
        }
    })
}

/// The property a check of kind `kind` with these reasons needs, as the end of the headline "..., and the compiler
/// cannot prove ...".
fn goal(kind: RtKind, operation: &str, reasons: &[Reason]) -> Option<String> {
    Some(match kind {
        RtKind::LifetimeCheck => "that no link still points into it",
        RtKind::RelocationCheck => "that no link or slice points into its elements",
        RtKind::AccessCheck if is_distinct_locks(operation) => DISTINCT_GOAL,
        RtKind::AccessCheck => return Some(access_goal(reasons)),
        RtKind::OwnershipCheck => "that the object does not end up owning itself",
        RtKind::BoundsCheck => "that the index is smaller than the length",
        RtKind::IsolationCheck if is_sync_move(operation) => "that no link points into it",
        RtKind::IsolationCheck => "that nothing outside the task links into it",
        RtKind::DeadlockCheck if is_order_check(reasons) => "that it comes after every lock the thread holds",
        RtKind::DeadlockCheck => "that the thread holds no lock there",
        RtKind::Unreachable if is_guard_claim(operation) => "that this holds",
        RtKind::Unreachable => "that this point is never reached",
        RtKind::MeasureCheck => "that the measure decreases",
        RtKind::PreconditionCheck => "that it holds here",
        RtKind::FrozenCheck => "that the storage is not being destroyed at that moment",
        RtKind::Assumption
        | RtKind::LinkCount
        | RtKind::ViewRegistration
        | RtKind::ParentUpdate
        | RtKind::LockAcquire => return None,
    }
    .to_string())
}

/// What a check of kind `kind` with these reasons does at run time and what happens if it fails, as the sentence of
/// "What is checked:".
fn checked(kind: RtKind, operation: &str, reasons: &[Reason]) -> Option<String> {
    Some(match kind {
        RtKind::LifetimeCheck => {
            "before the value is destroyed, the program checks at run time that no link still points into it; if one \
             does, it stops with a panic instead of leaving a dangling link."
        }
        RtKind::RelocationCheck => {
            "before the elements of the growable array may move, the program checks at run time that no link or \
             slice points into them; if one does, it stops with a panic instead of leaving a dangling link."
        }
        RtKind::AccessCheck if is_distinct_locks(operation) => {
            "before the locks are acquired, the program checks at run time that the targets are different storage; \
             if two are the same, it stops with a panic instead of giving the block two bindings to storage it may \
             write."
        }
        RtKind::AccessCheck => return Some(access_checked(reasons)),
        RtKind::OwnershipCheck => {
            "before the owner is moved in, the program checks at run time that the object would not end up owning \
             itself; if it would, it stops with a panic instead of creating an ownership cycle that is never freed."
        }
        RtKind::BoundsCheck => {
            "before the element is accessed, the program checks at run time that the index is smaller than the \
             length; if it is not, it stops with a panic instead of accessing memory outside the array."
        }
        RtKind::IsolationCheck if is_sync_move(operation) => {
            "before the value becomes part of the `sync` storage, the program checks at run time that no link points \
             into it; if one does, it stops with a panic instead of letting the link reach the storage without its \
             lock."
        }
        RtKind::IsolationCheck => {
            "before the task starts, the program checks at run time that nothing outside the task links into \
             the value it uses; if something does, it stops with a panic instead of letting two threads reach the \
             same storage."
        }
        RtKind::DeadlockCheck if is_order_check(reasons) => {
            "before the lock is acquired, the program checks at run time that it comes after every lock the thread \
             holds in the lock order; if it does not, it stops with a panic instead of risking a deadlock."
        }
        RtKind::DeadlockCheck => {
            "before the thread may wait, the program checks at run time that it holds no lock; if it does, it stops \
             with a panic instead of risking a deadlock."
        }
        RtKind::Assumption => {
            "the program checks the condition of the `assume` statement at run time; if it does not hold, the \
             program stops with a panic."
        }
        RtKind::Unreachable if is_guard_claim(operation) => {
            "after the guard, the program tests the matched value again; if the guard has changed it so that it does \
             not match any more, the program stops with a panic instead of reading a value that is not there."
        }
        RtKind::Unreachable => {
            "the `unreachable` stays in the program as a runtime check: if it is ever reached, the program stops \
             with a panic that names its reason and location."
        }
        RtKind::MeasureCheck if operation.ends_with(RECURSIVE_CALL) => {
            "before the recursive call, the program checks at run time that the measure of the arguments is smaller \
             than that of the parameters; if it is not, it stops with a panic instead of recursing forever. So the \
             recursion ends in either case."
        }
        RtKind::MeasureCheck => {
            "at the end of every iteration of the loop, the program checks at run time that the measure is smaller \
             than at the start of the iteration; if it is not, it stops with a panic instead of running forever. So \
             the loop ends in either case."
        }
        RtKind::PreconditionCheck => {
            "before the call, the program checks the precondition at run time; if it does not hold, the program \
             stops with a panic that names the condition and the call, instead of calling the function with \
             arguments it does not accept."
        }
        RtKind::FrozenCheck => {
            "before an owner or growable array is moved in or out of the storage (or a value in it is destroyed), \
             the program checks at run time that no destruction running at that moment has already run the \
             destructor of that storage or is walking its parts; if one has, it stops with a panic instead of \
             destroying a value twice, keeping a destroyed value alive, or leaving a value whose destructor never \
             runs."
        }
        RtKind::LinkCount | RtKind::ViewRegistration | RtKind::ParentUpdate | RtKind::LockAcquire => return None,
    }
    .to_string())
}

/// The headline of an entry of kind `entry` (a runtime operation of kind `kind`, `None` for an unsafe context) that
/// performs `operation`, with the `reasons` of the report entry: what happens and why it needs a runtime operation,
/// e.g. "overwriting `prev.next` destroys the `Node` it holds, and the compiler cannot prove that no link still
/// points into it".
pub fn message(entry: EntryKind, kind: Option<RtKind>, operation: &str, reasons: &[Reason]) -> String {
    let listed = self::reasons(reasons);
    let because = || match listed.first() {
        Some(r) => format!("{operation}, because {r}"),
        None => operation.to_string(),
    };
    match (entry, kind) {
        (EntryKind::Unsafe, _) => format!("memory safety is assumed for this {operation}, not checked"),
        (EntryKind::Test, _) => format!(
            "the test {operation} reads at run time what is recorded about links, because the compiler cannot decide it"
        ),
        (EntryKind::AssumedCheck, _) => format!("the program assumes {operation}, and checks it at run time"),
        (EntryKind::Bookkeeping, Some(RtKind::ParentUpdate)) => format!("records that {}", because()),
        (EntryKind::Bookkeeping, _) => because(),
        // the operation says that it may wait
        (EntryKind::Blocking, _) => operation.to_string(),
        // "destroying `x`, `y` at the end of the scope" destroys several values
        (EntryKind::Check | EntryKind::InvariantCheck, Some(RtKind::LifetimeCheck)) if operation.contains("`, `") => {
            format!("{operation}, and the compiler cannot prove that no link still points into them")
        }
        (EntryKind::Check | EntryKind::InvariantCheck, Some(k)) => match goal(k, operation, reasons) {
            Some(goal) => format!("{operation}, and the compiler cannot prove {goal}"),
            None => operation.to_string(),
        },
        (EntryKind::Check | EntryKind::InvariantCheck, None) => operation.to_string(),
    }
}

/// The explanation of an entry, as complete sentences in the order "What is checked", "Why it can't be proven" (one
/// sentence per reason, the reasons of one kind followed by what the compiler is missing for them), "Why the old
/// value may not be `none`" (D132); for bookkeeping and blocking operations "Why it is needed" / "Why it may wait".
pub fn explanation(entry: EntryKind, kind: RtKind, operation: &str, reasons: &[Reason]) -> Vec<String> {
    let mut out = Vec::new();
    match entry {
        EntryKind::Test => out.push(
            "What is tested: the program evaluates the predicate at run time from the link counts and other records \
             it keeps."
                .to_string(),
        ),
        _ => out.extend(checked(kind, operation, reasons).map(|c| format!("What is checked: {c}"))),
    }
    if entry == EntryKind::InvariantCheck {
        out.push(INVARIANT.to_string());
    }
    let why = match entry {
        EntryKind::Bookkeeping => "Why it is needed",
        EntryKind::Blocking => "Why it may wait",
        EntryKind::Test => "Why it can't be decided",
        _ => "Why it can't be proven",
    };
    let causes: Vec<&Reason> = reasons.iter().filter(|r| r.kind != ReasonKind::MaybeSome).collect();
    for (i, r) in causes.iter().enumerate() {
        let last_of_kind = causes.get(i + 1).is_none_or(|n| n.kind != r.kind);
        let explains = !matches!(entry, EntryKind::Bookkeeping | EntryKind::Blocking);
        let missing = if explains && last_of_kind { missing_fact(r.kind) } else { None };
        let sentence = match (r.kind, missing) {
            (ReasonKind::Assumed, _) => format!("{} instead of establishing it", r.detail),
            (_, Some(m)) => format!("{}, and {m}", r.detail),
            (_, None) => r.detail.clone(),
        };
        out.push(format!("{why}: {sentence}."));
    }
    if entry == EntryKind::Bookkeeping && causes.is_empty() {
        // full instrumentation keeps every operation without analysing which checks read it
        out.push("Why it is needed: runtime checks of the program read what it maintains.".to_string());
    }
    let maybe_some = reasons.iter().filter(|r| r.kind == ReasonKind::MaybeSome);
    out.extend(maybe_some.map(|r| format!("Why the old value may not be `none`: {}.", r.detail)));
    out
}

/// What the bookkeeping operation `b` does for the reported operation `reader` that reads it: "counts the link
/// stored in `curr` so that the check in line 23 can see it", "counts the link returned by `max` so that the
/// `assume` in line 15 can test `unlinked(a)`".
pub fn purpose(b: &ReportEntry, reader: &ReportEntry) -> String {
    let does = match b.rt {
        Some(RtKind::ParentUpdate) => format!("records that {}", b.operation),
        _ => b.operation.clone(),
    };
    let at = position(b, reader);
    match reader.kind {
        EntryKind::AssumedCheck => format!("{does} so that the `assume` {at} can test {}", reader.operation),
        EntryKind::Test => format!("{does} so that the test {at} can see it"),
        _ => format!("{does} so that the check {at} can see it"),
    }
}

/// "in line 23" or "at `b.oof:23`" (in another file) for the location of `reader` as seen from the bookkeeping
/// entry `b`.
fn position(b: &ReportEntry, reader: &ReportEntry) -> String {
    let (file, line) = file_line(&reader.location);
    if file != file_line(&b.location).0 {
        return format!("at `{file}:{line}`");
    }
    format!("in line {line}")
}

/// The file and line of a `file:line:col` location.
fn file_line(location: &str) -> (&str, &str) {
    let mut parts = location.rsplitn(3, ':');
    let _col = parts.next();
    let line = parts.next().unwrap_or("");
    (parts.next().unwrap_or(""), line)
}

/// Words the relocation check `e` after where the links that may point into its elements come from in the
/// program's own code (`e.links_from`, not empty): why it can't be proven, when it fails, and how to remove it. The
/// check is the run-time test of the count of links into the elements; it fails only if such a link is still in use
/// when the elements move, so code that does not keep one is fine as written. `copy`: a link source that calls a
/// library function for which one returning a copy exists, with the names of both functions.
pub fn relocation_links(e: &mut ReportEntry, copy: Option<(SourceSite, (String, String))>) {
    let sources: Vec<String> = e.links_from.iter().map(|s| format!("`{}` ({})", s.code, s.location)).collect();
    let links = match sources.as_slice() {
        [one] => format!("the link from {one}"),
        _ => format!("the links from {}", list(&sources)),
    };
    let codes: Vec<String> = e.links_from.iter().map(|s| format!("`{}`", s.code)).collect();
    let short = format!("a link from {}", or_list(&codes.iter().map(String::as_str).collect::<Vec<_>>()));
    let moves = match e.called_at.first() {
        Some(c) => format!("when `{}` makes the array grow", c.code),
        None => "when the array grows here".to_string(),
    };
    let checked = e.explanation.first().cloned();
    e.explanation = checked.into_iter().collect();
    e.explanation.push(format!(
        "Why it can't be proven: {links} may point into these elements. Links into the elements of a growable array are \
         counted at run time, and this check tests that count: the compiler does not follow a link after the call \
         that returns it, so it cannot see whether the link is still in use here."
    ));
    e.explanation.push(format!(
        "When it fails: only if {short} is still in use {moves}. Otherwise it passes, at the cost of testing a \
         counter: code that does not keep such a link across the call is fine as written."
    ));
    let hint = match copy {
        Some((site, (copy, name))) => {
            let call = match site.code.matches(&format!(".{name}(")).count() {
                1 => format!("`{}`", site.code.replacen(&format!(".{name}("), &format!(".{copy}("), 1)),
                _ => format!("`{copy}`"),
            };
            format!(
                "call {call} instead of `{}`: it returns a copy of the value instead of a link into the elements. \
                 The check disappears once your code takes no links into them.",
                site.code
            )
        }
        None => "the check disappears once your code takes no links into the elements: use a function that returns \
                 a copy of the value, or keep the key or an index instead of the link."
            .to_string(),
    };
    e.hints = vec![hint];
}

/// "a, b and c"
fn list(names: &[String]) -> String {
    match names.split_last() {
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
        None => String::new(),
    }
}

/// The hint `h` of an entry as the last note of its explanation.
pub fn how_to_remove(h: &str) -> String {
    format!("How to remove it: {h}")
}

/// Suggested changes after which an entry may disappear, as sentences that continue "How to remove it: ".
/// `bindings`: for an access check, the in-place bindings of the match arms whose views it conflicts with.
pub fn hints(kind: RtKind, operation: &str, reasons: &[Reason], bindings: &[String]) -> Vec<String> {
    let has = |k: ReasonKind| reasons.iter().any(|r| r.kind == k);
    let mut out: Vec<&str> = Vec::new();
    match kind {
        RtKind::LifetimeCheck => out.extend(lifetime_hints(reasons)),
        RtKind::RelocationCheck => {
            if has(ReasonKind::Loop) || has(ReasonKind::PathJoin) || has(ReasonKind::HeldLink) {
                out.push(
                    "a link ends at its last use: use links into the elements only before the operation that may \
                     move them, on every path to it.",
                );
            }
            out.push(
                "the check disappears once no link into the elements of such an array is returned or stored: keep an \
                 index or a copy of the value instead of such a link.",
            )
        }
        RtKind::AccessCheck if is_distinct_locks(operation) => out.push(
            "lock storage that the block names directly (`sync` variables), or lock the targets for reading only: \
             read-only bindings may share their storage.",
        ),
        RtKind::AccessCheck => return access_hints(reasons, bindings),
        RtKind::OwnershipCheck => {
            if has(ReasonKind::StoredLink) || has(ReasonKind::Parameter) {
                out.push(
                    "install owners through local owner variables instead of links, install \
                     freshly allocated objects (`new`), or take the owner from below the destination in the same \
                     function (through the same link, without a call in between).",
                );
            } else {
                out.push("install a freshly allocated object (`new`) or an owner held in a local variable.");
            }
        }
        RtKind::BoundsCheck => {
            let remedies: Vec<&str> = reasons.iter().filter_map(|r| Some(r.remedy.as_ref()?.hint.as_str())).collect();
            if remedies.is_empty() {
                out.push("iterate with `for x in a` or `for i in 0..a.len`, or index with constants.")
            }
            out.extend(remedies);
        }
        RtKind::ViewRegistration if has(ReasonKind::Threads) => out.push(
            "pass a copy or move the value into the task instead: a task holds this view while it runs.",
        ),
        RtKind::LinkCount | RtKind::ParentUpdate | RtKind::ViewRegistration => {
            out.push("make the checks that need it static: it disappears together with them.")
        }
        RtKind::IsolationCheck if is_sync_move(operation) => out.push(
            "use the links into the value only before it moves into the `sync` storage, or move in a value that is \
             built in this function and never linked.",
        ),
        RtKind::IsolationCheck => out.push(
            "move values whose types contain no links, or that are built in this function and never linked.",
        ),
        RtKind::LockAcquire => out.push(
            "use the storage only while no other task that locks it runs (before the tasks start, after their \
             futures are joined): such a block acquires nothing. Otherwise keep the block short: the operation \
             waits while another thread holds the lock.",
        ),
        RtKind::Assumption => out.push(
            "establish the condition by a test that the compiler sees (`if`, `while`), and \
             remove the `assume` once the compiler proves it.",
        ),
        RtKind::PreconditionCheck => {
            let remedies: Vec<&str> = reasons.iter().filter_map(|r| Some(r.remedy.as_ref()?.hint.as_str())).collect();
            if remedies.is_empty() {
                out.push(PRECONDITION_HINT);
            }
            out.extend(remedies);
        }
        RtKind::FrozenCheck => out.push(
            "the check is only needed in code that a destructor may run, where the storage is reached through a \
             link or a global: change ownership through owned paths of the destructor's receiver (`self.items.pop()`), \
             let the destructor only record what to do and do it after the destruction (in the code that drops the \
             value), or, if the storage is destroyed beside the value whose destructor changes it, let it be \
             destroyed after that value (fields: declare it later; variables: earlier).",
        ),
        RtKind::MeasureCheck => out.push(
            "let the compiler see why the measure decreases: change its variables by plain arithmetic in the loop (or \
             pass the arguments computed from the parameters), and keep the measure defined at the end of every \
             iteration (`hi - lo` with `lo <= hi`); a test before the change (`if lo < mid`) tells the compiler \
             the order of the values.",
        ),
        RtKind::Unreachable if is_guard_claim(operation) => out.push(
            "take the value out first (`x := place`, or `replace(&mut place, none)` for a value that is moved) and \
             match on the variable, or change the value in the arm's body instead of the guard.",
        ),
        RtKind::Unreachable => out.push(
            "let the compiler see why the point cannot be reached: test the variable earlier with an `if` or a \
             `match` on constants in the same function (`if c == '+' || c == '-'` before `match c`), narrow its type \
             (an enum with only the possible cases, an optional instead of a sentinel value), or restructure the \
             code so that the impossible case has no branch.",
        ),
        RtKind::DeadlockCheck if reasons.iter().any(|r| r.kind == ReasonKind::ElementOrder) => out.push(
            "test the order of the indices before the block (`if i < j`), so that the element that is locked further has the \
             greater one, or lock that element for writing (`as mut`): then its parts need no locks of their own.",
        ),
        RtKind::DeadlockCheck if is_order_check(reasons) => out.push(
            "lock `sync` globals by name (not through links) and nest them in the same order everywhere, or take the \
             locks together in one `lock` block (`lock a as x, b as y { .. }`), which acquires them in the lock order.",
        ),
        RtKind::DeadlockCheck => out.push(
            "do not call functions that may lock or join (or functions through pointers) inside \
             `lock` blocks on `sync` storage.",
        ),
    }
    out.into_iter().map(str::to_string).collect()
}

/// The hints for a lifetime check: the remedies its reasons carry, then one hint per kind of reason.
fn lifetime_hints(reasons: &[Reason]) -> Vec<&str> {
    let has = |k: ReasonKind| reasons.iter().any(|r| r.kind == k);
    let mut out: Vec<&str> = Vec::new();
    // what an invariant that does not hold everywhere would have shown can be stated at the check
    out.extend(reasons.iter().filter_map(|r| Some(r.remedy.as_ref()?.hint.as_str())));
    if has(ReasonKind::StoredLink) {
        out.push(
            "clear the links into the object before it is destroyed (for example, set \
             the `prev` fields that point to it to `none`), test that an optional is `none` before \
             overwriting it, or keep the linked objects in one destruction group.",
        );
    }
    if has(ReasonKind::Removal) {
        out.push(
            "to refuse the removal of a linked object instead of stopping, test it first \
             (`if !unlinked(*a[i]) { return false }`): the check stays, but it no longer fails.",
        );
    }
    if has(ReasonKind::HeapTarget) {
        out.push(
            "use the link before anything can destroy the object it points into, or let a local variable \
             of this function own the object: the compiler follows links into storage that its local \
             variables own.",
        );
    }
    if has(ReasonKind::Loop) || has(ReasonKind::PathJoin) {
        out.push(
            "a link ends at its last use: use the link only before the destruction, on every path to it.",
        );
    }
    if has(ReasonKind::UnknownCallee) {
        out.push("do not pass the link to function pointers or extern functions.");
    }
    if has(ReasonKind::MetadataUse) {
        out.push("make the access or ownership checks on the variable static first.");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::file_line;

    #[test]
    fn locations_split_into_file_and_line() {
        assert_eq!(file_line("dlist.oof:24:13"), ("dlist.oof", "24"));
        assert_eq!(file_line("dir/a.oof:3:1"), ("dir/a.oof", "3"));
    }
}
