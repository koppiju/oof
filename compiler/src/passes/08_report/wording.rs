//! The plain-language texts of the report (D133): the headline of an entry, which says what happens and why it needs
//! a runtime operation ([`message`]), its explanation in complete sentences ([`explanation`]: what is checked, why it
//! can't be proven, why an old value may not be `none`), how to remove it ([`hints`]), and what a bookkeeping
//! operation does for the checks that need it ([`purpose`]). The texts avoid the internal
//! terms of the analysis (no "stored link", no "observed by"): they are read by programmers who want to drive their
//! program to zero runtime checks.

use crate::datastructures::instrumentation::{EntryKind, Reason, ReasonKind, ReportEntry};
use crate::datastructures::ir::mir::RtKind;

/// What a check (or the test of a memory predicate) of kind `kind` verifies at run time; `None` for bookkeeping and
/// blocking operations.
pub fn checks(kind: RtKind) -> Option<&'static str> {
    Some(match kind {
        RtKind::LifetimeCheck => "that no link still points into the value when it is destroyed",
        RtKind::RelocationCheck => {
            "that no link or slice points into the elements of the growable array when they may move"
        }
        RtKind::AccessCheck => "that no `lock` block or running context holds a conflicting view of the value",
        RtKind::OwnershipCheck => "that the object does not end up owning itself (an ownership cycle)",
        RtKind::BoundsCheck => "that the index is smaller than the length",
        RtKind::IsolationCheck => "that nothing outside the context links into the value the context uses",
        RtKind::DeadlockCheck => "that the thread holds no lock when it is about to wait",
        RtKind::Assumption => "the condition of the `assume` statement",
        RtKind::LinkCount | RtKind::ViewRegistration | RtKind::ParentUpdate | RtKind::LockAcquire => return None,
    })
}

/// The reasons as sentence fragments, for the `reasons` of an entry (the missing facts are listed by [`unproven`]).
pub fn reasons(reasons: &[Reason]) -> Vec<String> {
    reasons.iter().filter(|r| r.kind != ReasonKind::MaybeSome).map(|r| r.detail.clone()).collect()
}

/// What the compiler does not know, so that it could not prove a check of kind `kind` with these reasons (one text
/// per kind of reason).
pub fn unproven(kind: RtKind, reasons: &[Reason]) -> Vec<String> {
    if checks(kind).is_none() {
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
            "links into heap objects are counted at run time instead of being tracked by the compiler"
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
        // the reason says it all
        ReasonKind::DynamicIndex | ReasonKind::MaybeSome => return None,
    })
}

/// The property a check of kind `kind` needs, as the end of the headline "..., and the compiler cannot prove ...".
fn goal(kind: RtKind) -> Option<&'static str> {
    Some(match kind {
        RtKind::LifetimeCheck => "that no link still points into it",
        RtKind::RelocationCheck => "that no link or slice points into its elements",
        RtKind::AccessCheck => "that no `lock` block or running context holds a conflicting view of the value",
        RtKind::OwnershipCheck => "that the object does not end up owning itself",
        RtKind::BoundsCheck => "that the index is smaller than the length",
        RtKind::IsolationCheck => "that nothing outside the context links into it",
        RtKind::DeadlockCheck => "that the thread holds no lock there",
        RtKind::Assumption
        | RtKind::LinkCount
        | RtKind::ViewRegistration
        | RtKind::ParentUpdate
        | RtKind::LockAcquire => return None,
    })
}

/// What a check of kind `kind` does at run time and what happens if it fails, as the sentence of "What is checked:".
fn checked(kind: RtKind) -> Option<&'static str> {
    Some(match kind {
        RtKind::LifetimeCheck => {
            "before the value is destroyed, the program checks at run time that no link still points into it; if one \
             does, it stops with a panic instead of leaving a dangling link."
        }
        RtKind::RelocationCheck => {
            "before the elements of the growable array may move, the program checks at run time that no link or \
             slice points into them; if one does, it stops with a panic instead of leaving a dangling link."
        }
        RtKind::AccessCheck => {
            "before the access, the program checks at run time that no `lock` block or running context holds a \
             conflicting view of the value; if one does, it stops with a panic instead of letting the access \
             conflict with the view."
        }
        RtKind::OwnershipCheck => {
            "before the owner is moved in, the program checks at run time that the object would not end up owning \
             itself; if it would, it stops with a panic instead of creating an ownership cycle that is never freed."
        }
        RtKind::BoundsCheck => {
            "before the element is accessed, the program checks at run time that the index is smaller than the \
             length; if it is not, it stops with a panic instead of accessing memory outside the array."
        }
        RtKind::IsolationCheck => {
            "before the context starts, the program checks at run time that nothing outside the context links into \
             the value it uses; if something does, it stops with a panic instead of letting two threads reach the \
             same storage."
        }
        RtKind::DeadlockCheck => {
            "before the thread may wait, the program checks at run time that it holds no lock; if it does, it stops \
             with a panic instead of risking a deadlock."
        }
        RtKind::Assumption => {
            "the program checks the condition of the `assume` statement at run time; if it does not hold, the \
             program stops with a panic."
        }
        RtKind::LinkCount | RtKind::ViewRegistration | RtKind::ParentUpdate | RtKind::LockAcquire => return None,
    })
}

/// The headline of an entry of kind `entry` (a runtime operation of kind `kind`, `None` for an unsafe context) that
/// performs `operation`, with the `reasons` of the report entry: what happens and why it needs a runtime operation,
/// e.g. "overwriting `prev.next` destroys the `Node` it holds, and the compiler cannot prove that no link still
/// points into it".
pub fn message(entry: EntryKind, kind: Option<RtKind>, operation: &str, reasons: &[String]) -> String {
    let because = || match reasons.first() {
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
        (EntryKind::Check, Some(RtKind::LifetimeCheck)) if operation.contains("`, `") => {
            format!("{operation}, and the compiler cannot prove that no link still points into them")
        }
        (EntryKind::Check, Some(k)) => match goal(k) {
            Some(goal) => format!("{operation}, and the compiler cannot prove {goal}"),
            None => operation.to_string(),
        },
        (EntryKind::Check, None) => operation.to_string(),
    }
}

/// The explanation of an entry, as complete sentences in the order "What is checked", "Why it can't be proven" (one
/// sentence per reason, the reasons of one kind followed by what the compiler is missing for them), "Why the old
/// value may not be `none`" (D132); for bookkeeping and blocking operations "Why it is needed" / "Why it may wait".
pub fn explanation(entry: EntryKind, kind: RtKind, reasons: &[Reason]) -> Vec<String> {
    let mut out = Vec::new();
    match entry {
        EntryKind::Test => out.push(
            "What is tested: the program evaluates the predicate at run time from the link counts and other records \
             it keeps."
                .to_string(),
        ),
        _ => out.extend(checked(kind).map(|c| format!("What is checked: {c}"))),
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

/// The hint `h` of an entry as the last note of its explanation.
pub fn how_to_remove(h: &str) -> String {
    format!("How to remove it: {h}")
}

/// Suggested changes after which an entry may disappear, as sentences that continue "How to remove it: ".
pub fn hints(kind: RtKind, reasons: &[Reason]) -> Vec<String> {
    let has = |k: ReasonKind| reasons.iter().any(|r| r.kind == k);
    let mut out: Vec<&str> = Vec::new();
    match kind {
        RtKind::LifetimeCheck => {
            if has(ReasonKind::StoredLink) {
                out.push(
                    "clear the links into the object before it is destroyed (for example, set \
                     the `prev` fields that point to it to `none`), test that an optional is `none` before \
                     overwriting it, or keep the linked objects in one destruction group.",
                );
            }
            if has(ReasonKind::HeapTarget) {
                out.push("prefer links into local variables: links into heap objects are counted at run time.");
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
        }
        RtKind::RelocationCheck => {
            out.push("do not keep links into a growable array while it may grow; use indices instead.")
        }
        RtKind::AccessCheck => {
            out.push("do not access the locked object through other paths while the lock is held.")
        }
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
            out.push("iterate with `for x in a` or `for i in 0..a.len`, or index with constants.")
        }
        RtKind::ViewRegistration if has(ReasonKind::Threads) => out.push(
            "pass a copy or move the value into the context instead: a context holds this view while it runs.",
        ),
        RtKind::LinkCount | RtKind::ParentUpdate | RtKind::ViewRegistration => {
            out.push("make the checks that need it static: it disappears together with them.")
        }
        RtKind::IsolationCheck => out.push(
            "move values whose types contain no links, or that are built in this function and never linked.",
        ),
        RtKind::LockAcquire => out.push(
            "keep `lock` blocks on shared-mutable storage short: the operation waits while another thread holds the \
             lock.",
        ),
        RtKind::Assumption => out.push(
            "establish the condition by a test that the compiler sees (`if`, `while`), and \
             remove the `assume` once the compiler proves it.",
        ),
        RtKind::DeadlockCheck => out.push(
            "do not call functions that may lock or join (or functions through pointers) inside \
             `lock` blocks on shared-mutable storage.",
        ),
    }
    out.into_iter().map(str::to_string).collect()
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
