//! The plain-language texts of the report (D133): what a check verifies, why the compiler could not prove it, how
//! to remove it, and what a bookkeeping operation does for the checks that need it. The texts avoid the internal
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

/// The reasons as sentence fragments for "needed because ..." (the missing facts are listed by [`unproven`]).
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

/// What the analysis does not see when a reason of kind `kind` keeps a check.
fn missing_fact(kind: ReasonKind) -> Option<&'static str> {
    Some(match kind {
        ReasonKind::StoredLink => {
            "the compiler does not follow links once they are stored in other objects or passed on, so it cannot show \
             that none of them points here"
        }
        ReasonKind::HeapTarget => "links into heap objects are counted at run time; the compiler does not track them",
        ReasonKind::PathJoin => "the fact holds on some paths to this point, but not on all of them",
        ReasonKind::Loop => "the fact holds in the first iteration of the loop, but the compiler cannot show it for the next ones",
        ReasonKind::DynamicIndex => "the index is computed at run time and not known to be smaller than the length",
        ReasonKind::Parameter => "it depends on what the callers pass, which the compiler does not see here",
        ReasonKind::UnknownCallee => {
            "a function the compiler cannot see into (a function pointer or an extern function) may keep the link"
        }
        ReasonKind::Threads => "another thread may use the storage at the same time",
        ReasonKind::Assumed => "the program assumes the condition instead of establishing it",
        ReasonKind::MetadataUse => {
            "other runtime checks read what is recorded about this variable at run time, so links into it are counted"
        }
        ReasonKind::MaybeSome => return None,
    })
}

/// What the bookkeeping operation `b` does for the reported operation `reader` that reads it: "counts the link
/// stored in `curr` so that the check in line 23 can see it", "... so that the `assume` in line 15 can test
/// `unlinked(a)`".
pub fn purpose(b: &ReportEntry, reader: &ReportEntry) -> String {
    let does = match b.rt {
        Some(RtKind::LinkCount) => match b.operation.strip_suffix(" stores a new link") {
            Some(holder) => format!("counts the link stored in {holder}"),
            None => format!("counts a link ({})", b.operation),
        },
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

/// Suggested changes after which an entry may disappear.
pub fn hints(kind: RtKind, reasons: &[Reason]) -> Vec<String> {
    let has = |k: ReasonKind| reasons.iter().any(|r| r.kind == k);
    let mut out = Vec::new();
    match kind {
        RtKind::LifetimeCheck => {
            if has(ReasonKind::StoredLink) {
                out.push(
                    "clear the links into the object before destroying it (e.g. set `prev` fields to `none`), test \
                     that an optional is `none` before overwriting it, or keep the linked objects in one destruction \
                     group"
                        .to_string(),
                );
            }
            if has(ReasonKind::HeapTarget) {
                out.push("prefer links into local variables: links into heap objects are counted at run time".into());
            }
            if has(ReasonKind::Loop) || has(ReasonKind::PathJoin) {
                out.push("a link ends at its last use: use the link only before the destruction on every path".into());
            }
            if has(ReasonKind::UnknownCallee) {
                out.push("do not pass the link to function pointers or extern functions".into());
            }
            if has(ReasonKind::MetadataUse) {
                out.push("make the access or ownership checks on the variable static first".into());
            }
        }
        RtKind::RelocationCheck => {
            out.push("do not keep links into a growable array while it may grow; use indices instead".into())
        }
        RtKind::AccessCheck => {
            out.push("do not access the locked object through other paths while the lock is held".into())
        }
        RtKind::OwnershipCheck => {
            if has(ReasonKind::StoredLink) || has(ReasonKind::Parameter) {
                out.push(
                    "install owners through local owner variables instead of links, install freshly allocated \
                     objects (`new`), or take the owner from below the destination in the same function (through \
                     the same link, without a call in between)"
                        .to_string(),
                );
            } else {
                out.push("install a freshly allocated object (`new`) or an owner held in a local variable".into());
            }
        }
        RtKind::BoundsCheck => {
            out.push("iterate with `for x in a` or `for i in 0..a.len`, or index with constants".into())
        }
        RtKind::LinkCount | RtKind::ParentUpdate => out.push("disappears together with the checks that need it".into()),
        RtKind::ViewRegistration if has(ReasonKind::Threads) => out.push(
            "a context holds this view while it runs; pass a copy or move the value into the context instead".into(),
        ),
        RtKind::ViewRegistration => out.push("disappears together with the checks that need it".into()),
        RtKind::IsolationCheck => out.push(
            "move values whose types contain no links, or that are built in this function and never linked".into(),
        ),
        RtKind::LockAcquire => out.push(
            "waits while another thread holds the lock; keep `lock` blocks on shared-mutable storage short".into(),
        ),
        RtKind::Assumption => out.push(
            "the program assumes the condition and checks it at run time; establish it by a test that the compiler \
             sees (`if`, `while`) to make the check static, and remove the `assume` once the compiler proves it"
                .into(),
        ),
        RtKind::DeadlockCheck => out.push(
            "do not call functions that may lock or join (or functions through pointers) inside `lock` blocks on \
             shared-mutable storage"
                .into(),
        ),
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
