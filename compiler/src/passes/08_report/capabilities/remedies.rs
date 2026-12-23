//! How to remove what breaks a capability (D87): one remedy per kind of site ([`of_site`]) and per call of a function
//! that breaks it ([`of_call`]), each a clause that the help of the error lists after "hint: ". The remedies of
//! runtime checks are the first "how to remove it" hint of their report entry (`wording::hints`), so the error and
//! the report give the same advice.

use super::sites::{OperationCheck, SiteKind};
use crate::datastructures::capabilities::Capability::{self, NoPanic, NoWait};
use crate::datastructures::ir::ast::BinOp;

/// The longest source text of a `push` that a remedy rewrites into its `try_push`.
const MAX_REWRITTEN: usize = 60;

/// How to remove a site of kind `kind` that breaks `cap`; `code` is the source text of the site (`log.push(x)`).
pub(crate) fn of_site(cap: Capability, kind: &SiteKind, code: &str) -> String {
    match kind {
        SiteKind::Push if cap == NoPanic => try_push(code),
        SiteKind::Push | SiteKind::FallibleGrowth => {
            "grow the array before the call (in the caller), or let the function write into a slice (`[]mut T`) that \
             the caller allocated"
                .into()
        }
        SiteKind::Operation(check) => operation(*check),
        SiteKind::RuntimeCheck { hint: Some(hint), .. } => hint.trim_end_matches('.').into(),
        SiteKind::Foreign(name) => {
            format!("declare `{name}` `{cap}` in its `extern` block if the foreign code keeps that promise")
        }
        SiteKind::Indirect => format!(
            "give the function pointer type the capability (`{cap} fn ..`): only functions that keep it convert to it"
        ),
        SiteKind::Print if cap == NoWait => "move the output out of the function".into(),
        SiteKind::StackCheck => {
            "bound the depth of the recursion by a parameter that decreases at every call and has a precondition \
             (`u32 fuel: fuel < 64`), or replace the recursion by a loop"
                .into()
        }
        SiteKind::New => "allocate the object before the call and pass it in (as an owner or a link)".into(),
        SiteKind::ToGrowable => "take a slice (`[]T`) instead of a growable array: it needs no copy".into(),
        SiteKind::ListLiteral => "build the value before the call and pass it in".into(),
        SiteKind::RecursiveDestruction => {
            "destroy the structure outside the function: return its owner to the caller".into()
        }
        SiteKind::Expose => "expose the address before the call".into(),
        SiteKind::Lock => {
            "move the `lock` block out of the function, or use the storage only while no other task that locks it \
             runs (before the tasks start, after their futures are joined): such a block acquires nothing"
                .into()
        }
        SiteKind::RuntimeCheck { hint: None, .. } => {
            "the report (`--report`) says why the check remains and how to remove it".into()
        }
        SiteKind::Join => "join the task outside the function, in the code that started it".into(),
        SiteKind::Print => "move the output out of the function (formatting builds its text in a buffer)".into(),
        SiteKind::Spawn => "start the task outside the function".into(),
        SiteKind::Unwrap => {
            "test the optional (`if some(v) = x`) or give a fallback (`x else 0`) instead of `x?!`".into()
        }
        SiteKind::Panic => {
            "establish the condition by a test that the compiler sees (`if`, `while`) instead of `assume`".into()
        }
        SiteKind::UnhandledError => "handle the error with `catch` or forward it with `!` instead of `!!`".into(),
        SiteKind::PanicWithError => {
            "raise the error with `oof e` (the function declares it in its result, `!E`) instead of `oof e!!`".into()
        }
    }
}

/// How to remove a call of `callee`, which breaks `cap`; `fallible` names the `try_` form of the callee, if it has one
/// (`io::try_readln` for `io::readln`).
pub(super) fn of_call(cap: Capability, callee: &str, fallible: Option<&str>) -> String {
    match fallible {
        Some(f) if cap == NoPanic => format!(
            "call `{f}` instead of `{callee}`: it reports a failure (no memory left included) as an error instead of \
             panicking; handle it with `catch` or forward it with `!`"
        ),
        _ if cap == NoPanic && callee.ends_with("to_str") => {
            "print the value directly (`io::try_print(f\"{x}\")`) instead of building a new string with `.to_str()`"
                .into()
        }
        _ => format!("declare the called functions `{cap}` too: their own sites are then reported where they are"),
    }
}

/// `write `log.try_push(x)` instead`: the remedy of a `push` in a `@nopanic` function.
fn try_push(code: &str) -> String {
    let rewritable = code.matches(".push(").count() == 1 && code.len() <= MAX_REWRITTEN && !code.contains('\n');
    let fallible = match rewritable {
        true => format!("write `{}`", code.replacen(".push(", ".try_push(", 1)),
        false => "use `try_push`".into(),
    };
    format!(
        "{fallible} instead: it fails with `HeapErr::OutOfMemory` (`std.mem`) instead of panicking when no memory is \
         left; handle the error with `catch` or forward it with `!`"
    )
}

/// How to exclude the failure of the checked operation `check`.
fn operation(check: OperationCheck) -> String {
    match check {
        OperationCheck::Overflow(op) => {
            let (name, wrapping, saturating) = match op {
                BinOp::Add => ("add", "`+%`", "`+|`"),
                BinOp::Sub => ("sub", "`-%`", "`-|`"),
                _ => ("mul", "`*%`", "`x.saturating_mul(y)`"),
            };
            format!(
                "bound the operands of `{}` by a precondition or a test, write {wrapping} (wrapping) or {saturating} \
                 (saturating) where that is intended, or use `x.try_{name}(y)` (`std.num`), which is `none` on \
                 overflow",
                op.symbol()
            )
        }
        OperationCheck::Division(op) => format!(
            "test that the divisor is not 0, or add the precondition `!= 0` to it (a signed `{0}` also overflows for \
             `MIN {0} -1`), or use `x.try_{1}(y)` (`std.num`), which is `none` instead",
            op.symbol(),
            if op == BinOp::Rem { "rem" } else { "div" }
        ),
        OperationCheck::ShiftAmount(op) => format!(
            "mask the shift amount to the width of the type (`n & 63` for 64 bits) or test it, or use \
             `x.wrapping_{0}(n)` or `x.try_{0}(n)` (`std.num`)",
            if op == BinOp::Shl { "shl" } else { "shr" }
        ),
        OperationCheck::Negation => {
            "test that the value is not `MIN`, or use `x.wrapping_neg()` or `x.checked_neg()` (`std.num`)".into()
        }
        OperationCheck::SliceBounds => {
            "test the bounds (`lo <= hi && hi <= a.len`) or state them as preconditions of the parameters".into()
        }
    }
}

/// The help of a capability error: the remedies of the reported sites and calls, each once and in order, a pointer
/// to the report if some sites are not shown (`report`: `--report=panics`), and removing the attribute last.
pub(super) fn help(cap: Capability, remedies: impl IntoIterator<Item = String>, hidden: Option<&str>) -> String {
    let mut out: Vec<String> = Vec::new();
    for r in remedies {
        if !out.contains(&r) {
            out.push(r);
        }
    }
    if let Some(report) = hidden {
        out.push(format!("the sites not shown need their own remedies (`{report}` lists them with their reasons)"));
    }
    out.push(format!("or remove `{cap}`"));
    out.join("; ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::capabilities::Capability::NoAlloc;

    #[test]
    fn a_push_becomes_its_try_push() {
        let r = of_site(NoPanic, &SiteKind::Push, "log.push(x)");
        assert!(r.starts_with("write `log.try_push(x)` instead"), "{r}");
        assert!(r.contains("`HeapErr::OutOfMemory`") && r.contains("`catch`"), "{r}");
        let long = "log.push(a)\n";
        assert!(of_site(NoPanic, &SiteKind::Push, long).starts_with("use `try_push`"));
        assert!(of_site(NoAlloc, &SiteKind::Push, "log.push(x)").starts_with("grow the array before the call"));
    }

    #[test]
    fn the_overflow_remedy_names_the_operation() {
        let r = of_site(NoPanic, &SiteKind::Operation(OperationCheck::Overflow(BinOp::Mul)), "a * b");
        assert!(r.contains("operands of `*`") && r.contains("`*%`") && r.contains("try_mul"), "{r}");
    }

    #[test]
    fn the_help_lists_each_remedy_once_and_the_attribute_last() {
        let push = of_site(NoPanic, &SiteKind::Push, "v.push(1)");
        let unwrap = of_site(NoPanic, &SiteKind::UnhandledError, "f()!!");
        let h = help(NoPanic, [push.clone(), unwrap.clone(), push.clone()], None);
        assert_eq!(h, format!("{push}; {unwrap}; or remove `@nopanic`"));
        let h = help(NoWait, [], Some("--report=waits"));
        assert!(h.contains("`--report=waits`") && h.ends_with("; or remove `@nowait`"), "{h}");
    }

    #[test]
    fn a_callee_with_a_try_form_is_replaced_by_it() {
        let r = of_call(NoPanic, "io::readln", Some("io::try_readln"));
        assert!(r.starts_with("call `io::try_readln` instead of `io::readln`"), "{r}");
        assert!(of_call(NoAlloc, "io::readln", Some("io::try_readln")).starts_with("declare the called functions"));
    }
}
