//! How to remove what breaks a capability (D87): one remedy per kind of site ([`of_site`]) and per call of a function
//! that breaks it ([`of_call`]), each a clause that the help of the error lists after "hint: ". The remedies of
//! runtime checks are the first "how to remove it" hint of their report entry (`wording::hints`), so the error and
//! the report give the same advice.

use super::super::statement::operands;
use super::sites::{OperationCheck, Site, SiteKind};
use crate::datastructures::capabilities::Capability::{self, NoPanic, NoWait};
use crate::datastructures::ir::ast::BinOp;
use crate::passes::resolver::ModuleData;

/// The longest source text of a `push` that a remedy rewrites into its `try_push`.
const MAX_REWRITTEN: usize = 60;

/// How to remove the site `site` of a function of `module`, which breaks `cap`; `advised`: the error already names a
/// test or a precondition that removes it.
pub(crate) fn of_site(cap: Capability, site: &Site, module: &ModuleData, advised: bool) -> String {
    match &site.kind {
        SiteKind::Operation(check) => operation(*check, operands(module, site.span), advised),
        kind => of_kind(cap, kind, module.source.get(site.span.lo..site.span.hi).unwrap_or_default()),
    }
}

/// How to remove a site of kind `kind` that breaks `cap`; `code` is the source text of the site (`log.push(x)`).
fn of_kind(cap: Capability, kind: &SiteKind, code: &str) -> String {
    match kind {
        SiteKind::Push if cap == NoPanic => try_push(code),
        SiteKind::Push | SiteKind::FallibleGrowth => {
            "grow the array before the call (in the caller), or let the function write into a slice (`[]mut T`) that \
             the caller allocated"
                .into()
        }
        SiteKind::Operation(check) => operation(*check, None, false),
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

/// How an operation that cannot panic is written.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Form {
    /// `x +% y`
    Operator(&'static str),
    /// `x.try_add(y)`, `x.try_neg()`
    Method(&'static str),
}

impl Form {
    pub(crate) fn write(self, x: &str, y: Option<&str>) -> String {
        match (self, y) {
            (Form::Operator(op), Some(y)) => format!("`{x} {op} {y}`"),
            (Form::Operator(op), None) => format!("`{op}{x}`"),
            (Form::Method(name), y) => format!("`{x}.{name}({})`", y.unwrap_or_default()),
        }
    }

    /// The operator (`` `+%` ``), or a call of the method on some value.
    pub(crate) fn name(self) -> String {
        match self {
            Form::Operator(op) => format!("`{op}`"),
            Form::Method(name) => format!("`x.{name}(y)`"),
        }
    }
}

/// The forms of an operation that cannot panic, the only place that names them.
pub(crate) struct Forms {
    /// an optional, `none` where the operation would panic
    pub optional: Form,
    /// the result modulo 2^width (for a shift: by the amount modulo the width)
    pub wrapping: Option<Form>,
    /// the result clamped to the range of the type
    pub saturating: Option<Form>,
}

/// The forms of the operation that `check` checks (`None`: a slice has none).
pub(crate) fn forms(check: OperationCheck) -> Option<Forms> {
    use Form::{Method, Operator};
    let (optional, wrapping, saturating) = match check {
        OperationCheck::Overflow(BinOp::Add) => ("try_add", Some(Operator("+%")), Some(Operator("+|"))),
        OperationCheck::Overflow(BinOp::Sub) => ("try_sub", Some(Operator("-%")), Some(Operator("-|"))),
        OperationCheck::Overflow(_) => ("try_mul", Some(Operator("*%")), Some(Method("saturating_mul"))),
        OperationCheck::Division(BinOp::Rem) => ("try_rem", None, None),
        OperationCheck::Division(_) => ("try_div", None, None),
        OperationCheck::ShiftAmount(BinOp::Shl) => ("try_shl", Some(Method("wrapping_shl")), None),
        OperationCheck::ShiftAmount(_) => ("try_shr", Some(Method("wrapping_shr")), None),
        OperationCheck::Negation => ("try_neg", Some(Method("wrapping_neg")), None),
        OperationCheck::SliceBounds => return None,
    };
    Some(Forms { optional: Method(optional), wrapping, saturating })
}

/// How to exclude the failure of the checked operation `check` with the `operands` as written in the source;
/// `advised`: the error already names a test or a precondition that does it.
fn operation(check: OperationCheck, operands: Option<(String, Option<String>)>, advised: bool) -> String {
    let Some(forms) = forms(check) else {
        return "test the bounds (`lo <= hi && hi <= a.len`) or state them as preconditions of the parameters".into();
    };
    let y = (check != OperationCheck::Negation).then(|| "y".to_string());
    let (x, y) = operands.unwrap_or_else(|| ("x".into(), y));
    let write = |f: Form| f.write(&x, y.as_deref());
    let optional = write(forms.optional);
    let divisor = y.as_deref().unwrap_or("y");
    let (test, none, wraps) = match check {
        OperationCheck::Overflow(op) => {
            (format!("bound the operands of `{}` by a test or a precondition", op.symbol()), "on overflow", "wraps around")
        }
        OperationCheck::Division(op) => (
            format!(
                "exclude the divisor 0 by a test or the precondition `{divisor} != 0` (a signed `{0}` also overflows for \
                 `MIN {0} -1`)",
                op.symbol()
            ),
            "where the division would panic",
            "",
        ),
        OperationCheck::ShiftAmount(_) => (
            "bound the amount by a test or a precondition, or mask it to the width of the type (`& 63` for 64 bits)".into(),
            "if the amount is out of range",
            "uses the amount modulo the width",
        ),
        _ => ("test that the value is not `MIN`".into(), "for `MIN`", "leaves `MIN` as it is"),
    };
    let mut out = if advised { String::new() } else { format!("{test}, or ") };
    out += &format!("use {optional} (`std.num`), which is `none` {none}");
    let intended: Vec<String> = [(forms.wrapping, wraps), (forms.saturating, "stops at the limit of the type")]
        .into_iter()
        .filter_map(|(form, does)| Some(format!("{} {does}", write(form?))))
        .collect();
    if !intended.is_empty() {
        out += &format!(", or, where that is intended, {}", intended.join(" and ").replacen(" and ", " or ", 1));
    }
    out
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
    use crate::driver::check_source;

    #[test]
    fn a_push_becomes_its_try_push() {
        let r = of_kind(NoPanic, &SiteKind::Push, "log.push(x)");
        assert!(r.starts_with("write `log.try_push(x)` instead"), "{r}");
        assert!(r.contains("`HeapErr::OutOfMemory`") && r.contains("`catch`"), "{r}");
        let long = "log.push(a)\n";
        assert!(of_kind(NoPanic, &SiteKind::Push, long).starts_with("use `try_push`"));
        assert!(of_kind(NoAlloc, &SiteKind::Push, "log.push(x)").starts_with("grow the array before the call"));
    }

    #[test]
    fn the_overflow_remedy_names_the_operation() {
        let r = of_kind(NoPanic, &SiteKind::Operation(OperationCheck::Overflow(BinOp::Mul)), "a * b");
        assert!(r.contains("operands of `*`") && r.contains("`x *% y`") && r.contains("`x.try_mul(y)`"), "{r}");
    }

    /// Every form that the advice names exists: a function that uses it compiles, for signed and unsigned types, and so
    /// does the import of the module.
    #[test]
    fn the_named_forms_exist() {
        let mut checks = vec![OperationCheck::Negation];
        checks.extend([BinOp::Add, BinOp::Sub, BinOp::Mul].map(OperationCheck::Overflow));
        checks.extend([BinOp::Div, BinOp::Rem].map(OperationCheck::Division));
        checks.extend([BinOp::Shl, BinOp::Shr].map(OperationCheck::ShiftAmount));
        let mut functions = String::from("use std.num\n");
        for ty in ["u8", "u32", "usize", "i8", "i32", "i64"] {
            for check in &checks {
                let unary = *check == OperationCheck::Negation;
                if unary && ty.starts_with('u') {
                    continue;
                }
                let amount = if matches!(check, OperationCheck::ShiftAmount(_)) { "u32" } else { ty };
                let forms = forms(*check).unwrap();
                for (form, result) in [
                    (Some(forms.optional), format!("?{ty}")),
                    (forms.wrapping, ty.to_string()),
                    (forms.saturating, ty.to_string()),
                ] {
                    let Some(form) = form else { continue };
                    let (n, code) = (functions.lines().count(), form.write("x", (!unary).then_some("y")));
                    functions += &format!("pub {result} f{n}({ty} x, {amount} y) {{ {} }}\n", code.trim_matches('`'));
                }
            }
        }
        let errors = check_source(&format!("{functions}u8 main() {{ 0 }}\n"));
        assert!(errors.is_empty(), "{functions}{errors:#?}");
    }

    #[test]
    fn an_operation_names_its_operands() {
        let operands = || Some(("n".to_string(), Some("n".to_string())));
        assert_eq!(
            operation(OperationCheck::Overflow(BinOp::Mul), operands(), true),
            "use `n.try_mul(n)` (`std.num`), which is `none` on overflow, or, where that is intended, `n *% n` wraps \
             around or `n.saturating_mul(n)` stops at the limit of the type"
        );
    }

    #[test]
    fn the_help_lists_each_remedy_once_and_the_attribute_last() {
        let push = of_kind(NoPanic, &SiteKind::Push, "v.push(1)");
        let unwrap = of_kind(NoPanic, &SiteKind::UnhandledError, "f()!!");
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
