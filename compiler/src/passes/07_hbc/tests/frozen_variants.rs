//! The messages of the frozen-variant duty: why a write counts as one of the enum that a link depends on.

use super::*;
use crate::passes::hbc::{in_place, writes};

/// The enum and the function that returns a link into its payload.
const VALUE: &str = "enum Value(Number(usize), Text([]char))\n\
    ?&mut usize number(&mut Value v) { match v { Value::Number(mut n) => some(&mut n), _ => none } }\n";

/// The only error of the program: `VALUE`, then `functions`.
fn error(functions: &str) -> (String, Diag) {
    let src = format!("{VALUE}{functions}\nu8 main() {{ 0 }}");
    let mut diags = run(&src).hbc.diags;
    assert_eq!(diags.len(), 1, "{functions}: {:?}", diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
    (src, diags.remove(0))
}

/// The function is right for callers that pass different values, so the message says that a caller may pass the same
/// one twice, at both parameters, and how to do without the link after the write.
#[test]
fn a_write_through_another_parameter_names_both_parameters() {
    let (src, d) = error(
        "u0 f(&mut Value a,\n &mut Value b) {\n if some(p) = number(a) {\n *b = Value::Text(\"text\")\n *p = 1 } }",
    );
    assert_eq!(
        d.msg,
        "overwriting `*b` may change the variant of an enum while `p` links into its payload (the enum is a `Value`)"
    );
    assert_eq!(
        d.labels_by_line(&src),
        vec![
            "6: this write goes through `b`, which may lead to the same storage as `a`",
            "5: the link into the payload is created here",
            "5: `p` is declared here",
            "3: the linked enum lies in storage that `a` leads to",
            "4: a caller may pass a link to the same storage in `b`",
        ]
    );
    assert!(d.notes.iter().any(|n| n.starts_with("`a` and `b` may lead to the same storage")), "{:?}", d.notes);
    assert_eq!(
        d.hints(),
        vec![
            "use `p` only before this point, or move this write after the last use; if only the value is needed \
             afterwards, copy it out first"
        ]
    );
}

/// The same for a function that is given one of the parameters, for a link stored in a parameter, and for a receiver.
#[test]
fn writes_of_callees_and_links_in_parameters_name_both_parameters() {
    let set = "u0 set(&mut Value v) { *v = Value::Text(\"text\") }\n";
    let rows = "struct Rows(&mut [Value] rows)\n";
    for (functions, first, second) in [
        (format!("{set}u0 f(&mut Value a, &mut Value b) {{ if some(p) = number(a) {{ set(b)\n *p = 1 }} }}"), "a", "b"),
        (
            format!(
                "{rows}u0 f(Rows r, &mut [Value] b) {{ if some(p) = number(&mut r.rows[0]) {{ \
                 b[0] = Value::Number(2)\n *p = 1 }} }}"
            ),
            "r",
            "b",
        ),
        (
            format!(
                "{rows}impl Rows {{ u0 mut.f(&mut [Value] b) {{ if some(p) = number(&mut this.rows[0]) {{ \
                 b[0] = Value::Number(2)\n *p = 1 }} }} }}"
            ),
            "this",
            "b",
        ),
    ] {
        let (_, d) = error(&functions);
        let note = format!("`{first}` and `{second}` may lead to the same storage");
        assert!(d.notes.iter().any(|n| n.starts_with(&note)), "{functions}: {:?}", d.notes);
    }
}

/// Two elements behind one parameter: no second parameter is to blame.
#[test]
fn a_write_through_the_same_parameter_names_no_second_one() {
    let (_, d) = error(
        "u0 f(&mut [Value] a, usize i, usize j) { if some(p) = number(&mut a[i]) {\n\
         a[j] = Value::Number(2)\n *p = 1 } }",
    );
    assert!(!d.notes.iter().any(|n| n.contains("may lead to the same storage")), "{:?}", d.notes);
}

/// If the arguments of a call through a function value do not show what its result links into (a mistake of the compiler,
/// which stops only a build with debug assertions), any enum counts: the program is refused, not accepted on a doubtful
/// summary.
#[test]
fn doubtful_function_values_may_return_links_into_any_enum() {
    let src = format!(
        "{VALUE}struct Entry(usize n)\n&Entry same(&Entry e) {{ e }}\n&Entry other(&Entry e) {{ _ := 0\n e }}\n\
         u8 main() {{ mut ?Entry last = none\n e := Entry(1)\n mut [fn &Entry (&Entry)] fs = [same]\n\
         for _i in 0..2 {{ fs.push(other) }}\n if some(l) = &last {{ return l.n as u8 }}\n\
         r := (fs[0])(&e)\n last = some(Entry(2))\n if r.n == 1 {{ 0 }} else {{ 1 }} }}"
    );
    assert_eq!(run(&src).hbc.diags.iter().map(|d| &d.msg).collect::<Vec<_>>(), Vec::<&String>::new());
    let (program, typed, mir) = build_mir(&src, true);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    rel.set_writes(writes::summaries(&rel, &mir.bodies));
    let sums = summaries::compute(&rel, &mir.bodies);
    let diags = in_place::errors_with_doubtful_function_values(&rel, &program, &mir.bodies, &sums);
    let writes = diags.iter().any(|d| d.msg.starts_with("overwriting `last` may change the variant of an enum"));
    assert!(writes, "{:?}", diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
}
