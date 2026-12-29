//! Missing preconditions of bounds checks (D242): the report names the precondition on a parameter under which the
//! analysis proves a residual check, why the check fails without it, and a quick fix that writes it.

use super::{Out, run};
use crate::datastructures::instrumentation::{Reason, Verdict};
use crate::datastructures::ir::mir::RtKind;

/// The reasons of the residual bounds checks of `f`.
fn residual(o: &Out, f: &str) -> Vec<Reason> {
    o.verdicts(f, RtKind::BoundsCheck)
        .into_iter()
        .flat_map(|v| match v {
            Verdict::Residual(r) => r,
            _ => Vec::new(),
        })
        .collect()
}

/// `src` with the quick fix of the one residual bounds check of `f` applied.
fn fixed(src: &str, o: &Out, f: &str) -> String {
    let reasons = residual(o, f);
    let insertion = reasons[0].remedy.as_ref().and_then(|r| r.insertion.clone()).expect("a quick fix");
    let mut out = src.to_string();
    out.replace_range(insertion.at..insertion.at + insertion.replaced, &insertion.text);
    out
}

const BEST: &str = "struct Player([char] name, u32 score)\n\
    &Player best([]Player players) {\n    mut usize top = 0\n    for i in 1..players.len {\n        \
    if players[i].score > players[top].score { top = i }\n    }\n    &players[top]\n}\n\
    u8 main() { mut players := new [Player]\n players.push(Player(\"ada\", 12))\n players.push(Player(\"bob\", 30))\n \
    p := best(&players)\n 0 }\n";

/// The owner's example of the tour: `top` is below the length on every path except for an empty array.
#[test]
fn a_minimum_length_is_suggested_with_the_failing_case() {
    let o = run(BEST);
    let reasons = residual(&o, "best");
    assert_eq!(reasons.len(), 1, "{reasons:#?}");
    assert_eq!(
        reasons[0].detail,
        "`top` is smaller than `players.len` on every path except when `players` is empty: then `top` is 0"
    );
    let remedy = reasons[0].remedy.as_ref().unwrap();
    assert_eq!(
        remedy.hint,
        "add the precondition `players.len > 0` to the parameter `players` of `best` (`[]Player players: \
         players.len > 0`); the callers then show it where they call `best`. Or, if callers may pass an empty \
         `players`, return an optional (`?&Player`): test `players.len > 0` and return `none` otherwise."
    );
    let insertion = remedy.insertion.as_ref().unwrap();
    assert_eq!((insertion.title.as_str(), insertion.text.as_str()), ("add the precondition `players.len > 0`", ": players.len > 0"));
    // the fix applied: no check remains, and `main` shows the precondition
    let src = fixed(BEST, &o, "best");
    assert!(src.contains("&Player best([]Player players: players.len > 0) {"), "{src}");
    let o = run(&src);
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("best", RtKind::BoundsCheck) && o.all_proven("main", RtKind::BoundsCheck));
}

/// An index that is a parameter: `i < a.len`, written after the parameter; a parameter with a condition gets it
/// added with `&&`.
#[test]
fn an_index_parameter_gets_a_bound_by_the_length() {
    let src = "i64 at([]i64 a, usize i) { a[i] }\nu8 main() { v := [1 as i64, 2]\n discard at(v[..], 1)\n 0 }\n";
    let o = run(src);
    let r = &residual(&o, "at")[0];
    assert_eq!(
        r.detail,
        "`i` is a parameter, and nothing in `at` compares it with `a.len`: the check fails for calls with `i >= a.len`"
    );
    assert!(r.remedy.as_ref().unwrap().hint.starts_with("add the precondition `i < a.len` to the parameter `i` of `at` (`usize i: i < a.len`)"));
    let o2 = run(&fixed(src, &o, "at"));
    assert!(o2.errors().is_empty() && o2.all_proven("at", RtKind::BoundsCheck), "{:?}", o2.errors());

    let src = "i64 at([]i64 a, usize i: i < 10) { a[i] }\nu8 main() { v := [1 as i64, 2]\n discard at(v[..], 1)\n 0 }\n";
    let o = run(src);
    let hint = residual(&o, "at")[0].remedy.clone().unwrap().hint;
    assert!(hint.contains("(`usize i: i < 10 && i < a.len`)"), "{hint}");
    let fixed = fixed(src, &o, "at");
    assert!(fixed.contains("usize i: i < 10 && i < a.len)"), "{fixed}");
    assert!(run(&fixed).all_proven("at", RtKind::BoundsCheck));
}

/// The other forms: a bound below which the index stays (`n <= a.len`), a constant index (`a.len > 2`), an array of
/// constant length (`i < 4`), a row-major index (`n * n <= grid.len`), an array built with a parameter's number of
/// elements (`src < n`).
#[test]
fn bounds_constants_products_and_built_lengths_are_suggested() {
    let cases = [
        ("i64 f([]i64 a, usize n) { mut i64 s = 0\n for i in 0..n { s += a[i] }\n s }", "n <= a.len"),
        ("i64 f([]i64 a) { a[2] }", "a.len > 2"),
        ("i64 f([i64; 4] a, usize i) { a[i] }", "i < 4"),
        ("u0 f([]mut f64 grid, usize n) { for r in 0..n { for c in 0..n { grid[r * n + c] = 0.0 } } }", "n * n <= grid.len"),
        ("i64 f(usize n, usize src) { mut v := new [i64]\n for _ in 0..n { v.push(0) }\n v[src] }", "src < n"),
    ];
    for (f, cond) in cases {
        let o = run(&format!("{f}\nu8 main() {{ 0 }}\n"));
        let hint = residual(&o, "f")[0].remedy.clone().expect(f).hint;
        assert!(hint.starts_with(&format!("add the precondition `{cond}`")), "{f}: {hint}");
    }
}

/// No precondition is suggested that does not prove the check (`i < a.len` does not prove `a[i + 1]`), nor for an
/// index read from memory: the old advice stays.
#[test]
fn without_a_proving_precondition_the_old_advice_stays() {
    let o = run("i64 f([]i64 a, usize i) { a[i + 1] }\nu8 main() { 0 }\n");
    let r = &residual(&o, "f")[0];
    assert_eq!(r.detail, "the index is computed at run time and not known to be smaller than the length");
    assert!(r.remedy.is_none());
    let o = run("i64 f([]i64 a, []usize idx: idx.len > 0) { a[idx[0]] }\nu8 main() { 0 }\n");
    let r = &residual(&o, "f")[0];
    assert!(r.detail.starts_with("the index `idx[0]` is read from memory"), "{}", r.detail);
    assert!(r.remedy.as_ref().unwrap().hint.starts_with("read `idx[0]` into a variable"));
}

/// The shared world of the tests of indices into shared storage.
const WORLD: &str = "struct Stats(u64 score)\nstruct Player([char] name, Stats stats)\nstruct World([Player] players)\n\
    sync World world = World([Player(\"ada\", Stats(0))])\n";

/// An index into an array reached through the binding of a `lock` block on `sync` storage: a precondition cannot
/// help (other tasks may change the length before the block holds its lock), so the advice is a test inside the
/// block, with a quick fix that wraps the statement in it; the fixed program has no check.
#[test]
fn an_index_into_shared_storage_gets_a_test_inside_the_lock() {
    let src = format!(
        "{WORLD}u0 reward(usize i) {{\n    lock world as frame w {{\n        lock w.players as frame ps {{\n            \
         lock ps[i].stats as mut s {{\n                s.score += 10\n            }}\n        }}\n    }}\n}}\n\
         u8 main() {{ reward(0)\n 0 }}\n"
    );
    let o = run(&src);
    let r = &residual(&o, "reward")[0];
    assert_eq!(
        r.detail,
        "the index `i` comes from a parameter and the length from shared data: a precondition `i < ps.len` would hold \
         only where the function is called, and other tasks may change `ps.len` before the `lock` block holds it"
    );
    let remedy = r.remedy.as_ref().unwrap();
    assert!(remedy.hint.starts_with("test `i < ps.len` inside the `lock` block, around the access"), "{}", remedy.hint);
    assert!(!remedy.hint.contains("add the precondition"));
    let fixed = fixed(&src, &o, "reward");
    assert!(
        fixed.contains(
            "        lock w.players as frame ps {\n            if i < ps.len {\n                lock ps[i].stats as mut s {\n                    \
             s.score += 10\n                }\n            }\n        }\n"
        ),
        "{fixed}"
    );
    let o = run(&fixed);
    assert!(o.errors().is_empty() && o.all_proven("reward", RtKind::BoundsCheck), "{:?}", o.errors());
    // under a read lock of the root: the same advice; no fix where the statement does not start with the access
    let src = format!("{WORLD}u64 score(usize i) {{ lock world as w {{ w.players[i].stats.score }} }}\nu8 main() {{ 0 }}\n");
    let o = run(&src);
    let r = &residual(&o, "score")[0];
    assert!(r.detail.starts_with("the index `i` comes from a parameter and the length from shared data"), "{}", r.detail);
    assert!(r.remedy.as_ref().unwrap().insertion.is_none());
}
