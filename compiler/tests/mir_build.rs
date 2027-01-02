//! MIR construction: snapshot tests of the MIR of small functions (pretty-printed), diagnostics of the
//! definite-initialization analysis, and properties of the instrumentation table.
//!
//! Set `UPDATE_SNAPSHOTS=1` to print the actual MIR of failing snapshots in a form that can be pasted.

use oof::datastructures::ir::hir::{ExprKind, Lit};
use oof::datastructures::ir::mir::{self, RtKind, StatementKind};
use oof::passes::mir_build::{self, pretty, MirOutput};
use oof::passes::type_checker::check_program;
use oof::datastructures::types::def::DefKind;
use oof::utils::diag::{Diag, Diags};
use oof::passes::resolver::{load_source, Program};
use oof::datastructures::types::sigs::Typed;
use oof::datastructures::types::ty::TyKind;

struct Built {
    program: Program,
    typed: Typed,
    mir: MirOutput,
}

/// `src` with `use std.thread` at its end if it spawns threads without importing the module, so that the sources of
/// the tests stay short (at the end, the lines of the source keep their numbers).
fn with_thread_import(src: &str) -> String {
    if src.contains("thread::") && !src.contains("use std.thread") { format!("{src}\nuse std.thread\n") } else { src.to_string() }
}

fn build(src: &str) -> Built {
    build_changed(src, |_, _| {})
}

/// [`build`] of the checked program after `change`, which can make it one that the type checker would not produce.
fn build_changed(src: &str, change: impl FnOnce(&Program, &mut Typed)) -> Built {
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let mut typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "front end errors: {errors:#?}");
    change(&program, &mut typed);
    let lift_errors = mir_build::lift(&mut program, &mut typed);
    assert!(lift_errors.is_empty(), "context lifting errors: {lift_errors:#?}");
    let mir = mir_build::build(&program, &typed);
    Built { program, typed, mir }
}

impl Built {
    fn body(&self, name: &str) -> &mir::Body {
        let (def, _) = self
            .program
            .defs
            .iter()
            .find(|(_, d)| d.module == self.program.root && d.name == name && matches!(d.kind, DefKind::Fn | DefKind::AssocFn))
            .unwrap_or_else(|| panic!("no function `{name}`"));
        &self.mir.bodies[&def]
    }

    fn pretty(&self, name: &str) -> String {
        pretty::body_to_string(self.body(name), &self.typed)
    }

    fn errors(&self) -> Vec<String> {
        self.mir.diags.iter().map(|d| d.msg.clone()).collect()
    }
}

#[track_caller]
fn snapshot(src: &str, name: &str, expected: &str) {
    let b = build(src);
    assert!(b.errors().is_empty(), "unexpected MIR diagnostics: {:#?}", b.errors());
    let actual = b.pretty(name);
    let norm = |s: &str| s.lines().map(str::trim_end).collect::<Vec<_>>().join("\n").trim().to_string();
    if norm(&actual) != norm(expected) {
        if std::env::var_os("UPDATE_SNAPSHOTS").is_some() {
            eprintln!("--- actual MIR of `{name}`:\n{actual}");
        }
        panic!("MIR of `{name}` differs\n--- expected\n{}\n--- actual\n{}", norm(expected), norm(&actual));
    }
}

const POINT: &str = "@copy struct Point(i32 x, i32 y)\nu0 consume(*Point p) { }\n";

#[test]
fn arithmetic_is_one_statement() {
    snapshot(
        "i32 add(i32 a, i32 b) { a + b }\nu8 main() { 0 }",
        "add",
        r#"
fn#0(_1: i32, _2: i32) -> i32 {
    let _0: i32;
    let _3: u0;
    bb0: {
        _0 = Add(copy _1, copy _2);
        StorageDead(_2);
        StorageDead(_1);
        return;
    }
}
"#,
    );
}

#[test]
fn overwriting_an_owner_destroys_the_old_value_first() {
    snapshot(
        &format!("{POINT}u0 overwrite() {{\n mut p := new Point(1, 2)\n p = new Point(3, 4)\n}}\nu8 main() {{ 0 }}"),
        "overwrite",
        r#"
fn#4() -> u0 {
    let _0: u0;
    let _1: u0;
    let mut _2: *struct#0; // p
    let _3: struct#0;
    let _4: *struct#0;
    let _5: struct#0;
    let _6: *struct#0;
    bb0: {
        StorageLive(_2);
        StorageLive(_3);
        _3 = struct#0(const 1_i32, const 2_i32);
        _2 = new(move _3);
        StorageDead(_3);
        StorageLive(_4);
        StorageLive(_5);
        _5 = struct#0(const 3_i32, const 4_i32);
        _4 = new(move _5);
        StorageLive(_6);
        _6 = move _2;
        DestroyGroup([_6], check L0002);
        StorageDead(_6);
        _2 = move _4;
        StorageDead(_5);
        StorageDead(_4);
        DestroyGroup([_2], check L0001);
        StorageDead(_2);
        return;
    }
}
"#,
    );
}

/// Unpacking a value of a move type copies the fields of copy types out of it: the links among them are destroyed in
/// the unpacked temporary before it ends, so the counts the value itself holds are released (a linear struct,
/// whose destructor the unpacking skips, as well as an affine one).
#[test]
fn unpacking_destroys_the_copied_links_of_the_value() {
    snapshot(
        "struct N(i32 v)\n@linear struct L(i32 id, ?&N l)\ni32 f(L x) {\n id, l := x\n id\n}\nu8 main() { 0 }",
        "f",
        r#"
fn#5(_1: struct#2) -> i32 {
    let _0: i32;
    let _2: u0;
    let _3: struct#2;
    let _4: i32; // id
    let _5: ?&struct#0; // l
    let _6: ?&struct#0;
    bb0: {
        StorageLive(_3);
        _3 = move _1;
        StorageLive(_4);
        _4 = copy _3.0;
        StorageLive(_5);
        _5 = copy _3.1;
        rt l0001 retain(_5);
        DestroyGroup([_5]);
        StorageLive(_6);
        _6 = move _3.1;
        DestroyGroup([_6]);
        StorageDead(_6);
        StorageDead(_3);
        _0 = copy _4;
        StorageDead(_5);
        StorageDead(_4);
        StorageDead(_1);
        return;
    }
}
"#,
    );
}

/// Moving out of the target of an optional owner takes the owner into a temporary first (leaving `none`): the move
/// out of its target is tracked, so the temporary ends as a shell and the optional, now `none`, destroys nothing.
/// Moving out of the target in place left the optional destroying the target a second time.
#[test]
fn moving_out_of_an_optional_owner_target_takes_the_owner() {
    snapshot(
        "struct T(i64 v)\nstruct H(i64 value, ?&mut T link)\n\
         i64 f(*mut H h) {\n mut ?*mut H first = none\n first = h\n value, _ := *first?!\n value\n}\nu8 main() { 0 }",
        "f",
        r#"
fn#5(_1: *struct#2) -> i64 {
    let _0: i64;
    let _2: u0;
    let mut _3: ?*struct#2; // first
    let _4: ?*struct#2;
    let _5: u1;
    let _6: *struct#2;
    let _7: struct#2;
    let _8: i64; // value
    let _9: ?&mut struct#0;
    bb0: {
        rt o0001 set_parent(_1, none);
        StorageLive(_3);
        _3 = const none;
        StorageLive(_4);
        _4 = some(move _1);
        _3 = move _4;
        StorageDead(_4);
        StorageLive(_5);
        _5 = is_some(_3);
        if copy _5 -> [true: bb1, false: bb2];
    }
    bb1: {
        StorageLive(_6);
        _6 = move (_3 as some);
        SetNone(_3);
        StorageLive(_7);
        DestroyGroup([storage((*_6))], check L0001);
        _7 = move (*_6);
        StorageLive(_8);
        _8 = copy _7.0;
        StorageLive(_9);
        _9 = move _7.1;
        DestroyGroup([_9]);
        StorageDead(_9);
        StorageDead(_7);
        DestroyGroup([shell(_6)], check L0002);
        StorageDead(_6);
        StorageDead(_5);
        _0 = copy _8;
        StorageDead(_8);
        StorageDead(_3);
        StorageDead(_1);
        return;
    }
    bb2: {
        panic("unwrapped none");
    }
}
"#,
    );
}

/// A value in parts and the whole variables around it are destroyed in one group, however many there are.
#[test]
fn value_in_parts_shares_its_group_with_all_whole_neighbours() {
    let neighbours: String = (0..100).map(|i| format!(" _n{i} := new F({i})\n")).collect();
    let b = build(&format!(
        "struct F(i64 id)\nimpl F {{ @implicit pub u0 drop(Self self) {{ }} }}\n\
         struct U(*mut F f, i64 n)\nimpl U {{ @implicit pub u0 drop(Self self) {{ f, n := self }} }}\n\
         u0 run(u1 whole) {{\n mut a := F(200)\n{neighbours} mut U u\n\
         if whole {{ u = U(new F(1), 3) }} else {{ u.f = new F(2) }}\n}}\nu8 main() {{ 0 }}"
    ));
    assert!(b.errors().is_empty(), "unexpected MIR diagnostics: {:#?}", b.errors());
    let pretty = b.pretty("run");
    let groups: Vec<&str> = pretty.lines().filter(|l| l.contains("DestroyGroup")).collect();
    assert_eq!(groups.len(), 2, "one group where `u` is whole, one where it is in parts: {groups:#?}");
}

/// A value and each of its parts, down to the innermost, is assigned as a whole on one path and in parts on the others.
/// A value that shares its decision with its neighbours copies them, which must not multiply over the levels: every
/// function has one budget for it.
#[test]
fn nested_values_in_parts_do_not_multiply_the_code() {
    let mut items = "struct F(i64 id)\nimpl F { @implicit pub u0 drop(Self self) { } }\n".to_string();
    let mut values = vec![("F".to_string(), "F(k)".to_string())];
    for level in 0..4 {
        let (part, value) = &values[level];
        items += &format!("struct T{level}({part} a, {part} b)\n");
        items += &format!("impl T{level} {{ @implicit pub u0 drop(Self self) {{ a, b := self }} }}\n");
        values.push((format!("T{level}"), format!("T{level}({value}, {value})")));
    }
    let mut body = " mut T3 v\n".to_string();
    let mut places = vec!["v".to_string()];
    for (level, (_, value)) in values.iter().enumerate().rev() {
        for place in &places {
            body += &format!(" if k == {level} {{ {place} = {value} }}\n");
        }
        places = places.iter().flat_map(|p| [format!("{p}.a"), format!("{p}.b")]).collect();
    }
    let b = build(&format!("{items}u0 run(i64 k) {{\n{body}}}\nu8 main() {{ 0 }}"));
    assert!(b.errors().is_empty(), "unexpected MIR diagnostics: {:#?}", b.errors());
    let blocks = b.pretty("run").lines().filter(|l| l.starts_with("    bb")).count();
    assert!(blocks < 4000, "{blocks} blocks");
}

#[test]
fn conditional_move_uses_a_drop_flag() {
    snapshot(
        &format!("{POINT}u0 cond(u1 c) {{\n p := new Point(1, 2)\n if c {{ consume(p) }}\n}}\nu8 main() {{ 0 }}"),
        "cond",
        r#"
fn#4(_1: u1) -> u0 {
    let _0: u0;
    let _2: u0;
    let _3: *struct#0; // p
    let _4: struct#0;
    let _5: u1;
    let _6: u1;
    bb0: {
        _6 = const false;
        StorageLive(_3);
        _6 = const false;
        StorageLive(_4);
        _4 = struct#0(const 1_i32, const 2_i32);
        _3 = new(move _4);
        _6 = const true;
        StorageDead(_4);
        StorageLive(_5);
        _5 = copy _1;
        if copy _5 -> [true: bb2, false: bb3];
    }
    bb1: {
        StorageDead(_5);
        if copy _6 -> [true: bb6, false: bb5];
    }
    bb2: {
        _6 = const false;
        _0 = fn#3(move _3) -> bb4;
    }
    bb3: {
        goto bb1;
    }
    bb4: {
        goto bb1;
    }
    bb5: {
        _6 = const false;
        StorageDead(_3);
        _6 = const false;
        StorageDead(_1);
        return;
    }
    bb6: {
        DestroyGroup([_3], check L0001);
        goto bb5;
    }
}
"#,
    );
}

#[test]
fn dynamic_index_is_bounds_checked() {
    snapshot(
        "i32 index([i32; 4] a, usize i) { a[i] }\ni32 konst([i32; 4] a) { a[2] }\nu8 main() { 0 }",
        "index",
        r#"
fn#0(_1: [i32; 4], _2: usize) -> i32 {
    let _0: i32;
    let _3: u0;
    let _4: usize;
    let _5: usize;
    bb0: {
        StorageLive(_4);
        _4 = copy _2;
        StorageLive(_5);
        _5 = len(_1);
        rt B0001 check_bounds(copy _4, copy _5);
        _0 = copy _1[_4];
        StorageDead(_5);
        StorageDead(_4);
        StorageDead(_2);
        StorageDead(_1);
        return;
    }
}
"#,
    );
    snapshot(
        "i32 konst([i32; 4] a) { a[2] }\nu8 main() { 0 }",
        "konst",
        r#"
fn#0(_1: [i32; 4]) -> i32 {
    let _0: i32;
    let _2: u0;
    bb0: {
        _0 = copy _1[2];
        StorageDead(_1);
        return;
    }
}
"#,
    );
}

/// The link in `r` ends right after its last use (D124), before the checked destruction of `x` at the scope exit.
#[test]
fn linked_local_is_checked_at_scope_exit() {
    snapshot(
        "i32 link() {\n x := 5\n &i32 r = &x\n *r\n}\nu8 main() { 0 }",
        "link",
        r#"
fn#0() -> i32 {
    let _0: i32;
    let _1: u0;
    let _2: i32; // x
    let _3: &i32; // r
    bb0: {
        StorageLive(_2);
        _2 = const 5_i32;
        StorageLive(_3);
        _3 = &_2;
        rt l0001 retain(_3);
        _0 = copy (*_3);
        DestroyGroup([_3]);
        DestroyGroup([_2], check L0001);
        StorageDead(_3);
        StorageDead(_2);
        return;
    }
}
"#,
    );
}

/// D124: a link ends after its last use on every path — in the branch that uses it after that use, at the start of
/// the branch that does not.
#[test]
fn link_ends_after_its_last_use_on_every_path() {
    snapshot(
        "i32 pick(u1 c) {\n x := 5\n &i32 r = &x\n if c { *r } else { 0 }\n}\nu8 main() { 0 }",
        "pick",
        r#"
fn#0(_1: u1) -> i32 {
    let _0: i32;
    let _2: u0;
    let _3: i32; // x
    let _4: &i32; // r
    let _5: u1;
    bb0: {
        StorageLive(_3);
        _3 = const 5_i32;
        StorageLive(_4);
        _4 = &_3;
        rt l0001 retain(_4);
        StorageLive(_5);
        _5 = copy _1;
        if copy _5 -> [true: bb2, false: bb3];
    }
    bb1: {
        StorageDead(_5);
        DestroyGroup([_3], check L0001);
        StorageDead(_4);
        StorageDead(_3);
        StorageDead(_1);
        return;
    }
    bb2: {
        _0 = copy (*_4);
        DestroyGroup([_4]);
        goto bb1;
    }
    bb3: {
        DestroyGroup([_4]);
        _0 = const 0_i32;
        goto bb1;
    }
}"#,
    );
}

/// D124: a link used in a loop lives as long as the loop and ends where the loop is left.
#[test]
fn link_used_in_a_loop_ends_at_the_loop_exit() {
    snapshot(
        "i32 sum() {\n x := 5\n &i32 r = &x\n mut i32 s = 0\n while s < 3 { s += *r }\n s\n}\nu8 main() { 0 }",
        "sum",
        r#"
fn#0() -> i32 {
    let _0: i32;
    let _1: u0;
    let _2: i32; // x
    let _3: &i32; // r
    let mut _4: i32; // s
    let _5: u1;
    bb0: {
        StorageLive(_2);
        _2 = const 5_i32;
        StorageLive(_3);
        _3 = &_2;
        rt l0001 retain(_3);
        StorageLive(_4);
        _4 = const 0_i32;
        goto bb1;
    }
    bb1: {
        StorageLive(_5);
        _5 = Lt(copy _4, const 3_i32);
        if copy _5 -> [true: bb3, false: bb2];
    }
    bb2: {
        DestroyGroup([_3]);
        StorageDead(_5);
        _0 = copy _4;
        DestroyGroup([_2], check L0001);
        StorageDead(_4);
        StorageDead(_3);
        StorageDead(_2);
        return;
    }
    bb3: {
        _4 = Add(copy _4, copy (*_3));
        goto bb1;
    }
}"#,
    );
}

#[test]
fn owner_installed_into_heap_is_checked() {
    let b = build(
        "struct Node(i32 v, ?*Node next)\nu0 link(&mut Node from, *Node to) { from.next = some(to) }\nu8 main() { 0 }",
    );
    let s = b.pretty("link");
    let ancestor = s.find("rt O0001 check_not_ancestor(").expect("O check");
    let destroy = s.find("DestroyGroup([").expect("old value destroyed");
    let store = s.find("((*_1).1) = move").or_else(|| s.find("(*_1).1 = move")).expect("store");
    let parent = s.find("rt o0002 set_parent(").expect("o update");
    // the old value is destroyed first: its destructor may move owners
    assert!(destroy < ancestor && ancestor < store && store < parent, "{s}");
}

#[test]
fn every_site_is_in_the_table_with_dense_ordinals() {
    let b = build(&format!(
        "{POINT}i32 f([i32; 4] a, usize i, usize j) {{ a[i] + a[j] }}\nu0 grow(&mut [i32] v) {{ v.push(1)\n v.pop(); }}\n\
         u8 main() {{\n mut p := new Point(1, 2)\n &Point r = &*p\n p = new Point(3, 4)\n 0\n}}"
    ));
    assert_sites_are_the_table(&b);
    // the two bounds checks of `f` are numbered in source order
    let f = b.pretty("f");
    assert!(f.find("B0001").unwrap() < f.find("B0002").unwrap());
    // the instances of generic library code too (`Map` pushes onto its growable arrays)
    let b = build_monomorphized(
        "use std.collections::{ Map }\nu8 main() {\n mut m := Map[u32, u32]()\n discard m.insert(1, 2)\n 0\n}",
    );
    assert!(b.mir.instrs.iter().any(|i| i.id.kind == RtKind::RelocationCheck), "the instances push");
    assert_sites_are_the_table(&b);
}

/// Every instrumentation site of the MIR bodies, in statements and in the calls that perform checks themselves
/// (the relocation check of `push`, the sites of a context start, [`mir::BasicBlock::instr_ids`]), is in the table
/// of sites, and the table has no other entries: the report, built from the table, lists every runtime operation
/// (T3). The ordinals per item and kind are `0..n`.
fn assert_sites_are_the_table(b: &Built) {
    let mut seen: Vec<_> = b.mir.bodies.values().flat_map(|body| &body.blocks).flat_map(|bb| bb.instr_ids()).collect();
    seen.sort();
    seen.dedup();
    let table: Vec<_> = b.mir.instrs.iter().map(|i| i.id).collect();
    assert_eq!(seen, table);
    let mut by: std::collections::HashMap<(u32, RtKind), Vec<u32>> = Default::default();
    for id in &table {
        by.entry((id.item.0, id.kind)).or_default().push(id.ordinal);
    }
    for (_, v) in by {
        assert_eq!(v, (0..v.len() as u32).collect::<Vec<_>>());
    }
}

#[test]
fn stable_ids_do_not_depend_on_unrelated_code() {
    let a = build("i32 f([i32; 4] a, usize i) { a[i] }\nu8 main() { 0 }");
    let b = build("u0 g() { }\ni32 h() { 1 }\ni32 f([i32; 4] a, usize i) { a[i] }\nu8 main() { 0 }");
    let ids = |x: &Built| -> Vec<String> {
        x.mir.instrs.iter().filter(|i| x.program.def(i.id.item).name == "f").map(|i| pretty::instr_id(&i.id)).collect()
    };
    assert_eq!(ids(&a), ids(&b));
    assert_eq!(ids(&a), vec!["B0001".to_string()]);
}

#[test]
fn use_after_move_is_an_error() {
    let b = build(&format!("{POINT}u8 main() {{\n p := new Point(1, 2)\n consume(p)\n consume(p)\n 0\n}}"));
    assert_eq!(b.errors(), vec!["use of moved value `p`"]);
}

#[test]
fn use_after_conditional_move_in_loop_is_an_error() {
    let b = build(&format!(
        "{POINT}u8 main() {{\n p := new Point(1, 2)\n mut i := 0\n while i < 3 {{ if i == 2 {{ consume(p) }}\n i += 1 }}\n 0\n}}"
    ));
    assert_eq!(b.errors(), vec!["use of moved value `p`"]);
}

/// The secondary locations of the only diagnostic of `src` as `line: text`, and its hints.
#[track_caller]
fn labels_and_hints(src: &str) -> (Vec<String>, Vec<String>) {
    let b = build(src);
    assert_eq!(b.mir.diags.len(), 1, "expected one diagnostic, got {:#?}", b.errors());
    labels_of(src, &b.mir.diags[0])
}

/// The secondary locations of `d` (a diagnostic of the single module `src`) as `line: text`, and its hints.
fn labels_of(src: &str, d: &Diag) -> (Vec<String>, Vec<String>) {
    let line = |lo: usize| src[..lo].matches('\n').count() + 1;
    let labels = d.labels.iter().map(|l| format!("{}: {}", line(l.span.lo), l.msg)).collect();
    let hints = d.notes.iter().filter_map(|n| n.strip_prefix("hint: ")).map(str::to_string).collect();
    (labels, hints)
}

#[test]
fn forbidden_moves_name_the_declaration_and_the_lock() {
    let (labels, hints) = labels_and_hints(&format!("{NODE}u0 f(&?*Node s) {{\n ?*Node t = *s }}\nu8 main() {{ 0 }}"));
    assert_eq!(labels, vec!["3: `s` declared here with type `&?*Node`"]);
    assert!(hints[0].starts_with("link to the value instead"), "{hints:?}");
    let (labels, hints) = labels_and_hints(&format!(
        "{NODE}u8 main() {{\n mut x := Node(1, none)\n lock x as v {{\n discard x\n }}\n 0\n}}"
    ));
    assert_eq!(labels[0], "5: `x` is locked here until the end of the `lock` block");
    assert_eq!(hints, vec!["move the value after the block"]);
}

#[test]
fn guard_errors_name_the_binding() {
    let (labels, _) = labels_and_hints(&format!(
        "{NODE}u1 eat(*Node n) {{ true }}\nu8 main() {{\n ?*Node o = none\n match o {{\n some(l) if eat(l) => 1,\n _ => 0 }}\n}}"
    ));
    assert!(labels[0].starts_with("7: `l` is bound here"), "{labels:?}");
}

#[test]
fn use_after_move_names_the_move_and_the_declaration() {
    let (labels, hints) =
        labels_and_hints(&format!("{POINT}u8 main() {{\n p := new Point(1, 2)\n consume(p)\n consume(p)\n 0\n}}"));
    let first = POINT.matches('\n').count();
    let expected = [(4, "`p` is used here after the move"), (3, "`p` is moved here"), (2, "`p` declared here")];
    assert_eq!(labels, expected.map(|(line, text)| format!("{}: {text}", first + line)));
    assert!(hints[0].contains("pass `&p` instead of moving the value"), "{hints:?}");
}

#[test]
fn use_after_move_in_a_loop_names_the_move_of_the_earlier_iteration() {
    let (labels, _) = labels_and_hints(&format!(
        "{POINT}u8 main() {{\n p := new Point(1, 2)\n mut i := 0\n while i < 3 {{ if i == 2 {{ consume(p) }}\n i += 1 }}\n 0\n}}"
    ));
    assert!(labels[1].ends_with("`p` is moved here, in an earlier iteration of the loop"), "{labels:?}");
}

#[test]
fn value_moved_twice_in_one_expression_is_named_once() {
    for stmt in ["x := [p, p]", "x := new [p, p]", "both(p, p)"] {
        let src = format!(
            "{POINT}u0 both(*Point a, *Point b) {{ }}\nu8 main() {{\n p := new Point(1, 2)\n {stmt}\n 0\n}}"
        );
        let (labels, hints) = labels_and_hints(&src);
        let line = POINT.matches('\n').count() + 4;
        assert_eq!(labels[0], format!("{line}: `p` is moved here more than once"), "{stmt}: {labels:?}");
        assert_eq!(labels.len(), 2, "{stmt}: {labels:?}");
        assert!(hints[0].contains("`p.clone()`"), "{stmt}: {hints:?}");
    }
}

#[test]
fn reassigned_moved_value_names_only_the_moves_after_the_assignment() {
    let (labels, _) = labels_and_hints(&format!(
        "{POINT}u8 main() {{\n mut p := new Point(1, 2)\n consume(p)\n p = new Point(3, 4)\n consume(p)\n consume(p)\n 0\n}}"
    ));
    let first = POINT.matches('\n').count();
    assert_eq!(labels[1], format!("{}: `p` is moved here", first + 5));
    assert_eq!(labels.len(), 3, "{labels:?}");
}

#[test]
fn use_of_possibly_uninitialized_is_an_error() {
    let b = build("u8 main() {\n i32 x\n if true { x = 1 }\n y := x + 1\n 0\n}");
    assert_eq!(b.errors(), vec!["use of possibly uninitialized variable `x`"]);
    let b = build("u8 main() {\n i32 x\n y := x + 1\n 0\n}");
    assert_eq!(b.errors(), vec!["use of uninitialized variable `x`"]);
}

#[test]
fn deferred_initialization_is_accepted() {
    let b = build("u8 main() {\n u32 z\n if true { z = 1 } else { z = 2 }\n w := z\n 0\n}");
    assert!(b.errors().is_empty(), "{:?}", b.errors());
}

#[test]
fn immutable_variable_assigned_twice_is_an_error() {
    let b = build("u8 main() {\n i32 x\n x = 1\n x = 2\n 0\n}");
    assert_eq!(b.errors(), vec!["cannot assign twice to immutable variable `x`"]);
}

/// The structs of the tests of refilling a moved-out value field by field (D-2026-12-21f).
const REFILL: &str = "@affine struct Leaf(i32 id)\nstruct Node(i32 id, ?*Node tail, Leaf leaf)\n\
                      @copy struct Point(i32 x, i32 y)\nstruct Shape(Point pos, Leaf tag)\n";

/// The diagnostics of `body` as the body of `u0 f(u1 c)` after the structs of [`REFILL`]: the message of each.
fn refill_errors(body: &str) -> Vec<String> {
    build(&format!("{REFILL}u0 f(u1 c) {{\n{body}\n}}\nu8 main() {{ 0 }}")).errors()
}

#[test]
fn a_value_refilled_field_by_field_is_whole_again() {
    for body in [
        // every field, in any order; a nested struct field by field or as a whole
        " mut n := Node(1, none, Leaf(1))\n m := n\n n.leaf = Leaf(2)\n n.tail = none\n n.id = 2\n k := n",
        " b := new Node(1, none, Leaf(1))\n m := *b\n b.id = 2\n b.tail = none\n b.leaf = Leaf(2)",
        " mut s := Shape(Point(1, 2), Leaf(1))\n t := s\n s.pos.y = 1\n s.tag = Leaf(2)\n s.pos.x = 3\n u := s",
        " mut s := Shape(Point(1, 2), Leaf(1))\n t := s\n s.pos = Point(3, 4)\n s.tag = Leaf(2)\n u := s",
        // on every path
        " mut n := Node(1, none, Leaf(1))\n m := n\n n.tail = none\n if c { n.id = 2\n n.leaf = Leaf(2) } else { n.leaf = Leaf(3)\n n.id = 3 }\n k := n",
        // a field written twice
        " mut n := Node(1, none, Leaf(1))\n m := n\n n.leaf = Leaf(2)\n n.leaf = Leaf(3)\n n.tail = none\n n.id = 2",
    ] {
        assert_eq!(refill_errors(body), Vec::<String>::new(), "{body}");
    }
}

#[test]
fn a_value_used_before_it_is_refilled_is_an_error() {
    let error = |name: &str| format!("`{name}` is used before all of its fields are assigned again after the move");
    for (body, name) in [
        // destroyed at the end of the scope
        (" b := new Node(1, none, Leaf(1))\n m := *b\n b.tail = none", "*b"),
        // read, moved, linked, or a field of it read
        (" mut n := Node(1, none, Leaf(1))\n m := n\n n.id = 2\n k := n", "n"),
        (" mut n := Node(1, none, Leaf(1))\n m := n\n n.leaf = Leaf(2)\n l := &n", "n"),
        (" mut n := Node(1, none, Leaf(1))\n m := n\n n.id = 2\n i32 i = n.id", "n"),
        // a field missing on one path
        (" mut n := Node(1, none, Leaf(1))\n m := n\n n.tail = none\n n.leaf = Leaf(2)\n if c { n.id = 2 }\n k := n", "n"),
        // a nested field missing
        (" mut s := Shape(Point(1, 2), Leaf(1))\n t := s\n s.pos.x = 3\n s.tag = Leaf(2)\n u := s", "s"),
        // moved again in the next round of a loop
        (" mut n := Node(1, none, Leaf(1))\n for i in 0..2 { m := n\n n.id = 2\n n.tail = none }", "n"),
    ] {
        assert_eq!(refill_errors(body), vec![error(name)], "{body}");
    }
}

#[test]
fn a_value_used_before_it_is_refilled_names_the_missing_fields() {
    let src = format!(
        "{REFILL}u0 f(u1 c) {{\n mut s := Shape(Point(1, 2), Leaf(1))\n t := s\n s.pos.x = 3\n u := s\n}}\nu8 main() {{ 0 }}"
    );
    let b = build(&src);
    assert_eq!(b.mir.diags.len(), 1, "{:?}", b.errors());
    let (labels, hints) = labels_of(&src, &b.mir.diags[0]);
    assert_eq!(labels, vec!["9: `s` is used here", "7: `s` is moved out here", "8: `s.pos.x` is assigned here"]);
    let hint = "assign `s` a whole new value (`s = Shape(..)`) before assigning its fields, or assign `pos.y`, `tag` too \
                before this use";
    assert_eq!(hints, vec![hint]);
    assert!(b.mir.diags[0].notes.iter().any(|n| n.ends_with("still missing (on some path): `pos.y`, `tag`")));
}

/// Assigning a whole value over a partly refilled one would lose the fields assigned so far: the error says so and
/// does not suggest the assignment it rejects.
#[test]
fn a_whole_value_over_a_partly_refilled_one_is_an_error() {
    let src = format!(
        "{REFILL}u0 f(u1 c) {{\n mut n := Node(1, none, Leaf(1))\n m := n\n n.leaf = Leaf(2)\n n = Node(2, none, Leaf(3))\n}}\n\
         u8 main() {{ 0 }}"
    );
    let b = build(&src);
    assert_eq!(b.errors(), vec!["`n` is overwritten before all of its fields are assigned again after the move"]);
    let (labels, hints) = labels_of(&src, &b.mir.diags[0]);
    assert_eq!(labels, vec!["9: `n` is overwritten here", "7: `n` is moved out here", "8: `n.leaf` is assigned here"]);
    let hint = "assign the whole value before writing its fields (remove the assignments above), or assign `id`, `tail` \
                instead of the whole value";
    assert_eq!(hints, vec![hint]);
}

#[test]
fn moving_a_field_partially_moves_the_struct() {
    let src = "@copy struct Point(i32 x, i32 y)\nstruct Pair(*Point a, *Point b)\nu0 consume(*Point p) { }\n";
    let ok = build(&format!("{src}u8 main() {{\n p := Pair(new Point(1, 2), new Point(3, 4))\n consume(p.a)\n consume(p.b)\n 0\n}}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let bad = build(&format!("{src}u8 main() {{\n p := Pair(new Point(1, 2), new Point(3, 4))\n consume(p.a)\n q := p\n 0\n}}"));
    assert_eq!(bad.errors(), vec!["use of partially moved value `p`"]);
}

#[test]
fn moving_out_of_an_optional_leaves_none() {
    let b = build(&format!("{POINT}u8 main() {{\n mut ?*Point o = some(new Point(1, 2))\n ?*Point a = o\n ?*Point b = o\n 0\n}}"));
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    assert!(b.pretty("main").contains("SetNone("));
}

/// The single error of `src`, with its notes.
#[track_caller]
fn single_error(src: &str) -> String {
    let b = build(src);
    let errors: Vec<String> = b.mir.diags.iter().map(|d| format!("{} [{}]", d.msg, d.notes.join("; "))).collect();
    assert_eq!(errors.len(), 1, "expected one error, got {errors:#?}");
    errors[0].clone()
}

const NODE: &str = "struct Node(i32 v, ?*Node next)\nstruct Holder(*Node n, ?*Node o)\n";

/// D14: nothing can be moved out of a place reached through an immutable link, not even an optional.
#[test]
fn moving_through_an_immutable_link_is_an_error() {
    let e = single_error(&format!("{NODE}u0 f(&?*Node s) {{ ?*Node t = *s }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("cannot move the value of the move type `?*Node` out of `*s`: it is reached through the immutable link `&?*Node`"), "{e}");
    let e = single_error(&format!("{NODE}u0 f(&Holder r) {{ x := r.n }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("out of `r.n`: it is reached through the immutable link `&Holder`"), "{e}");
    // also through an owner reached through the link (everything reached through an immutable link is frozen)
    let e = single_error(&format!("{NODE}u0 f(&Holder r) {{ x := r.n.next }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("out of `r.n.next`: it is reached through the immutable link `&Holder`"), "{e}");
}

/// Parts moved out of a value frozen by a read-only owner stay frozen; a value that stores mutable owners cannot be
/// moved out of it as a whole (its type cannot say that it is frozen), and nothing is moved out of a frozen value
/// reached through a link (taking an optional would change it).
#[test]
fn moving_out_of_frozen_values() {
    let pair = "struct Leaf(i32 v)\nstruct Pair(*mut Leaf a, ?*mut Leaf b)\n\
                struct Box(*Pair p)\n";
    let e = single_error(&format!("{pair}u0 f(*Pair p) {{ Pair q = *p }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("cannot move the value of the move type `Pair` out of `*p`: it is frozen by the read-only owner `*Pair` but stores mutable owners"), "{e}");
    assert!(e.contains("hint: take out its parts instead"), "{e}");
    let e = single_error(&format!("{pair}u0 f(&mut Box x) {{ ?*Leaf b = x.p.b }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("out of `x.p.b`: it is reached through a value frozen by the read-only owner `*Pair`"), "{e}");
    // the unique owner takes the frozen value apart: the parts come out frozen
    let ok = build(&format!(
        "{pair}u0 f(*Pair p) {{ a, b := *p }}\nu0 g(*Pair p) {{ *Leaf a = p.a\n ?*Leaf b = p.b }}\nu8 main() {{ 0 }}"
    ));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    // the freeze is deep through links: values storing mutable links are not copied out of a frozen place, and
    // nothing is taken out of a place reached through a `&mut` link of a frozen value
    let links = "struct Leaf(i32 v)\n@copy struct H(&mut i32 r)\n\
                 struct T(?*mut Leaf o)\nstruct L(&mut T t)\n";
    let e = single_error(&format!("{links}u0 f(&H h) {{ H c = *h }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("cannot copy the value of type `H` out of `*h`: it is frozen by the immutable link `&H` but stores mutable links"), "{e}");
    let e = single_error(&format!("{links}u0 f(*L l) {{ ?*Leaf o = l.t.o }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("out of `l.t.o`: it is reached through a value frozen by the read-only owner `*L`"), "{e}");
    // the link field itself is read as `&i32`
    let ok = build(&format!("{links}u0 f(&H h) {{ &i32 r = h.r }}\nu0 g(*H h) {{ r := h.r }}\nu8 main() {{ 0 }}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    // a value without owners is an ordinary value once it is moved out
    let ok = build(&format!("{pair}u0 f(*Leaf l) {{ mut Leaf m = *l\n m.v = 2 }}\nu8 main() {{ 0 }}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
}

/// Nothing that gives write access leaves a frozen value, whichever construct copies or links.
#[test]
fn write_access_does_not_leave_a_frozen_value() {
    let decls = "struct Leaf(i32 v)\n@copy struct Cell(&mut Leaf l)\n\
                 @copy enum Way(To(&mut Leaf l), Out)\n\
                 u0 put(Cell c) { c.l.v = 1 }\n\
                 u0 fill([]mut i32 s) { s[0] = 1 }\n";
    let program = |params: &str, body: &str| format!("{decls}u0 f({params}) {{ {body} }}\nu8 main() {{ 0 }}");
    let taken = [
        ("[]Cell s", "for c in s { c.l.v = 1 }"),
        ("&[Cell] s", "for c in s { c.l.v = 1 }"),
        ("&[Cell; 2] s", "for c in *s { put(c) }"),
        ("[]Cell s", "x := for c in s { c }"),
        ("[]Cell s", "put(s[0])"),
        ("[]Cell s", "x := some(s[0])"),
        ("[]Cell s", "x := [s[0], s[1]]"),
        ("[]Cell s", "x := new s[0]"),
        ("[]Cell s", "g := () => put(s[0])\n g()"),
        ("&Way w", "x := *w"),
        ("& &mut Leaf l", "discard replace(*l, Leaf(2))"),
        ("& &mut Leaf l", "mut x := Leaf(2)\n swap(*l, &mut x)"),
        ("& &mut Leaf l", "mut x := Leaf(2)\n swap(&mut x, *l)"),
        ("& &mut [i32; 2] a", "fill(*a)"),
        ("& &mut [i32; 2] a", "for &mut x in *a { *x = 1 }"),
        ("& []mut i32 s", "fill(s[0..1])"),
        ("& []mut i32 s", "for &mut x in *s { *x = 1 }"),
        ("& &mut Leaf l", "p := *l as #mut Leaf"),
        ("& []mut i32 s", "p := *s as #mut i32"),
    ];
    for (params, body) in taken {
        let errors = rejected(&program(params, body));
        assert!(errors.iter().any(|e| e.contains("frozen")), "{params}: {body}: {errors:?}");
    }
    let reads = [
        ("[]&mut Leaf s", "mut n := 0\n for l in s { n += l.v }"),
        ("&[&mut Leaf; 2] s", "mut n := 0\n for l in *s { n += l.v }"),
        ("[]Cell s", "mut n := 0\n for &c in s { n += c.l.v }"),
        ("& &mut [i32; 2] a", "mut n := 0\n for &x in *a { n += *x }"),
        ("& []mut i32 s", "[]i32 part = s[0..1]"),
        ("& &mut Leaf l", "p := *l as #Leaf"),
        // an inner lock for writing in a block that only reads
        ("&mut sync [Leaf] s", "lock s as frame v { lock v[0] as mut l { l.v = 1 } }"),
        ("&mut sync [[Leaf]] s", "lock s as frame v { lock v[0] as frame w { lock w[0] as mut l { l.v = 1 } } }"),
        ("[]mut Cell s", "for c in s { c.l.v = 1 }"),
        ("&mut Cell c", "put(*c)"),
    ];
    for (params, body) in reads {
        let errors = rejected(&program(params, body));
        assert!(errors.is_empty(), "{params}: {body}: {errors:?}");
    }
}

/// The same for a global that is neither `@tls` nor `sync`: all threads use it, so a mutable link stored in it is not
/// handed out.
#[test]
fn write_access_does_not_leave_a_shared_global() {
    let decls = "struct Leaf([i32; 2] a)\nstruct Web([&mut Leaf; 1] links, [[]mut i32; 1] parts, *mut Leaf owner)\n\
                 @copy struct Cell(&mut Leaf l)\nstruct Grid([Cell] cells, *mut Leaf owner)\n\
                 Web make() { owner := new Leaf([0, 0])\n [&mut Leaf; 1] links = [&mut *owner]\n\
                 [[]mut i32; 1] parts = [owner.a[..]]\n Web(links, parts, owner) }\nWeb web = make()\n\
                 Grid cells() { owner := new Leaf([0, 0])\n mut cs := new [Cell]\n cs.push(Cell(&mut *owner))\n\
                 Grid(cs, owner) }\nGrid grid = cells()\nu0 fill([]mut i32 s) { s[0] = 1 }\n";
    let program = |body: &str| format!("{decls}u8 main() {{ {body}\n 0 }}");
    let taken = [
        "for c in grid.cells { c.l.a[0] = 1 }",
        "x := for c in grid.cells { c }",
        "x := grid.cells[0]",
        "for x in &web.links { discard replace(*x, Leaf([1, 1])) }",
        "for x in &web.links { mut l := Leaf([1, 1])\n swap(*x, &mut l) }",
        "for x in &web.links { fill(x.a[..]) }",
        "for x in &web.parts { fill(*x) }",
        "for x in &web.parts { fill(x[0..1]) }",
        "for x in &web.parts { for &mut y in *x { *y = 1 } }",
    ];
    for body in taken {
        let errors = rejected(&program(body));
        assert!(errors.iter().any(|e| e.contains("frozen")), "{body}: {errors:?}");
    }
    let reads = [
        "mut n := 0\n for l in web.links { n += l.a[0] }",
        "mut n := 0\n for &c in grid.cells { n += c.l.a[0] }",
        "mut n := 0\n for &p in web.parts { for &y in *p { n += *y } }",
    ];
    for body in reads {
        let errors = rejected(&program(body));
        assert!(errors.is_empty(), "{body}: {errors:?}");
    }
}

/// The errors of the front end and of MIR construction for `src`.
fn rejected(src: &str) -> Vec<String> {
    let mut diags = Diags::default();
    let mut program = load_source(src, &mut diags);
    let mut typed = check_program(&program, &mut diags);
    let mut errors: Vec<String> = diags.errors().map(|d| d.msg.clone()).collect();
    if errors.is_empty() {
        errors.extend(mir_build::lift(&mut program, &mut typed).into_iter().map(|d| d.msg));
        errors.extend(mir_build::build(&program, &typed).diags.into_iter().map(|d| d.msg));
    }
    errors
}

/// D14: a non-optional value cannot be moved out through a link, not even a mutable one, and neither can a
/// non-optional field (since 0.0.6, Q35); optionals are taken (leaving `none`).
#[test]
fn moving_a_non_optional_value_through_a_link_is_an_error() {
    let e = single_error(&format!("{NODE}u0 f(&mut Holder r) {{ Holder h = *r }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("cannot move the value of the move type `Holder` out of `*r`: it is reached through a link"), "{e}");
    assert!(e.contains("replace(&mut place, new_value)"), "{e}");
    let field = build(&format!("{NODE}u0 f(&mut Holder r) {{ *Node n = r.n }}\nu8 main() {{ 0 }}"));
    let [d] = field.mir.diags.as_slice() else { panic!("expected one error, got {:#?}", field.mir.diags) };
    assert!(d.msg.contains("out of `r.n`: the field is reached through a link and is not optional"), "{}", d.msg);
    assert!(d.labels.iter().any(|l| l.msg == "`n` is declared here with type `*Node`; `?*Node` could be taken"));
    assert!(d.notes.iter().any(|n| n.starts_with("hint: declare the field optional (`?T`)")), "{:?}", d.notes);
    let ok = build(&format!("{NODE}u0 f(&mut ?*Node s, &mut Holder r) {{ ?*Node t = *s\n ?*Node u = r.o }}\nu8 main() {{ 0 }}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let f = ok.pretty("f");
    assert_eq!(f.matches("SetNone(").count(), 2, "{f}");
}

/// Elements are never moved out by indexing (unless they are optionals, which are taken); globals are never moved out.
#[test]
fn moving_out_by_indexing_or_of_a_global_is_an_error() {
    let e = single_error(&format!("{NODE}u8 main() {{ [*Node; 2] a = [new Node(1, none), new Node(2, none)]\n n := a[1]\n 0 }}"));
    assert!(e.contains("cannot move the value of the move type `*Node` out of `a[1]` by indexing"), "{e}");
    let ok = build(&format!("{NODE}u8 main() {{ mut [?*Node; 1] a = [some(new Node(1, none))]\n n := a[0]\n 0 }}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let e = single_error(&format!("{NODE}?*Node G = none\nu8 main() {{ n := G\n 0 }}"));
    assert!(e.contains("out of `G`: `G` is a global variable"), "{e}");
}

/// Linear types (D46): every implicit destruction site of a value whose destructor is not accessible is an error,
/// once per variable; consuming the value on every path is accepted.
#[test]
fn implicit_destruction_of_linear_values_is_an_error() {
    let msg = "value of linear type `Future[i32]` must be consumed: call `Future::join` or `Future::cancel`";
    let sites = [
        // scope exit, early return, overwrite, discarded temporary, inside an optional and an array
        "u8 main() { p := thread::spawn { 1 }\n 0 }",
        "u0 f(Future[i32] p) { return }\nu8 main() { 0 }",
        "u8 main() { mut p := thread::spawn { 1 }\n p = thread::spawn { 2 }\n i32 r = Future::join(p)\n 0 }",
        "u8 main() { discard thread::spawn { 1 }\n 0 }",
        "u8 main() { x := some(thread::spawn { 1 })\n 0 }",
        "u8 main() { x := [thread::spawn { 1 }, thread::spawn { 2 }]\n 0 }",
    ];
    for src in sites {
        let e = single_error(src);
        assert!(e.contains(msg), "{src}: {e}");
    }
    let e = single_error("u8 main() { p := thread::spawn { 1 }\n if true { i32 r = Future::join(p) }\n 0 }");
    assert!(e.contains("consumed on some paths only"), "{e}");
    let ok = build("u8 main() { p := thread::spawn { 1 }\n mut i32 r = 0\n if true { r = Future::join(p) } else { r = Future::join(p) }\n 0 }");
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
}

/// A linear value consumed on some paths only: the error labels the branch on which it escapes, with the hint to add
/// the missing `else`; in the type's own module removing `@linear` is offered too.
#[test]
fn linear_errors_label_the_branch_that_misses_the_value() {
    let src = "@linear struct L(i32 v)\nu0 f(u1 c) {\n l := L(1)\n if c {\n  l->drop()\n }\n}\nu8 main() { 0 }\n";
    let (labels, hints) = labels_and_hints(src);
    assert_eq!(labels, ["4: `l` is not consumed if this condition is false", "1: `L` is declared here"]);
    let remove = "consume `l` with `l->drop()`; or remove `@linear` from the declaration of `L` to destroy its values \
                  implicitly";
    assert_eq!(hints, ["add `else { l->drop() }` to consume `l` there too", remove]);
    // the `then` branch misses it, the `else` branch consumes it: no `else` to add
    let src = "@linear struct L(i32 v)\nu0 f(u1 c) {\n l := L(1)\n if c {\n } else {\n  l->drop()\n }\n}\nu8 main() { 0 }\n";
    let (labels, hints) = labels_and_hints(src);
    assert_eq!(labels[0], "4: `l` is not consumed if this condition is true");
    assert_eq!(hints, [remove]);
}

/// Reading a field of a linear value (in a condition, or into a local first) tracks the field on its own but leaves
/// the value intact: a branch that misses it is labelled like any other, also in a consuming loop and when the other
/// branch consumes the value by moving a field out. Consuming it on every path is accepted.
#[test]
fn linear_values_whose_fields_are_read_must_be_consumed_on_every_path() {
    let ty = "@linear struct L(i32 v, [u8] d)\n";
    let missing = [
        ("u0 f() {\n l := L(1, [])\n if l.v == 0 {\n  l->drop()\n }\n}", 4),
        ("u0 f(L l) {\n v := l.v\n if v == 0 {\n  l->drop()\n }\n}", 4),
        ("u0 f([L] ls) {\n for l in ls {\n  if l.v == 0 {\n   l->drop()\n  }\n }\n}", 4),
        ("u0 f(L l) {\n if l.v == 0 {\n  d := l.d\n  discard d\n }\n}", 3),
    ];
    for (f, line) in missing {
        let src = format!("{ty}{f}\nu8 main() {{ 0 }}\n");
        let (labels, hints) = labels_and_hints(&src);
        let branch = format!("{line}: `l` is not consumed if this condition is false");
        assert!(labels.contains(&branch) && labels.iter().any(|l| l == "1: `L` is declared here"), "{src}: {labels:?}");
        assert_eq!(hints[0], "add `else { l->drop() }` to consume `l` there too", "{src}");
    }
    let consumed = [
        "u0 f() {\n l := L(1, [])\n if l.v == 0 {\n  l->drop()\n } else {\n  l->drop()\n }\n}",
        "u0 f(L l) {\n v := l.v\n if v == 0 {\n  l->drop()\n  return\n }\n l->drop()\n}",
        "u0 f([L] ls) {\n for l in ls {\n  if l.v == 0 {\n   l->drop()\n  } else {\n   l->drop()\n  }\n }\n}",
        "u0 f(L l) {\n if l.v == 0 {\n  d := l.d\n  discard d\n } else {\n  l->drop()\n }\n}",
        // moved out field by field on different paths: never intact at the end
        "u0 f(L l, u1 c) {\n if c {\n  d := l.d\n  discard d\n } else {\n  v := l.v\n  d := l.d\n  discard d\n }\n}",
    ];
    for f in consumed {
        let b = build(&format!("{ty}{f}\nu8 main() {{ 0 }}\n"));
        assert!(b.errors().is_empty(), "{f}: {:?}", b.errors());
    }
}

/// The error for an instance of a generic linear type names the generic declaration where a fix changes it, and the
/// variable to consume.
#[test]
fn linear_instance_errors_name_the_declaration_and_the_variable() {
    let src = "struct P(i32 x)\n@linear enum Opt[T](Some(T v), Nothing)\nu8 main() {\n v := Opt::Some(P(1))\n 0\n}\n";
    let e = single_error(src);
    assert!(e.starts_with("value of linear type `Opt[P]` must be consumed: call `Opt::drop`"), "{e}");
    let (labels, hints) = labels_and_hints(src);
    assert_eq!(labels, ["2: `Opt` is declared here"]);
    let hint = "consume `v` with `v->drop()`; or remove `@linear` from the declaration of `Opt` to destroy its values \
                implicitly";
    assert_eq!(hints, [hint]);
}

/// In the module of a linear type, the error suggests its private consumers too, its explicit destructor included,
/// and labels their declarations (`tests/programs/linear_private_drop_other_module_forgotten.oof` uses the same type
/// from another module, where only the public `Token::spend` is suggested).
#[test]
fn linear_errors_suggest_the_private_consumers_in_the_own_module() {
    let src = "@linear\npub struct Token(i32 id)\nimpl Token {\n pub u0 spend(Self t) { t->burn() }\n \
               u0 burn(Self t) { Token::drop(t) }\n u0 drop(Self self) { }\n}\nu8 main() {\n t := Token(1)\n 0\n}\n";
    let e = single_error(src);
    let msg = "value of linear type `Token` must be consumed: call `Token::burn`, `Token::spend` or `Token::drop`";
    assert!(e.starts_with(msg), "{e}");
    let (labels, hints) = labels_and_hints(src);
    assert_eq!(
        labels,
        [
            "2: `Token` is declared here",
            "5: `Token::burn` consumes values of `Token`",
            "4: `Token::spend` consumes values of `Token`",
            "6: `Token::drop` consumes values of `Token`",
        ]
    );
    assert_eq!(hints, ["consume `t` with `t->burn()`; or mark the destructor of `Token` `@implicit`"]);
}

/// D117: the arm of a variant without payload unpacks a linear enum matched by value, so it is consumed on that path;
/// an arm that does not unpack (`_`) leaves it to be destroyed implicitly.
#[test]
fn empty_variant_arms_consume_linear_enums() {
    let opt = "struct P(i32 x)\n@linear enum Opt(Some(P v), Nothing)\n";
    let ok = build(&format!("{opt}u0 f(Opt o) {{ match o {{ Some(p) => {{}}, Nothing => {{}} }} }}\nu8 main() {{ 0 }}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let e = single_error(&format!("{opt}u0 f(Opt o) {{ match o {{ Some(p) => {{}}, _ => {{}} }} }}\nu8 main() {{ 0 }}"));
    assert!(e.contains("consumed on some paths only"), "{e}");
    // through a link nothing is consumed
    let ok = build(&format!("{opt}u0 f(&Opt o) {{ match o {{ Some(_) => {{}}, Nothing => {{}} }} }}\nu8 main() {{ 0 }}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
}

/// D117: an arm naming a variant with payload unpacks a linear enum matched by value whatever the types of its payload
/// fields, so it is consumed on that path even if every binding only copies (or there is none); its copied links are
/// destroyed with it. An arm that does not unpack (`_`), a match through a link, a pattern condition and a linear enum
/// with a written destructor (which unpacking would skip) leave it to be consumed otherwise; an affine enum whose
/// payload is only copied stays usable.
#[test]
fn copied_payload_arms_consume_linear_enums() {
    let tag = "struct N(i32 v)\n@linear enum Tag(A(i32 id, ?&N l), B(i32 x), C)\n";
    let main = "\nu8 main() { 0 }";
    let ok = build(&format!("{tag}i32 f(Tag t) {{ match t {{ Tag::A(id, _) => id, Tag::B(_) => 0, Tag::C => 1 }} }}{main}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    assert!(ok.pretty("f").contains("DestroyGroup(["), "{}", ok.pretty("f"));
    let e = single_error(&format!("{tag}i32 f(Tag t) {{ match t {{ Tag::A(id, _) => id, _ => 0 }} }}{main}"));
    assert!(e.contains("consumed on some paths only"), "{e}");
    let e = single_error(&format!("{tag}i32 f(Tag t) {{ match &t {{ Tag::A(id, _) => id, _ => 0 }} }}{main}"));
    assert!(e.contains("value of linear type `Tag` must be consumed") && !e.contains("some paths"), "{e}");
    let ok = build(&format!("{tag}i32 f(Tag t) {{ k := match &t {{ Tag::A(id, _) => id, _ => 0 }}\n t->drop()\n k }}{main}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let ok = build(&format!("{tag}i32 f(Tag t) {{ mut k := 0\n if Tag::A(id, _) = t {{ k = id }}\n t->drop()\n k }}{main}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let written = "@linear enum W(A(i32 id), B)\nimpl W {\n u0 drop(Self self) { }\n}\n";
    let e = single_error(&format!("{written}i32 f(W w) {{ match w {{ W::A(id) => id, W::B => 0 }} }}{main}"));
    assert!(e.contains("value of linear type `W` must be consumed"), "{e}");
    let affine = "enum Af(A(i32 id), B(i32 x))\nu0 g(&Af a) { }\n";
    let ok = build(&format!("{affine}i32 f(Af a) {{ k := match a {{ Af::A(id) => id, Af::B(x) => x }}\n g(&a)\n k }}{main}"));
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
}

/// Growable arrays of linear elements may be destroyed: their destruction is preceded by an emptiness obligation
/// (D100), which hybrid borrow checking proves or rejects.
/// Optionals whose payload a pattern took out (or that are `none` on the failing branch) hold no linear value.
#[test]
fn linear_elements_and_payloads_need_no_implicit_destruction() {
    let b = build("u8 main() { mut ps := new [Future[i32]]\n ps.push(thread::spawn { 1 })\n while some(p) = ps.pop() { i32 r = Future::join(p) }\n 0 }");
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    assert!(b.pretty("main").contains("EmptyObligation(_"), "{}", b.pretty("main"));
    let ok = build("?Future[i32] f() { none }\nu8 main() { o := f()\n if some(p) = o { i32 r = Future::join(p) }\n 0 }");
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
    let e = single_error("?Future[i32] f() { none }\nu8 main() { o := f()\n if false { if some(p) = o { Future::cancel(p) } }\n 0 }");
    assert!(e.contains("must be consumed"), "{e}");
}

/// A buffer literal is an empty buffer followed by one `push` (without relocation check) per element, evaluated
/// before the buffer is created.
#[test]
fn buffer_literal_pushes_its_elements() {
    snapshot(
        "u0 f(i32 a) { b := new [a, 2] }\nu8 main() { 0 }",
        "f",
        r#"
fn#0(_1: i32) -> u0 {
    let _0: u0;
    let _2: u0;
    let _3: [i32]; // b
    bb0: {
        StorageLive(_3);
        _3 = new_buffer;
        _2 = Push(copy _3, copy _1) -> bb1;
    }
    bb1: {
        _2 = Push(copy _3, const 2_i32) -> bb2;
    }
    bb2: {
        DestroyGroup([_3], check L0001);
        StorageDead(_3);
        StorageDead(_1);
        return;
    }
}
"#,
    );
}

/// A collecting `for` loop with a known count builds its array in place in a temporary (one element per iteration,
/// no bounds check) and moves it into the destination after the loop (D65).
#[test]
fn collecting_loop_builds_an_array_in_place() {
    snapshot(
        "u0 f() { a := for i in 0..2 { i * 3 } }\nu8 main() { 0 }",
        "f",
        r#"
fn#0() -> u0 {
    let _0: u0;
    let _1: u0;
    let _2: [i32; 2]; // a
    let _3: [i32; 2];
    let _4: usize;
    let _5: i32;
    let _6: i32;
    let _7: u1;
    let _8: i32; // i
    bb0: {
        StorageLive(_2);
        StorageLive(_3);
        StorageLive(_4);
        _4 = const 0_usize;
        StorageLive(_5);
        _5 = const 0_i32;
        StorageLive(_6);
        _6 = const 2_i32;
        goto bb1;
    }
    bb1: {
        StorageLive(_7);
        _7 = Lt(copy _5, copy _6);
        if copy _7 -> [true: bb4, false: bb3];
    }
    bb2: {
        _5 = Add(copy _5, const 1_i32);
        goto bb1;
    }
    bb3: {
        _2 = move _3;
        StorageDead(_7);
        StorageDead(_6);
        StorageDead(_5);
        StorageDead(_4);
        StorageDead(_3);
        StorageDead(_2);
        return;
    }
    bb4: {
        StorageLive(_8);
        _8 = copy _5;
        _3[_4] = Mul(copy _8, const 3_i32);
        _4 = Add(copy _4, const 1_usize);
        StorageDead(_8);
        goto bb2;
    }
}
"#,
    );
}

/// A filtering collecting loop pushes the payloads of the `some` values onto a new growable array, without
/// relocation checks: no link into the buffer under construction can exist (D65).
#[test]
fn filtering_loop_pushes_some_payloads() {
    snapshot(
        "u0 f(i32 n) { v := for i in 0..n { if i > 1 { i } } }\nu8 main() { 0 }",
        "f",
        r#"
fn#0(_1: i32) -> u0 {
    let _0: u0;
    let _2: u0;
    let _3: [i32]; // v
    let _4: i32;
    let _5: i32;
    let _6: u1;
    let _7: i32; // i
    let _8: ?i32;
    let _9: u1;
    let _10: i32;
    let _11: u1;
    bb0: {
        StorageLive(_3);
        _3 = new_buffer;
        StorageLive(_4);
        _4 = const 0_i32;
        StorageLive(_5);
        _5 = copy _1;
        goto bb1;
    }
    bb1: {
        StorageLive(_6);
        _6 = Lt(copy _4, copy _5);
        if copy _6 -> [true: bb4, false: bb3];
    }
    bb2: {
        _4 = Add(copy _4, const 1_i32);
        goto bb1;
    }
    bb3: {
        StorageDead(_6);
        StorageDead(_5);
        StorageDead(_4);
        DestroyGroup([_3], check L0001);
        StorageDead(_3);
        StorageDead(_1);
        return;
    }
    bb4: {
        StorageLive(_7);
        _7 = copy _4;
        StorageLive(_8);
        StorageLive(_9);
        _9 = Gt(copy _7, const 1_i32);
        if copy _9 -> [true: bb6, false: bb7];
    }
    bb5: {
        StorageDead(_10);
        StorageDead(_9);
        StorageLive(_11);
        _11 = is_some(_8);
        if copy _11 -> [true: bb8, false: bb9];
    }
    bb6: {
        StorageLive(_10);
        _10 = copy _7;
        _8 = some(move _10);
        goto bb5;
    }
    bb7: {
        _8 = const none;
        goto bb5;
    }
    bb8: {
        _2 = Push(copy _3, copy (_8 as some)) -> bb10;
    }
    bb9: {
        StorageDead(_11);
        StorageDead(_8);
        StorageDead(_7);
        goto bb2;
    }
    bb10: {
        goto bb9;
    }
}
"#,
    );
}

/// An explicit destructor's body destroys only the fields of `self`, which must not be linear themselves.
#[test]
fn explicit_destructors_destroy_the_fields_of_self() {
    let src = "@linear struct H(i32 fd, Future[i32] p)\nimpl H {\n u0 drop(Self self) { }\n}\n\
               u8 main() { H::drop(H(1, thread::spawn { 2 }))\n 0 }";
    assert!(single_error(src).contains("value of linear type `Future[i32]` must be consumed"));
    let ok = build("@linear struct H(i32 fd, Future[i32] p)\nimpl H {\n u0 drop(Self self) { i32 r = Future::join(self.p) }\n}\n\
                    u8 main() { H::drop(H(1, thread::spawn { 2 }))\n 0 }");
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
}

#[test]
fn failing_destroys_the_locals_like_return() {
    // the call's result goes into an unscoped `Fallible` temporary; on failure, the return place becomes a failure
    // with the same error and the scopes are exited (the owner `p` is destroyed with its lifetime check); on
    // success, the value is moved into the payload of the return place (`as some` prints any payload projection)
    snapshot(
        &format!(
            "{POINT}@copy enum E( BAD )\nu32 g(u32 x) !E {{\n if x == 0 {{ oof::BAD }}\n x\n}}\n\
             u32 f(u32 x) !E {{\n p := new Point(1, 2)\n g(x)!\n}}\nu8 main() {{ 0 }}"
        ),
        "f",
        r#"
fn#7(_1: u32) -> result(u32 !enum#4) {
    let _0: result(u32 !enum#4);
    let _2: u0;
    let _3: *struct#0; // p
    let _4: struct#0;
    let _5: result(u32 !enum#4);
    let _6: set(enum#4);
    bb0: {
        StorageLive(_3);
        StorageLive(_4);
        _4 = struct#0(const 1_i32, const 2_i32);
        _3 = new(move _4);
        StorageDead(_4);
        StorageLive(_5);
        _5 = fn#6(copy _1) -> bb1;
    }
    bb1: {
        StorageLive(_6);
        _6 = discriminant(_5);
        switch copy _6 -> [0: bb2, otherwise: bb3];
    }
    bb2: {
        (_0 as some) = move (_5 as some);
        StorageDead(_5);
        goto bb4;
    }
    bb3: {
        _0 = failure(copy _6, forward);
        StorageDead(_5);
        DestroyGroup([_3], check L0002);
        StorageDead(_3);
        StorageDead(_1);
        return;
    }
    bb4: {
        DestroyGroup([_3], check L0001);
        StorageDead(_3);
        StorageDead(_1);
        return;
    }
}
"#,
    );
}


const ITEM: &str = "struct Res(*i32 p)\nenum Item(Pair(Res, Res), Nothing)\n";

/// Moving a payload field out of an enum consumes the enum: it is moved into a temporary, the bindings take their
/// fields from there, and the payload fields not moved out are destroyed right away (book: `expr/match.md`).
#[test]
fn moving_a_payload_consumes_the_enum() {
    let b = build(&format!("{ITEM}u0 f(Item it) {{ match it {{ Item::Pair(a, _) => {{}}, Item::Nothing => {{}} }} }}\nu8 main() {{ 0 }}"));
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    let f = b.pretty("f");
    assert!(f.contains("= move _1;"), "the enum is moved as a whole:\n{f}");
    assert!(f.contains("= move (_") && f.contains(" as v0).0;"), "the binding takes the first field:\n{f}");
    assert!(f.contains("as v0).1"), "the second field is destroyed:\n{f}");
    let bad = build(&format!("{ITEM}u0 f(Item it) {{ if Item::Pair(a, _) = it {{ }}\n x := it }}\nu8 main() {{ 0 }}"));
    assert_eq!(bad.errors(), vec!["use of moved value `it`"]);
    // copies leave the enum intact
    let ok = build("@copy enum Pt(P(i32, i32))\nu0 f(Pt p) { if Pt::P(x, _) = p { }\n q := p }\nu8 main() { 0 }");
    assert!(ok.errors().is_empty(), "{:?}", ok.errors());
}

/// A copy of an enum holding links retains the links of the variant held: the retain names the whole value.
#[test]
fn copying_an_enum_with_links_retains_them() {
    let b = build("@copy struct N(i32 v)\n@copy enum R(One(&N), Nothing)\nu0 f(&N n) { r := R::One(n)\n s := r }\nu8 main() { 0 }");
    let f = b.body("f");
    let retains: Vec<String> = f
        .blocks
        .iter()
        .flat_map(|bb| &bb.statements)
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(op) if matches!(op.kind, mir::RtOpKind::Retain { .. }) => Some(format!("{:?}", op.kind)),
            _ => None,
        })
        .collect();
    assert_eq!(retains.len(), 2, "{retains:#?}");
    assert!(retains[0].contains("Downcast(0)"), "construction retains the payload field: {retains:?}");
    assert!(!retains[1].contains("Downcast"), "the copy retains the whole value: {retains:?}");
}

/// Moving a field out of the target of an owner leaves a *shell*: the remaining fields are destroyed, then only the
/// storage of the target is checked and freed (book: `ownership/copy-move.md`). Before the move, the target is
/// checked to have no links (`storage(..)` member, D13): a link into it could reach the moved-out field.
#[test]
fn moving_out_of_an_owner_target_frees_its_storage() {
    snapshot(
        "struct P(*i32 a, *i32 b)\n*i32 f(*P p) { p.a }\nu8 main() { 0 }",
        "f",
        r"
fn#3(_1: *struct#0) -> *i32 {
    let _0: *i32;
    let _2: u0;
    bb0: {
        rt o0001 set_parent(_1, none);
        DestroyGroup([storage((*_1))], check L0002);
        _0 = move (*_1).0;
        rt o0002 set_parent(_0, none);
        DestroyGroup([(*_1).1, shell(_1)], check L0001);
        StorageDead(_1);
        return;
    }
}",
    );
}

/// The bindings of a guarded arm refer to the scrutinee in place during the guard; they are moved only after it
/// has succeeded (book: `expr/match.md`, "Guards").
#[test]
fn guard_reads_bindings_in_place_and_moves_after_success() {
    snapshot(
        "@copy struct B(i32 v)\ni32 f(?*B o) { match o { some(b) if b.v > 0 => b.v, _ => 0 } }\nu8 main() { 0 }",
        "f",
        r"
fn#2(_1: ?*struct#0) -> i32 {
    let _0: i32;
    let _2: u0;
    let _3: u1;
    let _4: u1;
    let _5: *struct#0; // b
    let _6: *struct#0;
    bb0: {
        rt o0001 set_parent(_1, none);
        StorageLive(_3);
        _3 = is_some(_1);
        if copy _3 -> [true: bb3, false: bb2];
    }
    bb1: {
        StorageDead(_3);
        DestroyGroup([_1], check L0001);
        StorageDead(_1);
        return;
    }
    bb2: {
        _0 = const 0_i32;
        goto bb1;
    }
    bb3: {
        StorageLive(_4);
        _4 = Gt(copy (*(_1 as some)).0, const 0_i32);
        if copy _4 -> [true: bb4, false: bb5];
    }
    bb4: {
        StorageLive(_5);
        StorageLive(_6);
        _6 = move (_1 as some);
        SetNone(_1);
        _5 = move _6;
        _0 = copy (*_5).0;
        DestroyGroup([_5], check L0002);
        StorageDead(_6);
        StorageDead(_5);
        StorageDead(_4);
        goto bb1;
    }
    bb5: {
        StorageDead(_4);
        goto bb2;
    }
}",
    );
}

#[test]
fn bindings_cannot_be_moved_or_changed_in_a_guard() {
    let leaf = "@copy struct L(i32 v)\nu1 eat(*mut L l) { true }\nu0 bump(&mut L l) { }\n";
    let cases = [
        ("some(l) if eat(l) => {}", "cannot move out of the binding `l` in a guard"),
        ("some(mut l) if { l.v = 1; true } => {}", "cannot assign to a part of the binding `l` in a guard"),
        ("some(mut l) if { bump(&mut *l); true } => {}", "cannot link mutably to a part of the binding `l` in a guard"),
    ];
    for (arm, msg) in cases {
        let src = format!("{leaf}u0 f(?*mut L o) {{ match o {{ {arm}, _ => {{}} }} }}\nu8 main() {{ 0 }}");
        let e = single_error(&src);
        assert!(e.starts_with(msg), "{arm}: {e}");
    }
}

/// The drop flags of a parameter's paths start set: the parameter is initialized on entry.
#[test]
fn drop_flags_of_parameters_start_initialized() {
    let b = build("struct P(*i32 a, *i32 b)\nu0 f(*P p, u1 c) { if c { x := p.a } }\nu8 main() { 0 }");
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    let f = b.pretty("f");
    let entry = f.split("bb0: {").nth(1).and_then(|s| s.lines().nth(1)).unwrap_or_default();
    assert!(entry.ends_with("= const true;"), "the flag of `p.a` starts set:\n{f}");
    assert!(f.contains("shell(_1)"), "the storage of `*p` is freed as a shell:\n{f}");
}

const PAIR_WITH_DESTRUCTOR: &str =
    "struct P(*i32 a, *i32 b)\nimpl P {\n    @implicit pub u0 drop(Self self) { x := *self.b }\n}\n";

/// A partially moved struct with a destructor still runs it, told which fields are available; its remaining fields
/// are destroyed after it (book: `hbc/destruction.md`, "Partially moved objects").
#[test]
fn partially_moved_struct_runs_its_destructor() {
    let src = format!("{PAIR_WITH_DESTRUCTOR}*i32 f(P p) {{ p.a }}\nu8 main() {{ 0 }}");
    snapshot(
        &src,
        "f",
        r"
fn#5(_1: struct#0) -> *i32 {
    let _0: *i32;
    let _2: u0;
    bb0: {
        rt o0001 set_parent(_1, none);
        _0 = move _1.0;
        DestroyGroup([destructor(_1, [moved, avail]), _1.1], check L0001);
        StorageDead(_1);
        return;
    }
}",
    );
}

/// A field moved out on some paths only is available to the destructor if its drop flag is set.
#[test]
fn destructor_availability_follows_drop_flags() {
    let b = build(&format!("{PAIR_WITH_DESTRUCTOR}u0 g(P p, u1 c) {{ if c {{ x := p.a }} }}\nu8 main() {{ 0 }}"));
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    let g = b.pretty("g");
    let group = g.lines().find(|l| l.contains("destructor(_1")).unwrap_or_default();
    assert!(group.trim().starts_with("DestroyGroup([destructor(_1, [_6, avail])])"), "flag of `p.a`:\n{g}");
    assert!(g.contains("_6 = const false;"), "the flag is cleared by the move:\n{g}");
}

/// A struct assigned field by field is constructed when its last field is assigned: after a partial move its
/// destructor still runs, and a struct completed on some paths only runs it under its own drop flag, set by the
/// assignment that completes it.
#[test]
fn struct_built_field_by_field_runs_its_destructor() {
    let b = build(&format!(
        "{PAIR_WITH_DESTRUCTOR}u0 f() {{ mut P p\n p.a = new 1\n p.b = new 2\n x := p.a }}\n\
         u0 g(u1 c) {{ mut P p\n p.a = new 1\n if c {{ p.b = new 2 }} }}\nu8 main() {{ 0 }}"
    ));
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    let f = b.pretty("f");
    assert!(f.contains(", [moved, avail])"), "the destructor of `p` runs:\n{f}");
    let g = b.pretty("g");
    assert!(g.contains("DestroyGroup([destructor("), "the destructor of `p` runs under its flag:\n{g}");
    assert_eq!(g.matches("= const true;").count(), 2, "the flags of `p.b` and `p` are set:\n{g}");
}

/// The frame storage of a local with a header is checked at the end of its scope even if none of its remaining
/// parts needs destruction (book: `hbc/destruction.md`, "Partially moved objects").
#[test]
fn partially_moved_local_with_header_checks_its_storage() {
    let b = build("struct S(i32 a, *i32 b)\nu0 f() { s := S(1, new 2)\n r := &s.a\n x := s.b }\nu8 main() { 0 }");
    assert!(b.errors().is_empty(), "{:?}", b.errors());
    let f = b.pretty("f");
    let group = f.lines().find(|l| l.contains("storage(")).unwrap_or_default();
    assert!(group.contains("check L"), "the storage of `s` is checked:\n{f}");
}

/// A field that a destructor reads cannot be moved out of a value of the struct (the destructor also runs on partially
/// moved values); fields it does not read can.
#[test]
fn moving_a_field_the_destructor_reads_is_an_error() {
    let b = build(&format!("{PAIR_WITH_DESTRUCTOR}*i32 f(P p) {{ p.b }}\nu8 main() {{ 0 }}"));
    let [d] = b.mir.diags.as_slice() else { panic!("expected one error, got {:#?}", b.mir.diags) };
    assert_eq!(d.msg, "cannot move the field `b` out of a `P`: the destructor of `P` reads it");
    assert!(d.labels.iter().any(|l| l.msg == "the destructor reads `self.b` here"), "{:?}", d.labels);
    assert!(d.labels.iter().any(|l| l.msg == "`P.b` is declared here"), "{:?}", d.labels);
    assert!(d.notes.iter().any(|n| n.starts_with("hint: do not read `b` in the destructor")), "{:?}", d.notes);
    assert!(d.notes.contains(&"hint: or unpack the whole value instead, which skips the destructor: `a, b := p`".to_string()), "{:?}", d.notes);
    let ok = build(&format!("{PAIR_WITH_DESTRUCTOR}*i32 f(P p) {{ p.a }}\nu8 main() {{ 0 }}"));
    assert!(ok.mir.diags.is_empty(), "{:?}", ok.mir.diags);
}

/// The errors for moves out of the receiver of an `@implicit` destructor propose to unpack it entirely, which is
/// allowed.
#[test]
fn moves_out_of_a_destructor_receiver_propose_unpacking_it() {
    let src = |body: &str| format!("struct R(*i32 a, *i32 b)\nimpl R {{\n    @implicit pub u0 drop(Self self) {{ {body} }}\n}}\nu8 main() {{ 0 }}");
    for body in ["x := self.a", "r := self"] {
        let b = build(&src(body));
        let [d] = b.mir.diags.as_slice() else { panic!("expected one error for `{body}`, got {:#?}", b.mir.diags) };
        assert!(d.notes.contains(&"hint: or take the receiver apart entirely: `a, b := self`".to_string()), "{:?}", d.notes);
    }
    let ok = build(&src("a, b := self"));
    assert!(ok.mir.diags.is_empty(), "{:?}", ok.mir.diags);
}

/// Context lifting: how a context uses each local of the enclosing body (`docs/language-reference/src/concurrency.md`, "What a
/// context may use") decides how it is passed to the lifted function.
#[test]
fn context_captures_follow_the_uses() {
    use oof::datastructures::ir::hir::CaptureMode::{self, *};
    let b = build(
        "struct S(i32 x, *i32 o)\n\
         u8 main() {\n n := 1\n r := S(2, new 3)\n mut w := S(4, new 5)\n m := S(6, new 7)\n sync i64 c = 0\n\
          p := thread::spawn {\n  i32 a = n + r.x + *r.o\n  w.x = a\n  t := m\n  lock c as mut v { v += 1 }\n  t.x\n }\n\
          i32 res = Future::join(p)\n 0\n}",
    );
    let modes: Vec<Vec<CaptureMode>> = b.typed.contexts.values().cloned().collect();
    assert_eq!(modes, vec![vec![Copy, Read, Write, Move, Sync]]);
    let lifted = b.body("task#1");
    assert_eq!(lifted.arg_count, 5);
}

/// The errors of context lifting for `src`, which must type-check.
fn lift_contexts(src: &str) -> Vec<Diag> {
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let mut typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
    mir_build::lift(&mut program, &mut typed)
}

/// Structured contexts: a future whose context uses locals by link must be consumed in their scope; links cannot
/// be copied into a context.
#[test]
fn context_lifting_rejects_unstructured_uses() {
    let lift = lift_contexts;
    let msgs = |src: &str| lift(src).into_iter().map(|d| d.msg).collect::<Vec<_>>();
    let src = "@copy struct B(i32 v)\nu8 main() { mut Future[i32] p = thread::spawn { 0 }\n {\n b := B(1)\n \
               p = thread::spawn { &B l = &b\n l.v } }\n \
               i32 r = Future::join(p)\n 0 }";
    let (labels, hints) = labels_of(src, &lift(src)[0]);
    assert_eq!(labels, vec![
        "2: the future is stored in `p`, declared here",
        "4: `b` is declared here, in a scope that ends before the one of `p`",
    ]);
    assert!(hints[0].starts_with("consume its future with `Future::join`"), "{hints:?}");
    let lift = msgs;
    let errs = lift("@copy struct B(i32 v)\nFuture[i32] f() { b := B(1)\n thread::spawn { &B l = &b\n l.v } }\n\
                     u8 main() { i32 r = Future::join(f())\n 0 }");
    assert!(errs.iter().any(|e| e.contains("must be stored in a local variable or joined right away")), "{errs:?}");
    // D149: a function that joins its future parameter may be given the future, one that passes it on may not
    let errs = lift("@copy struct B(i32 v)\nu0 g(Future[i32] p) { i32 r = Future::join(p) }\n\
                     u8 main() { b := B(1)\n p := thread::spawn { &B l = &b\n l.v }\n g(p)\n 0 }");
    assert!(errs.is_empty(), "{errs:?}");
    let src = "@copy struct B(i32 v)\nFuture[i32] g(Future[i32] p) { p }\n\
               u8 main() { b := B(1)\n p := thread::spawn { &B l = &b\n l.v }\n i32 r = Future::join(g(p))\n 0 }";
    let errs = lift(src);
    assert!(errs.iter().any(|e| e.contains("can only be joined or cancelled, or passed to a function that joins it")));
    let (labels, _) = labels_of(src, &lift_contexts(src)[0]);
    assert!(labels.contains(&"2: `g` does not only join or cancel `p`".to_string()), "{labels:?}");
    // copies and moves only: the future may go anywhere
    let errs = lift("@copy struct B(i32 v)\nFuture[i32] f() { b := B(1)\n thread::spawn { c := b\n c.v } }\n\
                     u8 main() { i32 r = Future::join(f())\n 0 }");
    assert!(errs.is_empty(), "{errs:?}");
    let errs = lift("u8 main() { x := 1\n &i32 l = &x\n p := thread::spawn { *l }\n i32 r = Future::join(p)\n 0 }");
    assert!(errs.iter().any(|e| e.contains("cannot use a copy of the link `l`")), "{errs:?}");
}

/// The context blocks of a body are lifted in source order and numbered by it, also around blocks that cannot be
/// lifted; a body whose last block is lifted keeps only the expressions it still reaches.
#[test]
fn context_lifting_numbers_blocks_around_errors() {
    let src = "u8 main() {\n mut n := 1\n a := thread::spawn { 1 }\n b := thread::spawn { n += 1\n n }\n \
               c := thread::spawn { 2 }\n d := thread::spawn { n += 2\n n }\n e := thread::spawn { 3 }\n \
               i32 r = Future::join(a) + Future::join(c) + Future::join(e)\n 0\n}";
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let mut typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
    let errs = mir_build::lift(&mut program, &mut typed);
    let written: Vec<&str> = errs.iter().map(|e| src[e.span.lo..e.span.hi].trim()).collect();
    assert_eq!(written, ["n", "n"], "{errs:?}");
    let mut lifted: Vec<&str> = typed.contexts.keys().map(|d| program.def(*d).name.as_str()).collect();
    lifted.sort();
    assert_eq!(lifted, ["task#1", "task#3", "task#5"]);
    let main = typed.bodies.iter().find(|(d, _)| program.def(**d).name == "main").map(|(_, b)| b).expect("main");
    assert_eq!(main.exprs.len(), main.extract(main.value).exprs.len(), "unreached expressions are left in `main`");
}

/// A lifted task or lambda keeps only the locals it names: its parameters and the locals declared inside, in the
/// order of the enclosing body.
#[test]
fn lifted_bodies_keep_only_their_locals() {
    let src = "u8 main() {\n a := 1\n mut b := 2\n c := 3\n p := thread::spawn { x := c + 1\n x }\n \
               f := (i32 y) => { z := y\n z }\n i32 r = Future::join(p) + f(a) + b\n 0\n}";
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let mut typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
    assert!(mir_build::lift(&mut program, &mut typed).is_empty());
    let locals = |name: &str| -> Vec<String> {
        let (_, body) = typed.bodies.iter().find(|(d, _)| program.def(**d).name == name).expect(name);
        body.locals.iter().map(|l| l.name.clone()).collect()
    };
    assert_eq!(locals("task#1"), ["c", "x"]);
    assert_eq!(locals("lambda#1"), ["y", "z"]);
}

/// D95: a task captures the copy values it reads in place (printed, fields read, receivers) by value, so its
/// future may leave the scope; writing such a copy is an error. Move types are still moved, and explicit links
/// keep the structured rule (see `context_lifting_rejects_unstructured_uses`).
#[test]
fn contexts_capture_copy_values_by_value() {
    use oof::datastructures::ir::hir::CaptureMode::*;
    let b = build(
        "use std.io\n@copy struct B(i32 v)\nimpl B { i32 .get() { this.v } }\n@affine struct M(i32 x)\n\
         Future[i32] worker(u8 id) {\n b := B(2)\n m := M(3)\n \
         thread::spawn {\n  io::print(f\"{id}\")\n  n := m\n  b.get() + n.x\n }\n}\n\
         u8 main() { i32 r = Future::join(worker(1))\n 0 }",
    );
    let modes: Vec<_> = b.typed.contexts.values().cloned().collect();
    assert_eq!(modes, vec![vec![Copy, Copy, Move]], "`id` (printed) and `b` (a receiver) are copied, `m` is moved");
    // a write in place to a copied value is an error; through an explicit mutable link it is a capture by link
    let src = "u8 main() {\n mut n := 1\n p := thread::spawn {\n  n += 1\n  n\n }\n i32 r = Future::join(p)\n 0\n}";
    let errs = lift_contexts(src);
    let msg = "`n` is a copy captured by the task: writes inside the task would not be seen outside";
    assert_eq!(errs[0].msg, msg);
    let (labels, hints) = labels_of(src, &errs[0]);
    assert_eq!(labels, vec!["2: `n` is declared here; the task gets its own copy when it starts"]);
    assert_eq!(src[errs[0].span.lo..errs[0].span.hi].trim(), "n");
    assert!(hints[0].starts_with("to change the value only inside the task"), "{hints:?}");
    let errs = lift_contexts(
        "u8 main() {\n mut n := 1\n p := thread::spawn {\n  &mut i32 l = &mut n\n  n += 1\n  *l\n }\n \
         i32 r = Future::join(p)\n 0\n}",
    );
    assert!(errs.is_empty(), "{errs:?}");
}

/// D103: the `@tls` globals are initialized after the shared ones, on every thread when it starts. A shared
/// initializer cannot read them; a context started by an initializer can (its thread initializes its own).
#[test]
fn initializers_read_tls_globals_only_on_their_threads() {
    let src = "@tls mut u32 factor = 3\nu32 scaled(u32 x) { x * factor }\nu32 total = scaled(5)\nu8 main() { 0 }";
    let errs = lift_contexts(src);
    let msg = "the initializer of `total` reads the `@tls` global `factor`, which is initialized after it";
    assert_eq!(errs[0].msg, msg);
    let (labels, hints) = labels_of(src, &errs[0]);
    assert_eq!(
        labels,
        vec![
            "3: `total` is initialized 1st among the run-time initializers",
            "1: `factor` is initialized on every thread when the thread starts",
            "2: `factor` is read here, in `scaled`",
        ]
    );
    assert!(hints[0].starts_with("read `factor` in `main`"), "{hints:?}");
    // a context's thread has its own, initialized instance; a `@tls` initializer reads the `@tls` globals before it
    let ok = "@tls mut u32 factor = 3\n@tls mut u32 twice = factor * 2\n\
              u32 scaled() { x := thread::spawn { factor }->join()\n x }\nu32 total = scaled()\nu8 main() { 0 }";
    assert!(lift_contexts(ok).is_empty());
    let later = "@tls mut u32 twice = factor * 2\n@tls mut u32 factor = f()\nu32 f() { 3 }\nu8 main() { 0 }";
    let errs = lift_contexts(later);
    assert_eq!(errs[0].msg, "the initializer of `twice` reads `factor`, which is initialized after it");
}

/// D103: a context started by a `@tls` initializer would run the initializer again on its own thread.
#[test]
fn tls_initializers_cannot_start_contexts() {
    let src = "u32 fresh() {\n id := thread::spawn { 7u32 }->join()\n id\n}\n@tls mut u32 worker = fresh()\nu8 main() { 0 }";
    let errs = lift_contexts(src);
    assert_eq!(errs[0].msg, "the initializer of the `@tls` global `worker` spawns a thread");
    let (labels, hints) = labels_of(src, &errs[0]);
    assert_eq!(
        labels,
        vec![
            "5: `worker` is initialized on every thread when the thread starts",
            "2: the thread is spawned here, in `fresh`",
        ]
    );
    assert!(hints[0].starts_with("spawn the thread in `main`"), "{hints:?}");
    // shared initializers may start contexts; the context cannot read the global being initialized
    let src = "[u32] build() {\n n := thread::spawn { table.len }->join()\n new [n as u32]\n}\n[u32] table = build()\n\
               u8 main() { 0 }";
    let errs = lift_contexts(src);
    assert_eq!(errs[0].msg, "the initializer of `table` reads `table` itself before it is initialized");
    assert!(errs[0].notes.iter().any(|n| n.contains("made by a task")), "{:?}", errs[0].notes);
}

/// D124: the binding of a `lock` block is not a link that ends at its last use: it lives, with the held view, until
/// the end of the block.
#[test]
fn lock_binding_lives_until_the_end_of_the_block() {
    let b = build("u8 main() {\n mut x := 1\n lock x as mut v {\n v += 1\n i32 y = 2\n }\n 0\n}");
    let f = b.pretty("main");
    let view_ends = f.find("exit_view(_2").expect("the view ends");
    let binding_ends = f.find("DestroyGroup([_3])").expect("the binding ends");
    assert!(view_ends < binding_ends && f.find("_4 = const 2_i32").unwrap() < binding_ends, "{f}");
}

/// Like [`build`], with monomorphization: the bodies of generic instances.
fn build_monomorphized(src: &str) -> Built {
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "front end errors: {errors:#?}");
    let (mut typed, mono_errors) = oof::passes::monomorphization::run(&mut program, typed, Default::default());
    assert!(mono_errors.is_empty(), "monomorphization errors: {mono_errors:#?}");
    let lift_errors = mir_build::lift(&mut program, &mut typed);
    assert!(lift_errors.is_empty(), "context lifting errors: {lift_errors:#?}");
    let mir = mir_build::build(&program, &typed);
    Built { program, typed, mir }
}

/// A numeric marker bound costs nothing: the instance of a generic body is the MIR of the same body written for the
/// concrete type, with the same (checked) arithmetic, comparisons and conversions.
#[test]
fn marker_bounded_instances_are_the_concrete_code() {
    let b = build_monomorphized(
        "use cix.num::{int}\n\
         T f[T: int](T a, T b) { if a < b { (a + b * 3) % b } else { (a - 1) & b as T } }\n\
         u8 g(u8 a, u8 b) { if a < b { (a + b * 3) % b } else { (a - 1) & b as u8 } }\n\
         u8 main() { f(1u8, 2u8) + g(1, 2) }",
    );
    // the bodies without the header line, which names the function
    let body = |name: &str| b.pretty(name).split_once('\n').map(|(_, rest)| rest.to_string()).unwrap_or_default();
    assert_eq!(body("f[u8]"), body("g"));
}

/// The number of access checks (`A`) in the body of `name`.
fn access_checks(b: &Built, name: &str) -> usize {
    let statements = b.body(name).blocks.iter().flat_map(|bb| &bb.statements);
    let check = |st: &&mir::Statement| matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, mir::RtOpKind::CheckAccess { .. }));
    statements.filter(check).count()
}

/// The target of a link may lie inside a root of any type that stores it inline: the read and the write of
/// `*x += 1` through a `&mut i64` are checked once a `lock` block or a task holds a view on a struct with an `i64`
/// field (the link may have been taken before the view), and not without such a view.
#[test]
fn a_link_into_a_viewed_struct_is_checked() {
    let bump = "struct U(i64 n, i64 m)\nu0 bump(&mut i64 x) { *x += 1 }\n";
    let locked = build(&format!("{bump}u8 main() {{ mut u := U(0, 0)\n l := &mut u.n\n lock u as v {{ bump(l) }}\n 0 }}"));
    assert_eq!(access_checks(&locked, "bump"), 2);
    let read = format!("{bump}i64 get(&U u) {{ u.n }}\n");
    let task = build(&format!("{read}u8 main() {{ mut u := U(0, 0)\n t := thread::spawn get(&u)\n n := Future::join(t)\n n as u8 }}"));
    assert_eq!(access_checks(&task, "bump"), 2);
    let none = build(&format!("{bump}u8 main() {{ mut u := U(0, 0)\n bump(&mut u.n)\n 0 }}"));
    assert_eq!(access_checks(&none, "bump"), 0);
}

/// A view is held on the root of its place: after `lock u.a`, a write through a `&mut T` to the whole struct is
/// checked, and so is one through a link to any value that may store the root (`&mut W` with a `T` field) when the
/// place is reached through a link; a view on an element of a growable array is held on its buffer.
#[test]
fn a_link_to_the_root_of_a_viewed_place_is_checked() {
    let types = "struct A(i64 x)\nstruct T(A a, i64 b)\nstruct W(T t, i64 c)\n";
    let whole = build(&format!("{types}u0 h(&mut T t) {{ t.b = 1 }}\nu8 main() {{ mut u := T(A(1), 2)\n lock u.a as x {{ h(&mut u) }}\n 0 }}"));
    assert_eq!(access_checks(&whole, "h"), 1);
    let outer = "u0 h(&mut W w) { w.c = 1 }\nu0 f(&mut T p) { lock p.a as x { } }\n";
    let outer = build(&format!("{types}{outer}u8 main() {{ mut w := W(T(A(1), 2), 3)\n f(&mut w.t)\n h(&mut w)\n 0 }}"));
    assert_eq!(access_checks(&outer, "h"), 1);
    let buffer = "u0 h(&mut [A] a) { a[0] = A(9) }\nu8 main() { mut [A] v = [A(1)]\n lock v[0] as x { }\n h(&mut v)\n 0 }";
    assert!(access_checks(&build(&format!("{types}{buffer}")), "h") > 0);
}

/// Shared-mutable storage is accessed only under its lock, so locking it registers no view: locking a `sync i64`
/// makes no access to other `i64` values checked, and neither do inner locks under a frame (a read lock whose inner
/// locks write). Inner locks that only read register views on the places they lock.
#[test]
fn types_only_locked_as_sync_storage_are_not_checked() {
    let global = "sync i64 G = 0\nu0 bump(&mut i64 x) { *x += 1 }\n";
    let b = build(&format!("{global}u8 main() {{ mut i64 a = 0\n bump(&mut a)\n lock G as mut g {{ bump(&mut g) }}\n 0 }}"));
    assert_eq!(access_checks(&b, "bump"), 0);
    let world = "struct S(u64 hits)\nstruct W([S] ps)\nsync W w = W([S(0)])\nu64 get(&S s) { s.hits }\n";
    let frame = build(&format!("{world}u8 main() {{ lock w as frame r {{ lock r.ps[0] as mut p {{ p.hits = get(&p) }} }}\n 0 }}"));
    assert_eq!(access_checks(&frame, "get"), 0);
    let read = build(&format!("{world}u8 main() {{ mut u64 n = 0\n lock w as r {{ lock r.ps[0] as p {{ n = get(&p) }} }}\n 0 }}"));
    assert_eq!(access_checks(&read, "get"), 1);
}

/// A value that a pattern or a statement unpacks is not destroyed once more after its parts have been moved out: that
/// would release the links in them twice.
#[test]
fn unpacked_values_are_not_destroyed_as_a_whole() {
    let types = "@affine struct K(&i64 l)\nstruct Two(K k, K j)\nenum E(One(K k), Both(K k, &i64 l), No)\n";
    let b = build(&format!(
        "{types}i64 matched(E e) {{ match e {{ E::One(k) => *k.l, E::Both(k, _) => *k.l, _ => 0 }} }}\n\
         i64 stated(Two two) {{ k, j := two\n *k.l + *j.l }}\n\
         i64 looped([K; 2] ks) {{ mut i64 s = 0\n for k in ks {{ s += *k.l }}\n s }}\n\
         u8 main() {{ 0 }}"
    ));
    for name in ["matched", "stated", "looped"] {
        let body = b.body(name);
        assert!(!body.unpacked.is_empty(), "{name}");
        let destroyed = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::DestroyGroup { places, .. } => Some(places),
            _ => None,
        });
        let whole: Vec<_> = destroyed.flatten().filter_map(|p| p.whole_local()).collect();
        assert!(body.unpacked.iter().all(|t| !whole.contains(t)), "{}", b.pretty(name));
    }
}

/// Parts of an optional's payload are moved out of a temporary that holds the whole payload: no move leaves the payload
/// itself, except for the one that takes it, and the optional is `none` once, however many parts move. (Tuples are
/// structs after monomorphization.)
#[test]
fn a_part_of_a_payload_is_moved_out_of_a_temporary() {
    let b = build_monomorphized(
        "struct Two(*i64 a, *i64 b)\n\
         i64 field(?Two o) { a := (o?!).a\n *a }\n\
         i64 pattern(?(*i64, *i64) o) { if some((a, b)) = o { *a + *b } else { 0 } }\n\
         i64 of_owned(?*Two o) { b := (*o?!).b\n *b }\n\
         i64 copied(?(*i64, i64) o) { if some((_, n)) = o { n } else { 0 } }\n\
         u8 main() { 0 }",
    );
    for (name, taken) in [("field", 1), ("pattern", 1), ("of_owned", 1), ("copied", 0)] {
        let statements: Vec<&StatementKind> =
            b.body(name).blocks.iter().flat_map(|bb| &bb.statements).map(|st| &st.kind).collect();
        let emptied = statements.iter().filter(|k| matches!(k, StatementKind::SetNone(_))).count();
        assert_eq!(emptied, taken, "{}", b.pretty(name));
        let moved_whole = statements.iter().all(|k| match k {
            StatementKind::Assign(_, mir::Rvalue::Use(mir::Operand::Move(p))) => {
                let payload = p.projection.iter().position(|x| *x == mir::Projection::Payload);
                payload.is_none_or(|i| i + 1 == p.projection.len())
            }
            _ => true,
        });
        assert!(moved_whole, "{}", b.pretty(name));
    }
}

/// A `lock` block releases the storage that it acquired: if the way there may change in the block, it locks the target
/// through a link of its own. The link in an immutable variable needs none.
#[test]
fn a_lock_block_releases_what_it_acquired() {
    let locked = |b: &Built, name: &str| -> (mir::Place, mir::Place) {
        let statements: Vec<&StatementKind> =
            b.body(name).blocks.iter().flat_map(|bb| &bb.statements).map(|st| &st.kind).collect();
        let acquired = statements.iter().find_map(|k| match k {
            StatementKind::Rt(op) if let mir::RtOpKind::AcquireLocks { targets } = &op.kind => Some(targets[0].0.clone()),
            _ => None,
        });
        let released = statements.iter().find_map(|k| match k {
            StatementKind::ReleaseLocks { targets } => Some(targets[0].0.clone()),
            _ => None,
        });
        (acquired.expect("an acquisition"), released.expect("a release"))
    };
    let b = build(
        "u0 changed(&mut sync i64 a, &mut sync i64 b) { mut l := a\n lock l as mut v { v = 1\n l = b } }\n\
         u0 fixed(&mut sync i64 a) { lock a as mut v { v = 1 } }\n\
         u8 main() { sync i64 x = 0\n sync i64 y = 0\n changed(&mut x, &mut y)\n fixed(&mut x)\n 0 }",
    );
    for (name, own_link) in [("changed", true), ("fixed", false)] {
        let (acquired, released) = locked(&b, name);
        assert_eq!(acquired, released, "{name}");
        assert_eq!(b.body(name).lock_links.contains_key(&acquired.local), own_link, "{name}");
    }
}

/// The elements of a growable array are a root of their own: after `lock h.v[0]`, a write to `h.v[0]` through a
/// `&mut H` is checked, and so is one through a slice; a view through a slice may be held on any buffer of its
/// element type.
#[test]
fn a_view_on_buffer_elements_checks_writes_into_buffers() {
    let types = "struct A(i64 x)\nstruct H([A] v, i64 b)\n";
    let field = "u0 w(&mut H h) { h.v[0] = A(9) }\nu8 main() { mut H h = H([A(1)], 2)\n lock h.v[0] as x { }\n w(&mut h)\n 0 }";
    assert_eq!(access_checks(&build(&format!("{types}{field}")), "w"), 1);
    let slice = "u0 w(&mut [A] a) { a[0] = A(9) }\nu0 f([]mut A s) { lock s[0] as x { } }\n";
    let slice = build(&format!("{types}{slice}u8 main() {{ mut [A] v = [A(1)]\n f(v[..])\n w(&mut v)\n 0 }}"));
    assert!(access_checks(&slice, "w") > 0);
}

/// Building a collecting loop does not trust the type checker's count: if the loop is not seen to fill its array
/// (here because its bound was changed after the check), every write and the end of the loop are checked.
#[test]
fn collecting_loops_check_a_count_that_does_not_hold() {
    let src = "u8 main() { a := for i in 0..3 => i\n 0 }";
    let bounds_checks = |b: &Built| b.pretty("main").matches("check_bounds(").count();
    assert_eq!(bounds_checks(&build(src)), 0);
    for bound in [2, 4] {
        let changed = build_changed(src, |program, typed| {
            let (_, main) = typed.bodies.iter_mut().find(|(d, _)| program.def(**d).name == "main").expect("main");
            let hi = main.exprs.iter_mut().find(|e| matches!(e.kind, ExprKind::Lit(Lit::Int(3)))).expect("the bound");
            hi.kind = ExprKind::Lit(Lit::Int(bound));
        });
        assert_eq!(bounds_checks(&changed), 2, "{}", changed.pretty("main"));
    }
}

#[test]
fn a_caught_error_is_held_only_if_a_destructor_must_run() {
    let caught = |methods: &str| {
        let b = build(&format!(
            "enum Lamp(On, Off)\n{methods}\nu8 one() !Lamp {{ oof Lamp::On }}\nu0 caught() {{ discard one() catch 0 }}\nu8 main() {{ 0 }}"
        ));
        let body = b.body("caught");
        let lamps = body.locals.iter().filter(|l| {
            matches!(b.typed.types.kind(l.ty), TyKind::Enum { def, .. } if b.program.def(*def).name == "Lamp")
        });
        (lamps.count() > 0, b.pretty("caught").matches("DestroyGroup").count())
    };
    assert_eq!(caught(""), (false, 0));
    assert_eq!(caught("impl Lamp { @implicit pub u0 drop(Self self) {} }"), (true, 1));
}
