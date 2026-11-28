//! Emptiness checks (`E`) of growable arrays of linear elements.

use super::*;

const SPAWN: &str = "mut ps := new [Promise[i32]]\n for i in 0..3 { ps.push(context { 1 }) }\n";

#[test]
fn emptiness_of_a_new_array_is_proven() {
    let o = run("u8 main() { ps := new [Promise[i32]]\n 0 }");
    assert!(o.all_proven("main", RtKind::EmptinessCheck));
}

#[test]
fn emptiness_after_popping_until_none_is_proven() {
    let o = run(&format!("u8 main() {{ {SPAWN} while some(p) = ps.pop() {{ i32 r = Promise::join(p) }}\n 0 }}"));
    assert!(o.all_proven("main", RtKind::EmptinessCheck));
}

#[test]
fn emptiness_after_a_consuming_loop_is_proven() {
    let o = run(&format!("u8 main() {{ {SPAWN} for p in ps {{ i32 r = p->join() }}\n 0 }}"));
    assert!(o.all_proven("main", RtKind::EmptinessCheck));
}

#[test]
fn emptiness_after_a_loop_while_the_length_is_not_zero_is_proven() {
    let pop = "if some(p) = ps.pop() { i32 r = p->join() }";
    for cond in ["ps.len > 0", "0 < ps.len", "ps.len != 0"] {
        let o = run(&format!("u8 main() {{ {SPAWN} while {cond} {{ {pop} }}\n 0 }}"));
        assert!(o.all_proven("main", RtKind::EmptinessCheck), "{cond}");
    }
    let o = run(&format!(
        "u8 main() {{ {SPAWN} if ps.len == 0 {{ return 1 }}\n while some(p) = ps.pop() {{ i32 r = p->join() }}\n 0 }}"
    ));
    assert!(o.all_proven("main", RtKind::EmptinessCheck));
}

#[test]
fn emptiness_after_some_pops_stays() {
    let o = run(&format!("u8 main() {{ {SPAWN} if some(p) = ps.pop() {{ i32 r = Promise::join(p) }}\n 0 }}"));
    assert_eq!(o.reasons("main", RtKind::EmptinessCheck), vec![ReasonKind::RemainingElements]);
}

#[test]
fn emptiness_of_a_linked_array_stays() {
    // the callee may push through the link
    let src = format!(
        "u0 more(&mut [Promise[i32]] ps) {{ ps.push(context {{ 2 }}) }}\n\
         u8 main() {{ {SPAWN} while some(p) = ps.pop() {{ i32 r = Promise::join(p) }}\n more(&mut ps)\n \
         while some(p) = ps.pop() {{ i32 r = Promise::join(p) }}\n 0 }}"
    );
    let o = run(&src);
    assert_eq!(o.reasons("main", RtKind::EmptinessCheck), vec![ReasonKind::RemainingElements]);
}

#[test]
fn emptiness_right_after_push_is_refuted() {
    let src = "u8 main() { mut ps := new [Promise[i32]]\n ps.push(context { 1 })\n 0\n}";
    let o = run(src);
    assert!(o.verdicts("main", RtKind::EmptinessCheck).iter().all(|v| matches!(v, Verdict::Refuted(_))));
    assert_eq!(o.hbc.diags.len(), 1);
    let d = &o.hbc.diags[0];
    assert_eq!(d.labels_by_line(src), vec![
        "1: `ps` is declared here",
        "2: an element is added to `ps` here",
        "4: `ps` is destroyed here, at the end of its scope",
    ]);
    assert_eq!(d.hints(), vec!["consume the elements first, e.g. `while some(x) = a.pop() { .. }`"]);
}
