//! Indexing of user types (D-2026-12-21h): `x[k]` is a call of `index` (`index_mut`) returning a link, analysed
//! like any method that returns a link into its receiver; built-in indexes keep their own analysis.

use super::*;

/// A stack that grows and is indexed through both traits.
const STACK: &str = "struct Stack([u32] items)\n\
    impl Stack { u0 mut.push(u32 x) { this.items.push(x) } }\n\
    impl Index[usize, u32] for Stack { &u32 .index(usize i) { &this.items[i] } }\n\
    impl IndexMut[usize, u32] for Stack { &mut u32 mut.index_mut(usize i) { &mut this.items[i] } }\n";

#[test]
fn a_held_element_link_keeps_the_relocation_check_of_growth() {
    let sugar = run(&format!(
        "{STACK}u32 f() {{ mut s := Stack([1])\n r := &s[0]\n s.push(2)\n *r }}\nu8 main() {{ discard f()\n 0 }}"
    ));
    let explicit = run(&format!(
        "{STACK}u32 f() {{ mut s := Stack([1])\n r := s.index(0)\n s.push(2)\n *r }}\nu8 main() {{ discard f()\n 0 }}"
    ));
    // the same check for the same reason, with the same sites: `&s[0]` is the link `index` returns, not a second
    // link to its target
    for o in [&sugar, &explicit] {
        assert!(!o.all_proven("push", RtKind::RelocationCheck));
    }
    let reasons = |o: &Out| o.reasons("push", RtKind::RelocationCheck);
    assert_eq!(reasons(&sugar), reasons(&explicit));
    assert_eq!(reasons(&sugar), vec![ReasonKind::HeapTarget]);
    let origins = |o: &Out| -> Vec<usize> {
        o.verdicts("push", RtKind::RelocationCheck)
            .into_iter()
            .flat_map(|v| match v {
                Verdict::Residual(r) => r.into_iter().map(|r| r.origins.len()).collect(),
                _ => vec![],
            })
            .collect()
    };
    assert_eq!(origins(&sugar), origins(&explicit));
}

#[test]
fn element_reads_and_writes_without_held_links_need_no_lifetime_checks() {
    let o = run(&format!(
        "{STACK}u32 f() {{ mut s := Stack([1])\n s[0] += 1\n s.push(s[0])\n s[1] = 3\n s[0] + s[1] }}\n\
         u8 main() {{ discard f()\n 0 }}"
    ));
    let lifetime = [RtKind::LifetimeCheck, RtKind::LinkCount, RtKind::RelocationCheck];
    for kind in lifetime {
        assert!(o.verdicts("f", kind).iter().all(|v| *v == Verdict::Proven), "{kind:?}");
    }
}

#[test]
fn built_in_indexes_keep_their_bounds_check_elimination() {
    // the bounds check inside `index` is the callee's; a loop over the length still proves the caller's
    let o = run(&format!(
        "{STACK}u32 f([]u32 a, &Stack s) {{ mut u32 n = 0\n for i in 0..a.len {{ n +%= a[i] }}\n n +% s[0] }}\n\
         u8 main() {{ s := Stack([1])\n discard f([1, 2][..], &s)\n 0 }}"
    ));
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    assert_eq!(o.reasons("index", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}
