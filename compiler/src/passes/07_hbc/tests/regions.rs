//! Regions: links into heap storage owned by locals (`lifetime::regions`), their summaries and parameter facts.

use super::*;

/// A box type and a heap object that stores a link to a `N`: links into `N` objects are counted by type.
const BOX: &str = "copy struct N(i32 v)\n@affine struct Box(*mut N p)\ncopy struct Keep(?&N l)\n\
                   u0 stored(&mut Keep k) { n := new N(0)\n k.l = some(&*n)\n k.l = none }\n";

#[test]
fn checks_on_unlinked_regions_are_proven() {
    // `stored` keeps links into `N` objects counted; the region of `x` is closed and no holder links into it
    let o = run(&format!(
        "{BOX}u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n \
         {{ r := &*x.p\n i32 a = r.v }}\n x.p = new N(2)\n 0 }}"
    ));
    assert!(!o.all_proven("stored", RtKind::LifetimeCheck), "the type is counted");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

#[test]
fn a_holder_that_may_link_into_the_region_keeps_the_check() {
    let o = run(&format!(
        "{BOX}u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n mut ?&N r = none\n \
         if x.p.v > 0 {{ r = some(&*x.p) }}\n x.p = new N(2)\n i32 seen = if some(l) = r {{ l.v }} else {{ 0 }}\n 0 }}"
    ));
    let reasons = o.reasons("main", RtKind::LifetimeCheck);
    assert!(reasons.contains(&ReasonKind::PathJoin), "{reasons:?}");
    assert!(!reasons.contains(&ReasonKind::HeapTarget), "the region is tracked: {reasons:?}");
}

#[test]
fn relocation_checks_follow_the_array_not_its_type() {
    // a slice of one `[i32]` is stored in a heap object; the other array is never linked
    let o = run("copy struct View([]i32 s)\n\
         u8 main() { mut a := new [i32]\n a.push(1)\n v := new View(a[..])\n mut b := new [i32]\n b.push(2)\n \
         a.push(3)\n 0 }");
    let v = o.verdicts("main", RtKind::RelocationCheck);
    assert_eq!(v[0], Verdict::Proven, "before the slice exists");
    assert_eq!(v[1], Verdict::Proven, "`b` is never linked");
    assert!(matches!(v[2], Verdict::Residual(_) | Verdict::Refuted(_)), "the stored slice opens the region of `a`");
}

/// A link stored in a heap object that a local owns is followed with that local (a carrier): the analysis does not
/// see that the field was cleared, so the object keeps the check until it is gone.
#[test]
fn a_link_stored_in_an_owned_object_keeps_the_check_while_the_object_lives() {
    let main = |end: &str| {
        format!(
            "{BOX}u8 main() {{ mut x := Box(new N(1))\n x.p = new N(2)\n {{ mut k := new Keep(none)\n \
             k.l = some(&*x.p)\n k.l = none\n {end}\n 0 }}"
        )
    };
    let o = run(&main("x.p = new N(3) }"));
    let v = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| matches!(v, Verdict::Residual(_))), "`k` is alive at the overwrite: {v:?}");
    assert_eq!(o.reasons("main", RtKind::LifetimeCheck), vec![ReasonKind::StoredLink]);
    let o = run(&main("}\n x.p = new N(3)"));
    assert!(o.all_proven("main", RtKind::LifetimeCheck), "`k` is gone at the overwrite");
}

/// A link stored where the function cannot follow it (behind a link parameter) opens the region from there on.
#[test]
fn storing_a_link_opens_the_region_from_there_on() {
    let o = run(&format!(
        "{BOX}u0 f(&mut Keep k) {{ mut x := Box(new N(1))\n x.p = new N(2)\n k.l = some(&*x.p)\n k.l = none\n \
         x.p = new N(3) }}\nu8 main() {{ mut k := new Keep(none)\n f(&mut *k)\n 0 }}"
    ));
    let v = o.verdicts("f", RtKind::LifetimeCheck);
    assert_eq!(v.iter().filter(|v| **v == Verdict::Proven).count(), 1, "only the overwrite before the store: {v:?}");
    assert!(o.reasons("f", RtKind::LifetimeCheck).contains(&ReasonKind::StoredLink));
}

#[test]
fn owners_from_untracked_storage_open_the_region() {
    let o = run(&format!(
        "{BOX}@tls\nmut ?*mut N G = none\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n \
         if some(n) = replace(&mut G, none) {{ x.p = n }}\n x.p = new N(2)\n 0 }}"
    ));
    assert!(!o.all_proven("main", RtKind::LifetimeCheck), "the object from the global may be linked");
}
