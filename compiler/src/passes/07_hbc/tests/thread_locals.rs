//! Thread-local globals as regions (`lifetime::thread_locals`): the checks on heap storage a `@tls` global owns
//! are proven where no link into it can be alive in any caller, and stay wherever the global is reached in a way
//! the analysis cannot follow.

use super::*;
use crate::passes::hbc::Settings;

/// A thread-local array with a function that grows it and one that reads its first element. `counted` keeps the
/// links into arrays of the type counted, so that the checks are not proven by the type alone.
const NUMS: &str = "@tls\nmut [i32] nums = new [i32]\n\
                    u0 grow(i32 n) { for i in 0..n { nums.push(i) } }\n\
                    i32 first() { r := &nums[0]\n *r }\n\
                    struct Keep(?&i32 l)\n\
                    u0 counted() { k := new Keep(none)\n mut xs := new [i32]\n xs.push(1)\n keep(&mut *k, &xs[0]) }\n\
                    u0 keep(&mut Keep k, &i32 l) { k.l = some(l)\n k.l = none }\n";

fn relocation_proven(src: &str, f: &str) -> bool {
    run(src).all_proven(f, RtKind::RelocationCheck)
}

#[test]
fn growth_without_live_links_is_proven() {
    let src = format!("{NUMS}u8 main() {{ counted()\n grow(3)\n i32 a = first()\n grow(40)\n 0 }}");
    assert!(relocation_proven(&src, "grow"), "the link of `first` ended when it returned");
    // without the thread-local regions the check stays: a caller might hold a link
    let o = run_with(&src, Settings { thread_locals: false, ..per_analysis(HbcMode::Optimized) });
    assert!(!o.all_proven("grow", RtKind::RelocationCheck));
}

#[test]
fn a_link_of_a_caller_keeps_the_check() {
    let src = format!("{NUMS}u8 main() {{ counted()\n grow(3)\n r := &nums[0]\n grow(40)\n i32 a = *r\n 0 }}");
    assert!(!relocation_proven(&src, "grow"), "`r` is alive over the call");
    // a link that ends before the call does not
    let src = format!("{NUMS}u8 main() {{ counted()\n grow(3)\n {{ r := &nums[0]\n i32 a = *r }}\n grow(40)\n 0 }}");
    assert!(relocation_proven(&src, "grow"));
}

#[test]
fn a_link_of_a_caller_further_up_keeps_the_check() {
    let src = format!(
        "{NUMS}u0 middle() {{ grow(40) }}\n\
         u8 main() {{ counted()\n grow(3)\n r := &nums[0]\n middle()\n i32 a = *r\n 0 }}"
    );
    assert!(!relocation_proven(&src, "grow"), "`r` of `main` is alive while `middle` calls `grow`");
}

#[test]
fn recursion_between_the_link_and_the_growth() {
    // the link dies before the recursive calls and the growth: proven through the recursion
    let walk = |body: &str| {
        format!(
            "{NUMS}i32 walk(i32 d) {{ if d == 0 {{ return 0 }}\n {body} }}\n\
             u8 main() {{ counted()\n grow(3)\n i32 a = walk(5)\n 0 }}"
        )
    };
    assert!(relocation_proven(&walk("i32 a = first()\n i32 b = walk(d - 1)\n grow(2)\n a + b"), "grow"));
    // the link is alive over the recursive call, which grows the array
    assert!(!relocation_proven(&walk("r := &nums[0]\n i32 b = walk(d - 1)\n grow(2)\n *r + b"), "grow"));
}

#[test]
fn a_link_stored_in_a_global_keeps_the_check() {
    let src = format!(
        "{NUMS}@tls\nmut ?&i32 kept = none\n\
         u0 keep() {{ kept = some(&nums[0]) }}\n\
         u8 main() {{ counted()\n grow(3)\n keep()\n grow(40)\n 0 }}"
    );
    assert!(!relocation_proven(&src, "grow"), "the link in `kept` is alive");
}

#[test]
fn a_returned_link_is_followed_in_the_caller() {
    let peek = "&i32 peek() { &nums[0] }\n";
    let src = format!("{NUMS}{peek}u8 main() {{ counted()\n grow(3)\n r := peek()\n grow(40)\n i32 a = *r\n 0 }}");
    assert!(!relocation_proven(&src, "grow"), "the link `peek` returned is alive over the call");
    let src = format!("{NUMS}{peek}u8 main() {{ counted()\n grow(3)\n {{ r := peek()\n i32 a = *r }}\n grow(40)\n 0 }}");
    assert!(relocation_proven(&src, "grow"));
}

#[test]
fn users_called_through_pointers_keep_the_check() {
    let src = format!(
        "{NUMS}u0 quiet(i32 n) {{ }}\n\
         fn u0 (i32) pick(i32 x) {{ if x == 0 {{ return grow }}\n quiet }}\n\
         u0 each([fn u0 (i32)] fs) {{ for f in fs {{ f(40) }} }}\n\
         u8 main() {{ counted()\n grow(3)\n mut fs := new [fn u0 (i32)]\n fs.push(pick(0))\n fs.push(pick(1))\n \
         r := &nums[0]\n each(fs)\n i32 a = *r\n 0 }}"
    );
    assert!(!relocation_proven(&src, "grow"), "`grow` runs through a pointer while `r` is alive");
}

#[test]
fn users_run_by_destruction_keep_the_check() {
    let src = format!(
        "{NUMS}struct Noisy(i32 id)\n\
         impl Noisy {{ @implicit pub u0 drop(Self self) {{ nums.push(self.id) }} }}\n\
         u8 main() {{ counted()\n grow(3)\n r := &nums[0]\n {{ n := Noisy(4) }}\n i32 a = *r\n 0 }}"
    );
    assert!(!relocation_proven(&src, "drop"), "the destructor runs while `r` is alive");
    assert!(!relocation_proven(&src, "grow"), "nothing is proven about a global a destructor reaches");
}

#[test]
fn every_thread_has_an_instance_of_its_own() {
    let src = format!(
        "{NUMS}u8 main() {{ counted()\n grow(3)\n p := thread::spawn {{ grow(40)\n first() }}\n i32 a = p->join()\n grow(40)\n 0 }}"
    );
    assert!(relocation_proven(&src, "grow"), "no link is alive at any call, on either thread");
    let src = format!(
        "{NUMS}u8 main() {{ counted()\n grow(3)\n p := thread::spawn {{ grow(3)\n r := &nums[0]\n grow(40)\n *r }}\n \
         i32 a = p->join()\n 0 }}"
    );
    assert!(!relocation_proven(&src, "grow"), "the context holds a link into its instance over the call");
}

#[test]
fn storage_moved_out_of_the_global_stays_linked() {
    let src = "struct Bag([i32] items)\n@tls\nmut Bag bag = Bag(new [i32])\n\
               [i32] steal() { replace(&mut bag.items, new [i32]) }\n\
               u8 main() { bag.items.push(1)\n r := &bag.items[0]\n mut mine := steal()\n mine.push(2)\n \
               i32 a = *r\n 0 }";
    assert!(!relocation_proven(src, "main"), "`r` links into the array that moved into `mine`");
}

#[test]
fn objects_owned_by_the_global_are_destroyed_without_a_check() {
    let cache = "struct N(i32 v)\nstruct Hold(?&N l)\n@tls\nmut *mut N cache = new N(0)\n\
                 u0 reset(i32 v) { cache = new N(v) }\n\
                 u0 counted() { h := new Hold(none)\n n := new N(1)\n hold(&mut *h, &*n) }\n\
                 u0 hold(&mut Hold h, &N l) { h.l = some(l)\n h.l = none }\n";
    let src = format!("{cache}u8 main() {{ counted()\n reset(1)\n reset(2)\n 0 }}");
    assert!(run(&src).all_proven("reset", RtKind::LifetimeCheck));
    let untracked = Settings { thread_locals: false, ..per_analysis(HbcMode::Optimized) };
    assert!(!run_with(&src, untracked).all_proven("reset", RtKind::LifetimeCheck));
    let src = format!("{cache}u8 main() {{ counted()\n reset(1)\n r := &*cache\n reset(2)\n i32 a = r.v\n 0 }}");
    assert!(!run(&src).all_proven("reset", RtKind::LifetimeCheck), "`r` links into the object `reset` destroys");
}

#[test]
fn users_started_by_the_runtime_keep_the_check() {
    // the initializer of another global runs on a thread whose instance of `nums` exists already
    let src = format!(
        "{NUMS}i32 seed() {{ grow(3)\n r := &nums[0]\n grow(40)\n *r }}\n@tls\nmut i32 start = seed()\n\
         u8 main() {{ counted()\n grow(start)\n 0 }}"
    );
    assert!(!relocation_proven(&src, "grow"));
}
