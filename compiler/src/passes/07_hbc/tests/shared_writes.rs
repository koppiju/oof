//! Functions that may write through shared links (`shared_writes`): the exposures of shared links, the raw pointers
//! of unknown origin that count only when the program has an exposure, and the closure over calls, contexts and
//! destructors.

use super::*;
use crate::passes::hbc::shared_writes::SharedWrites;

/// The functions of the root module of `src` that may write through shared links, by name (contexts lifted into
/// functions, as the driver does).
fn writers(src: &str) -> Vec<String> {
    let mut diags = Diags::default();
    let mut program = load_source(src, &mut diags);
    let mut typed = check_program(&program, &mut diags);
    assert!(diags.errors().next().is_none(), "front end errors");
    assert!(mir_build::lift(&mut program, &mut typed).is_empty(), "context lifting errors");
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let writes = SharedWrites::of_program(&rel, &mir.bodies);
    let mut names: Vec<String> = mir
        .bodies
        .keys()
        .filter(|d| program.def(**d).module == program.root && writes.may_write(**d))
        .map(|d| program.def(*d).name.clone())
        .collect();
    names.sort();
    names
}

const POKE: &str = "u0 poke(&usize p) { unsafe { q := p as #usize as #mut usize\n *q = 7 } }\n";

/// A cast of a shared link to a raw pointer exposes it: its function is a writer, and every function that calls
/// it; a function that calls none stays a reader.
#[test]
fn shared_writes_through_calls() {
    let src = format!(
        "{POKE}u0 via(&usize p) {{ poke(p) }}\nusize peek(&usize p) {{ *p }}\n\
         u8 main() {{ x := 1usize\n via(&x)\n y := peek(&x)\n 0 }}"
    );
    assert_eq!(writers(&src), vec!["main", "poke", "via"]);
}

/// Even a cast to a `#T` pointer exposes a shared link: a `#mut` pointer may come from it later, by means the
/// analysis does not follow (reading it back from memory as another type, copying its bytes, foreign code).
#[test]
fn shared_writes_for_every_raw_pointer_of_a_shared_link() {
    let read = "usize addr(&usize p) { unsafe { q := p as #usize\n *q } }\n\
                u8 main() { x := 1usize\n y := addr(&x)\n 0 }";
    assert_eq!(writers(read), vec!["addr", "main"]);
    // a raw pointer to a variable that holds a shared link exposes the link
    let slot = "u0 hide(&usize p) { mut s := p\n unsafe { q := &mut s as #mut &usize } }\n\
                u8 main() { x := 1usize\n hide(&x)\n 0 }";
    assert_eq!(writers(slot), vec!["hide", "main"]);
}

/// Raw pointers of unknown origin make a writer only if the program exposes a shared link somewhere: a function
/// that writes through one, or that calls foreign code, may write what an exposed pointer points to.
#[test]
fn shared_writes_raw_pointers_count_with_an_exposure() {
    let store = "u0 store(#mut usize p) { unsafe { *p = 1 } }\nextern \"C\" { u0 ex_nop() }\n\
                 u0 foreign() { unsafe { ex_nop() } }\nusize peek(&usize p) { *p }\n";
    let main = "u8 main() { mut x := 1usize\n store(&mut x as #mut usize)\n foreign()\n y := peek(&x)\n 0 }";
    assert!(writers(&format!("{store}{main}")).is_empty());
    let exposed = "u0 exposed() { x := 1usize\n poke(&x) }\n";
    let main = main.replace("foreign()", "foreign()\n exposed()");
    assert_eq!(writers(&format!("{POKE}{store}{exposed}{main}")), vec!["exposed", "foreign", "main", "poke", "store"]);
}

/// A destructor that writes through a shared link makes the functions destroying its values writers; a `mut` link
/// cast to `#mut` gains no access.
#[test]
fn shared_writes_destructors_and_mut_links() {
    let dtor = "struct W(&usize p)\nimpl W {\n @implicit pub u0 drop(Self self) { \
                unsafe { q := self.p as #usize as #mut usize\n *q = 7 } }\n}\n\
                u8 main() { x := 1usize\n { _w := W(&x) }\n 0 }";
    assert_eq!(writers(dtor), vec!["drop", "main"]);
    let mutable = "u0 set(&mut usize p) { unsafe { q := p as #mut usize\n *q = 7 } }\n\
                   u8 main() { mut x := 1usize\n set(&mut x)\n 0 }";
    assert!(writers(mutable).is_empty());
}

/// A context that runs a writer makes the function starting it a writer (the context is lifted into the function
/// `task#1`, which calls `poke`).
#[test]
fn shared_writes_through_contexts() {
    let main = "u8 main() { x := 1usize\n f := thread::spawn poke(&x)\n f->join()\n 0 }";
    let src = format!("use std.thread\n{POKE}{main}");
    assert_eq!(writers(&src), vec!["main", "poke", "task#1"]);
}

/// A constant address cast to `#mut` (a null pointer) is not derived from a link: it gains no write access.
#[test]
fn shared_writes_not_for_constant_addresses() {
    let src = "u0 clear() { unsafe { p := 0usize as #mut usize\n if p != 0usize as #mut usize { *p = 0 } } }\n\
               u8 main() { clear()\n 0 }";
    assert!(writers(src).is_empty());
}

/// A `#T` pointer that is only handed to foreign code exposes nothing, unless the foreign function returns a raw
/// pointer: it may return the one it is given as `#mut` (`strchr`).
#[test]
fn shared_writes_not_for_read_only_foreign_data() {
    let externs = "extern \"C\" { usize ex_len(#u8 p)\n #mut u8 ex_unconst(#u8 p) }\n";
    let read = "usize len(&u8 p) { unsafe ex_len(p as #u8) }\nu8 main() { x := 1u8\n n := len(&x)\n 0 }";
    assert!(writers(&format!("{externs}{read}")).is_empty());
    let back = "u0 back(&u8 p) { unsafe { w := ex_unconst(p as #u8) } }\nu8 main() { x := 1u8\n back(&x)\n 0 }";
    assert_eq!(writers(&format!("{externs}{back}")), vec!["back", "main"]);
}

/// A foreign function also hands a `#T` pointer back if it is given any `#mut` pointer, whatever its declared
/// target (`strtol`'s `endptr`; an address stored as an integer through a `#mut usize`), or if the program has a
/// callback that foreign code may call with one; plain data and other `#T` arguments leave the pointer read-only.
#[test]
fn shared_writes_for_foreign_hand_backs() {
    let externs = "extern \"C\" { i32 ex_cmp(#u8 a, #u8 b, usize n)\n i32 ex_endp(#u8 s, #mut usize end) }\n";
    let cmp = "u0 copy(&u8 p) { b := 0u8\n unsafe { discard ex_cmp(p as #u8, &b as #u8, 1) } }\n";
    let main = "u8 main() { x := 1u8\n copy(&x)\n 0 }";
    assert!(writers(&format!("{externs}{cmp}{main}")).is_empty());
    let out = "u0 copy(&u8 p) { mut a := 0usize\n unsafe { discard ex_endp(p as #u8, &mut a as #mut usize) } }\n";
    assert_eq!(writers(&format!("{externs}{out}{main}")), vec!["copy", "main"]);
    let callback = "i32 cb(#u8 s) { 0 }\nu0 keep() { fn i32 (#u8) f = cb\n g := &f as #fn i32 (#u8) as #u8 }\n";
    let main = "u8 main() { x := 1u8\n copy(&x)\n keep()\n 0 }";
    assert_eq!(writers(&format!("{externs}{cmp}{callback}{main}")), vec!["cb", "copy", "keep", "main"]);
}

/// A global that holds a raw pointer lets every function that uses it hold one of unknown origin.
#[test]
fn shared_writes_raw_pointers_in_globals() {
    let globals = "@tls mut #mut usize SLOT = 0usize as #mut usize\n\
                   u0 store() { unsafe { *SLOT = 1 } }\n\
                   u8 main() { x := 1usize\n poke(&x)\n store()\n 0 }";
    let src = format!("{POKE}{globals}");
    assert_eq!(writers(&src), vec!["SLOT", "main", "poke", "store"]);
}
