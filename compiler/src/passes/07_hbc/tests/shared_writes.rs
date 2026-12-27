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

/// A `#T` pointer handed to the library's `@readonly` foreign functions exposes nothing (`f64::parse` reads the
/// text through `oofrt_parse_f64`).
#[test]
fn shared_writes_not_for_read_only_library_functions() {
    let src = "use std.io\nf64 read(&[]char s) { f64::parse(*s) catch { 0.0 } }\n\
               u8 main() { s := \"1.5\"\n x := read(&s)\n io::println(f\"{x}\")\n 0 }";
    assert!(writers(src).is_empty());
}

/// Null for all a function could write does not make it one that only reads: C's `strtok` continues at a position it has
/// kept, and writes there.
#[test]
fn shared_writes_of_foreign_functions_given_null() {
    let src = "extern \"C\" { @noescape #mut u8 strtok(#mut u8 text, #u8 separators) }\n\
               u0 next(&u8 s) { discard unsafe strtok(0usize as #mut u8, s as #u8) }\n\
               u8 main() { s := 1u8\n next(&s)\n s }";
    assert!(writers(src).contains(&"next".to_string()));
}

/// Any other foreign function given a `#T` made of a shared link exposes it, whatever the types of the call: it may
/// store the pointer through an address passed as plain data, or into a slot an earlier call registered, or keep it.
#[test]
fn shared_writes_for_every_other_foreign_function() {
    let externs = "extern \"C\" { usize ex_len(#u8 p)\n i32 ex_endp_addr(#u8 s, usize out)\n \
                   u0 ex_reg_addr(usize slot)\n i32 ex_store_kept(#u8 s) }\n";
    let main = "u8 main() { x := 1u8\n copy(&x)\n 0 }";
    let read = "u0 copy(&u8 p) { unsafe { discard ex_len(p as #u8) } }\n";
    assert_eq!(writers(&format!("{externs}{read}{main}")), vec!["copy", "main"]);
    let addr = "u0 copy(&u8 p) { mut e := 0usize as #mut u8\n \
                unsafe { discard ex_endp_addr(p as #u8, &mut e as #mut #mut u8 as usize) } }\n";
    assert_eq!(writers(&format!("{externs}{addr}{main}")), vec!["copy", "main"]);
    let registered = "u0 copy(&u8 p) { mut e := 0usize as #mut u8\n \
                      unsafe { ex_reg_addr(&mut e as #mut #mut u8 as usize)\n discard ex_store_kept(p as #u8) } }\n";
    assert_eq!(writers(&format!("{externs}{registered}{main}")), vec!["copy", "main"]);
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

/// A context runs the destructors of the `@tls` globals at its end: its starter is a writer if one of them is.
#[test]
fn shared_writes_around_contexts() {
    let src = format!(
        "use std.thread\n{POKE}struct K(usize v)\nimpl K {{ @implicit pub u0 drop(Self self) {{ poke(&self.v) }} }}\n@tls K mine = K(1)\n\
         u0 start() {{ f := thread::spawn {{ }}\n f->join() }}\nu8 main() {{ start()\n 0 }}"
    );
    assert_eq!(writers(&src), vec!["drop", "main", "poke", "start"]);
}
