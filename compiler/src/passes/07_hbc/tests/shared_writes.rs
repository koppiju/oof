//! Functions that may write through shared links (`shared_writes`): the casts that gain write access, the escapes
//! that count only when the program has such a cast, and the closure over calls, contexts and destructors.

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
    let tcx = TyCx { program: &program, typed: &typed };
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

/// A cast from a shared link (through `#T`) to `#mut T` makes its function a writer, and every function that calls
/// it; a function that calls none stays a reader.
#[test]
fn shared_writes_through_calls() {
    let src = format!(
        "{POKE}u0 via(&usize p) {{ poke(p) }}\nusize peek(&usize p) {{ *p }}\n\
         u8 main() {{ x := 1usize\n via(&x)\n y := peek(&x)\n 0 }}"
    );
    assert_eq!(writers(&src), vec!["main", "poke", "via"]);
}

/// Casting a link to a raw pointer lets the pointer escape; it makes a writer only if the program also gains write
/// access somewhere (the pointer may be cast to `#mut` there).
#[test]
fn shared_writes_escapes_count_with_a_cast() {
    let read = "usize addr(&usize p) { unsafe { q := p as #usize\n *q } }\n\
                u8 main() { x := 1usize\n y := addr(&x)\n 0 }";
    assert!(writers(read).is_empty());
    let with_cast = format!("{POKE}usize addr(&usize p) {{ unsafe {{ q := p as #usize\n *q }} }}\n\
                             u8 main() {{ x := 1usize\n y := addr(&x)\n 0 }}");
    assert_eq!(writers(&with_cast), vec!["addr", "main", "poke"]);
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
/// `context#1`, which calls `poke`).
#[test]
fn shared_writes_through_contexts() {
    let main = "u8 main() { x := 1usize\n f := context { poke(&x) }\n f->join()\n 0 }";
    let src = format!("{POKE}{main}");
    assert_eq!(writers(&src), vec!["context#1", "main", "poke"]);
}

/// A constant address cast to `#mut` (a null pointer) is not derived from a link: it gains no write access.
#[test]
fn shared_writes_not_for_constant_addresses() {
    let src = "u0 clear() { unsafe { p := 0usize as #mut usize\n if p != 0usize as #mut usize { *p = 0 } } }\n\
               u8 main() { clear()\n 0 }";
    assert!(writers(src).is_empty());
}
