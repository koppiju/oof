//! Full instrumentation (`--hbc=full`).

use super::*;

#[test]
fn full_mode_erases_nothing() {
    let mut diags = Diags::default();
    let program = load_source("u8 main() { x := 5\n &i32 r = &x\n 0 }", &mut diags);
    let typed = check_program(&program, &mut diags);
    let mut mir = mir_build::build(&program, &typed);
    let out = crate::passes::hbc::run(&program, &typed, &mut mir, HbcMode::Full.into());
    assert!(!out.table.entries.is_empty());
    // the program's own operations (this pipeline skips monomorphization, so the bodies of the library every program
    // loads are analysed too)
    let own: Vec<_> = out.table.entries.iter().filter(|e| program.def(e.info.id.item).module == program.root).collect();
    assert!(!own.is_empty() && own.iter().all(|e| !e.erased()));
}
