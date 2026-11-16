//! Function summaries (`retains`).

use super::*;

#[test]
fn summaries_detect_retained_parameters() {
    let src = "struct P(i32 x)\nstruct H(&P p)\nu0 keep(&P p) { h := new H(p) }\ni32 read(&P p) { p.x }\n\
               u0 forward(&P p) { keep(p) }\nu8 main() { 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx { program: &program, typed: &typed };
    let rel = TypeRel::new(&tcx);
    let s = summaries::compute(&rel, &mir.bodies);
    let by_name: HashMap<&str, DefId> =
        program.defs.iter().filter(|(_, d)| d.kind == DefKind::Fn).map(|(id, d)| (d.name.as_str(), id)).collect();
    assert_eq!(s.retains(by_name["keep"], 0), Some(true));
    assert_eq!(s.retains(by_name["read"], 0), Some(false));
    assert_eq!(s.retains(by_name["forward"], 0), Some(true));
}
