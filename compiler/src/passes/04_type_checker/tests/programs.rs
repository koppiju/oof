//! The end-to-end test programs (`tests/programs`) type-check.

use super::*;
use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::library::{LibraryFns, PreludeModules};
use crate::passes::const_stages;
use crate::passes::resolver::{DiskSources, load_program};

#[test]
fn test_programs_type_check() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "oof"))
        .collect();
    files.sort();
    assert!(!files.is_empty());
    let mut failures = Vec::new();
    for f in files {
        let src = std::fs::read_to_string(&f).unwrap();
        if src.lines().any(|l| l.starts_with("//@ compile-fail")) {
            continue;
        }
        let mut diags = Diags::default();
        let mut program = load_program(&f, &mut diags);
        // the values computed at compile time (D238), as the driver computes them before type checking
        let deps = Dependencies::default();
        let sources = const_stages::Sources {
            path: &f,
            deps: &deps,
            provider: &DiskSources,
            prelude: PreludeModules::Used,
            library: LibraryFns::Reached,
        };
        const_stages::run(&mut program, sources, &mut diags);
        let typed = check_program(&program, &mut diags);
        let errors: Vec<String> = diags.errors().map(|d| format!("{:?} {}", d.span, d.msg)).collect();
        if !errors.is_empty() {
            failures.push(format!("{}: {:#?}", f.display(), errors));
        }
        assert!(typed.main.is_some(), "{}: no main", f.display());
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
