//! The end-to-end test programs (`tests/programs`) type-check.

use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::library::{LibraryFns, PreludeModules};
use crate::driver::front_end;
use crate::passes::resolver::DiskSources;
use crate::utils::diag::Severity;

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
        // with the values computed at compile time (D238) and the generated code (D239), as the driver checks it
        let deps = Dependencies::default();
        let front = front_end(&f, &deps, &DiskSources, LibraryFns::Reached, PreludeModules::Used);
        let errors: Vec<String> =
            front.diags.iter().filter(|d| d.severity == Severity::Error).map(|d| format!("{:?} {}", d.span, d.msg)).collect();
        if !errors.is_empty() {
            failures.push(format!("{}: {:#?}", f.display(), errors));
        }
        assert!(front.typed.is_some_and(|t| t.main.is_some()), "{}: no main", f.display());
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
