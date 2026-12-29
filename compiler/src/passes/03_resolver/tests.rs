use super::*;

fn load(src: &str) -> (Program, Diags) {
    let mut diags = Diags::default();
    let p = load_source(src, &mut diags);
    (p, diags)
}

#[test]
fn collects_items_and_children() {
    let (p, d) = load(
        "@copy struct Point(i32 x, i32 y)\n\
         @copy enum Color(Red, Green)\n\
         @copy enum IoErr( NotFound, Denied )\n\
         i32 add(i32 a, i32 b) { return a + b; }\n\
         i32 add(i32 a) { return a; }\n",
    );
    assert!(!d.has_errors(), "{:?}", d.list);
    let root = p.root;
    let Some(Binding::Def(point)) = p.lookup(root, "Point") else { panic!() };
    assert_eq!(p.children(point).len(), 2);
    assert!(matches!(p.lookup(root, "add"), Some(Binding::Fns(fs)) if fs.len() == 2));
    let path = ast::Path {
        segments: vec![
            ast::Ident { name: "IoErr".into(), span: Span::default() },
            ast::Ident { name: "Denied".into(), span: Span::default() },
        ],
        span: Span::default(),
    };
    let Some(Binding::Def(denied)) = p.resolve_path(root, &path) else { panic!() };
    assert_eq!(p.def(denied).kind, DefKind::Variant);
}

#[test]
fn duplicate_items_are_reported() {
    let src = "@copy struct A(i32 x)\n@copy struct A(i32 y)\n";
    let (_, d) = load(src);
    assert_eq!(d.errors().count(), 1);
    let e = d.errors().next().unwrap();
    assert_eq!(e.labels_by_line(src), vec!["1: first declared here"]);
    assert_eq!(e.hints(), vec!["rename one of the items"]);
    let src = "@copy struct B(i32 x, u1 x)\n";
    let (_, d) = load(src);
    assert_eq!(d.errors().next().unwrap().labels_by_line(src), vec!["1: first declared here"]);
}

#[test]
fn unknown_imports_suggest_similar_names() {
    let (_, d) = load("use std.io::{ prinltn };\n");
    let e = d.errors().next().expect("an error");
    assert_eq!(e.hints(), vec!["a similar name exists: 'println'"]);
}

#[test]
fn std_io_provides_println() {
    let (p, d) = load("use std.io;\nu8 main() { io::println(\"hi\"); return 0; }\n");
    assert!(!d.has_errors(), "{:?}", d.list);
    let path = ast::Path {
        segments: vec![
            ast::Ident { name: "io".into(), span: Span::default() },
            ast::Ident { name: "println".into(), span: Span::default() },
        ],
        span: Span::default(),
    };
    let Some(Binding::Fns(fs)) = p.resolve_path(p.root, &path) else { panic!() };
    assert_eq!(p.intrinsics.get(&fs[0]), Some(&Intrinsic::Println));
}

#[test]
fn imported_items_and_privacy() {
    let (p, d) = load("use std.io::{ println as say };\n");
    assert!(!d.has_errors(), "{:?}", d.list);
    assert!(matches!(p.lookup(p.root, "say"), Some(Binding::Fns(_))));
}

#[test]
fn item_imports_bind_only_the_items() {
    let (p, d) = load("use std.io::{ println }\nuse std.math::*\n");
    assert!(!d.has_errors(), "{:?}", d.list);
    assert!(matches!(p.lookup(p.root, "println"), Some(Binding::Fns(_))));
    assert!(matches!(p.lookup(p.root, "PI"), Some(Binding::Def(_))));
    assert_eq!(p.lookup(p.root, "io"), None);
    assert_eq!(p.lookup(p.root, "math"), None);
}

#[test]
fn module_imports_bind_the_module() {
    let (p, d) = load("use std.io\nuse std.time as clock\nuse std.io::{ println }\n");
    assert!(!d.has_errors(), "{:?}", d.list);
    assert!(matches!(p.lookup(p.root, "io"), Some(Binding::Module(_))));
    assert!(matches!(p.lookup(p.root, "clock"), Some(Binding::Module(_))));
    assert!(matches!(p.lookup(p.root, "println"), Some(Binding::Fns(_))));
    assert_eq!(p.lookup(p.root, "time"), None);
}

#[test]
fn impl_functions_are_associated() {
    let (p, d) = load("@copy struct C(i32 n)\nimpl C { C make() { return C(0); } u0 mut.inc() { this.n += 1; } }\n");
    assert!(!d.has_errors(), "{:?}", d.list);
    let Some(Binding::Def(c)) = p.lookup(p.root, "C") else { panic!() };
    assert_eq!(p.assoc_fns(c, "make").len(), 1);
    assert_eq!(p.assoc_fns(c, "inc").len(), 1);
}

/// Loads `src` with the library extended by the module `name` (with source `module`), which `src` uses.
fn load_with_library_module(src: &str, name: &str, module: &str) -> Diags {
    let mut diags = Diags::default();
    load_source_with(src, &Library::embedded().with_module(name, module), &mut diags);
    diags
}

#[test]
fn library_roots_name_library_modules() {
    let d = load_with_library_module("use sal.probe\nuse cix.probe2\n", "sal.probe", "pub u32 one() { 1 }\n");
    let errors: Vec<&str> = d.errors().map(|e| e.msg.as_str()).collect();
    assert_eq!(errors, ["there is no module 'cix.probe2'"]);
    let (_, d) = load("use std.cpm\n");
    let e = d.errors().next().expect("an error");
    assert_eq!(e.hints(), vec!["a similar module exists: 'std.cmp'"]);
}

/// A `use` of a former library module says which module has its contents now.
#[test]
fn a_former_library_module_names_its_new_place() {
    let (_, d) = load("use std.string\nuse std.fs.path::{ Path }\n");
    let errors: Vec<_> = d.errors().map(|e| (e.msg.as_str(), e.hints())).collect();
    let expected = [
        ("there is no module 'std.string'", vec!["remove this `use`: the methods of texts need none"]),
        ("there is no module 'std.fs.path'", vec!["write `use std.fs::{ Path }`"]),
    ];
    assert_eq!(errors, expected);
}

/// The errors of a program using the SAL module `sal.probe` whose port source is `port` and whose interface is
/// `interface`.
fn conformance_errors(port: &str, interface: &str) -> Vec<String> {
    let library = Library::embedded().with_module("sal.probe", port).with_reference("sal.probe", interface);
    let mut diags = Diags::default();
    load_source_with("use sal.probe\nu8 main() { 0 }\n", &library, &mut diags);
    diags.errors().map(|e| e.msg.clone()).collect()
}

#[test]
fn sal_modules_must_conform_to_the_interface() {
    let interface = "@linear\npub struct Handle\n@copy pub enum E( A, B )\npub Handle open([]char path) !E\n\
                     impl Handle {\n    pub u0 close(Self h)\n}\n";
    let port = "@linear\npub struct Handle(i32 fd)\n@copy pub enum E(\n    A, // first\n    B,\n)\n\
                pub Handle open([]char  path) !E { Handle(1) }\nimpl Handle {\n    pub u0 close(Self h) { Handle::drop(h) }\n}\n\
                u0 helper() {}\n";
    assert_eq!(conformance_errors(port, interface), Vec::<String>::new());
    let errors = conformance_errors(&port.replace("[]char  path", "[]u8 path").replace("@linear", "@copy"), interface);
    assert!(errors.contains(&"`open` differs from the SAL interface of `sal.probe`".to_string()), "{errors:?}");
    assert!(errors.contains(&"`Handle` differs from the SAL interface of `sal.probe`".to_string()), "{errors:?}");
    let errors = conformance_errors(&port.replace("u0 helper", "pub u0 helper"), interface);
    assert_eq!(errors, ["`helper` is public but not part of the SAL interface of `sal.probe`"]);
    let errors = conformance_errors(&port.replace("pub u0 close", "u0 close"), interface);
    assert_eq!(errors, ["the port's `sal.probe` lacks `Handle::close` of the SAL interface"]);
}

#[test]
fn re_exports_can_be_imported_by_modules_loaded_before() {
    let d = load_with_library_module(
        "use std.probe::{ Ordering }\nu8 main() { 0 }\n",
        "std.probe",
        "pub use std.cmp::{ Ordering }\n",
    );
    assert!(!d.has_errors(), "{:?}", d.list);
}

#[test]
fn private_imports_are_not_re_exported() {
    let probe = "use std.cmp::{ Eq }\npub use std.cmp::{ Ordering as Order }\npub use std.math\n";
    let d = load_with_library_module("use std.probe::{ Order, math }\nu8 main() { 0 }\n", "std.probe", probe);
    assert!(!d.has_errors(), "the `pub use` names are re-exported: {:?}", d.list);
    let d = load_with_library_module("use std.probe::{ Eq }\nu8 main() { 0 }\n", "std.probe", probe);
    let e = d.errors().next().expect("an error");
    assert_eq!(e.msg, "'Eq' is imported by module 'std.probe' but not re-exported");
    assert!(e.labels.is_empty(), "the library's import is not shown: {:?}", e.labels);
    assert_eq!(e.hints(), vec!["import it from where it is declared: `use std.cmp::{ Eq }`"]);
    let d = load_with_library_module("use std.probe::{ Ordering }\nu8 main() { 0 }\n", "std.probe", probe);
    // renamed: only the new name is bound
    assert_eq!(d.errors().next().expect("an error").msg, "module 'std.probe' has no item named 'Ordering'");
    // `std.fs` uses `OpenFlags` of `sal.fs` without offering it
    let (_, d) = load("use std.fs::{ OpenFlags }\nu8 main() { 0 }\n");
    let e = d.errors().next().expect("an error");
    assert_eq!(e.hints(), vec!["import it from where it is declared: `use sal.fs::{ OpenFlags }`"]);
}

#[test]
fn private_imports_of_program_modules_are_shown_with_both_fixes() {
    let dir = std::env::temp_dir().join("oof-private-imports");
    let mut sources = Overlay::default();
    sources.set(dir.join("main.oof"), "use .geo::{ Point }\nu8 main() { 0 }\n".into());
    sources.set(dir.join("geo.oof"), "use .shapes::{ Point }\n".into());
    sources.set(dir.join("shapes.oof"), "@copy pub struct Point(i32 x)\n".into());
    let mut diags = Diags::default();
    let p = load_program_from(&dir.join("main.oof"), &sources, &mut diags);
    let e = diags.errors().next().expect("an error");
    assert_eq!(e.msg, "'Point' is imported by module 'src.geo' but not re-exported");
    let geo = p.module_named("src.geo").unwrap();
    assert_eq!(e.labels.len(), 1, "{:?}", e.labels);
    assert_eq!((e.labels[0].module, e.labels[0].msg.as_str()), (geo, "imported here without `pub`"));
    assert_eq!(&p.module(geo).source[e.labels[0].span.lo..e.labels[0].span.hi], "Point");
    assert_eq!(
        e.hints(),
        vec![
            "import it from where it is declared: `use src.shapes::{ Point }`",
            "or re-export it: make the import `pub use` in module 'src.geo'",
        ]
    );
    // with `pub use` it is accepted
    sources.set(dir.join("geo.oof"), "pub use .shapes::{ Point }\n".into());
    let mut diags = Diags::default();
    load_program_from(&dir.join("main.oof"), &sources, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
}

/// A module re-exported with `pub use` can be imported from the re-exporting module like an item.
#[test]
fn re_exported_modules_can_be_imported() {
    let dir = std::env::temp_dir().join("oof-re-exported-modules");
    let mut sources = Overlay::default();
    sources.set(dir.join("main.oof"), "use .geo::{ math }\nu8 main() { 0 }\n".into());
    sources.set(dir.join("geo.oof"), "pub use std.math\n".into());
    let mut diags = Diags::default();
    load_program_from(&dir.join("main.oof"), &sources, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
    // a private `use` of a module is not re-exported
    sources.set(dir.join("geo.oof"), "use std.math\n".into());
    let mut diags = Diags::default();
    load_program_from(&dir.join("main.oof"), &sources, &mut diags);
    let e = diags.errors().next().expect("an error");
    assert_eq!(e.msg, "'math' is imported by module 'src.geo' but not re-exported");
    assert_eq!(e.hints()[0], "import it from where it is declared: `use std.math`");
}

/// A program `app/main.oof` with the source `main`, depending on the library `greet` in `libs/greet` (`src/lib.oof`
/// re-exporting `Word` of `src/words.oof`, which uses `dep.color` if `color` is true), which declares the library
/// `color`; with the dependencies as given to the loader.
fn dependency_program(main: &str, color: bool) -> (PathBuf, Overlay, Dependencies) {
    let dir = std::env::temp_dir().join("oof-dependencies");
    let mut sources = Overlay::default();
    sources.set(dir.join("app/main.oof"), main.into());
    let greet = dir.join("libs/greet/src");
    sources.set(greet.join("lib.oof"), "pub use .words::{ Word }\npub use src.words\n".into());
    let words = if color { "use dep.color\n@copy pub struct Word(u32 len)\n" } else { "@copy pub struct Word(u32 len)\n" };
    sources.set(greet.join("words.oof"), words.into());
    sources.set(dir.join("libs/color/src/lib.oof"), "pub u32 RED = 1\n".into());
    let mut deps = Dependencies::default();
    deps.add(None, "greet", dir.join("libs/greet")).unwrap();
    deps.add(Some("greet"), "color", dir.join("libs/color")).unwrap();
    (dir.join("app/main.oof"), sources, deps)
}

fn load_with_dependencies(root: &FsPath, sources: &Overlay, deps: &Dependencies) -> (Program, Diags) {
    let mut diags = Diags::default();
    let p = load_program_with(root, deps, sources, PreludeModules::Used, &mut diags);
    (p, diags)
}

#[test]
fn dependency_paths_name_the_modules_of_libraries() {
    let main = "use dep.greet::{ Word }\nuse dep.greet.words\nu8 main() { 0 }\n";
    let (root, sources, deps) = dependency_program(main, true);
    let (p, d) = load_with_dependencies(&root, &sources, &deps);
    assert!(!d.has_errors(), "{:?}", d.list);
    for name in ["dep.greet", "dep.greet.words", "dep.color"] {
        let m = p.module_named(name).unwrap_or_else(|| panic!("{name} is not loaded"));
        assert!(!p.module(m).is_library(), "dependencies are user code");
    }
    assert!(matches!(p.lookup(p.root, "Word"), Some(Binding::Def(_))));
    // `.words` and `src.words` in the library name the same module
    assert_eq!(p.modules.iter().filter(|m| m.name == "dep.greet.words").count(), 1);
}

#[test]
fn dependency_errors() {
    let message = |main: &str, color: bool, deps: Option<Dependencies>| {
        let (root, sources, all) = dependency_program(main, color);
        let (_, d) = load_with_dependencies(&root, &sources, &deps.unwrap_or(all));
        let e = d.errors().next().expect("an error");
        (e.msg.clone(), e.hints().iter().map(|h| h.to_string()).collect::<Vec<_>>())
    };
    let (msg, hints) = message("use dep.gret\n", false, None);
    assert_eq!((msg.as_str(), hints), ("there is no dependency 'gret'", vec!["did you mean 'greet'?".to_string()]));
    let (msg, hints) = message("use dep.json\n", false, None);
    assert_eq!(msg, "there is no dependency 'json'");
    assert!(hints[0].contains("poof add") && hints[0].contains("--dep json=<dir>"), "{hints:?}");
    // `color` is a dependency of `greet`, not of the program
    let (msg, hints) = message("use dep.color\n", false, None);
    assert_eq!(msg, "'color' is not a dependency of the program");
    assert!(hints[0].contains("poof add"), "{hints:?}");
    // `greet` uses `color` without declaring it
    let mut undeclared = Dependencies::default();
    undeclared.add(None, "greet", std::env::temp_dir().join("oof-dependencies/libs/greet")).unwrap();
    undeclared.add(None, "color", std::env::temp_dir().join("oof-dependencies/libs/color")).unwrap();
    let (msg, hints) = message("use dep.greet\nuse dep.greet.words\n", true, Some(undeclared));
    assert_eq!(msg, "'color' is not a dependency of the package 'greet'");
    assert_eq!(hints, ["add 'color' to the [dependencies] of the poof.toml of 'greet'"]);
    assert_eq!(message("use dep.greet.nope\n", false, None).0, "the dependency 'greet' has no module 'dep.greet.nope'");
    let mut elsewhere = Dependencies::default();
    elsewhere.add(None, "greet", std::env::temp_dir().join("oof-dependencies/no-such-dir")).unwrap();
    let (msg, hints) = message("use dep.greet\n", false, Some(elsewhere));
    assert!(msg.starts_with("the dependency 'greet' has no root module '") && msg.ends_with("src/lib.oof'"), "{msg}");
    assert!(hints[0].contains("the directory of the library"), "{hints:?}");
}

#[test]
fn layers_use_only_lower_layers() {
    let d = load_with_library_module("use sal.probe\n", "sal.probe", "use std.io\n");
    let e = d.errors().next().expect("an error");
    assert_eq!(e.msg, "a module of 'sal' cannot use 'std.io'");
    assert_eq!(e.hints(), vec!["use only modules under cix, rt, sal"]);
    let d = load_with_library_module("use cix.probe\n", "cix.probe", "use sal.x\n");
    assert_eq!(d.errors().next().expect("an error").msg, "a module of 'cix' cannot use 'sal.x'");
    let d = load_with_library_module("use std.probe\n", "std.probe", "use src.main\n");
    assert_eq!(d.errors().next().expect("an error").msg, "a module of 'std' cannot use 'src.main'");
    let d = load_with_library_module("use std.probe\n", "std.probe", "use std.cmp\n");
    assert!(!d.has_errors(), "{:?}", d.list);
}

/// The runtime written in oof (`rt`, D-2026-12-22j) stands on `cix` and the C library only: `sal` and `std` build on
/// it, not the other way round.
#[test]
fn the_runtime_layer_lies_below_sal() {
    let d = load_with_library_module("use rt.probe\n", "rt.probe", "use sal.fs\n");
    let e = d.errors().next().expect("an error");
    assert_eq!(e.msg, "a module of 'rt' cannot use 'sal.fs'");
    assert_eq!(e.hints(), vec!["use only modules under cix, rt"]);
    let foreign = "use cix.arith\nextern \"C\" {\n    f64 strtod(#char text, #mut usize end)\n}\n";
    let d = load_with_library_module("use rt.probe\n", "rt.probe", foreign);
    assert!(!d.has_errors(), "{:?}", d.list);
    let d = load_with_library_module("use sal.probe\n", "sal.probe", "use rt.probe2\n");
    assert_eq!(d.errors().next().expect("an error").msg, "there is no module 'rt.probe2'");
}

/// Without a similar name, the error of an unknown library module lists the modules there are.
#[test]
fn an_unknown_library_module_lists_the_modules() {
    let (_, d) = load("use rt.serialization\n");
    let hints = d.errors().next().expect("an error").hints();
    assert_eq!(hints, ["check the module name; 'rt' has the modules rt.decimal, rt.fmt, rt.sys, rt.text"]);
}

/// `estd` left the compiler (D237): its libraries are dependencies from their own repository now.
#[test]
fn estd_paths_point_to_the_repository() {
    let (_, d) = load("use estd.tui.widgets::{ Block }\n");
    let e = d.errors().next().expect("an error");
    assert_eq!(e.msg, "estd moved to its own repository");
    assert_eq!(e.hints(), vec![
        "add it with `poof add git@github.com:koppiju/oof-cc-estd.git//tui`, then write `use dep.tui.widgets`"
    ]);
    assert_eq!(d.errors().count(), 1);
}

#[test]
fn std_declares_only_runtime_functions() {
    let ok = "extern \"C\" {\n    usize oofrt_text_len(#mut u8 t)\n}\n";
    assert!(!load_with_library_module("use std.probe\n", "std.probe", ok).has_errors());
    let bad = "extern \"C\" {\n    usize oofrt_text_len(#mut u8 t)\n    i32 getpid()\n}\n";
    let d = load_with_library_module("use std.probe\n", "std.probe", bad);
    let e = d.errors().next().expect("an error");
    assert_eq!(e.msg, "a module of 'std' cannot declare foreign functions");
    assert_eq!(&bad[e.span.lo..e.span.hi], "i32 getpid()");
    let d = load_with_library_module("use sal.probe\n", "sal.probe", bad);
    assert!(!d.has_errors(), "{:?}", d.list);
    let d = load_with_library_module("use cix.probe\n", "cix.probe", ok);
    assert_eq!(d.errors().next().expect("an error").msg, "a module of 'cix' cannot declare foreign functions");
}

#[test]
fn modules_are_named_after_their_files() {
    let mut files = Overlay::default();
    files.set(PathBuf::from("/p/examples/app.oof"), "use .geo.shapes\nuse src.app\nu8 main() { 0 }\n".into());
    files.set(PathBuf::from("/p/examples/geo/shapes.oof"), "@copy pub struct S(i32 x)\n".into());
    let mut diags = Diags::default();
    let p = load_program_from(FsPath::new("/p/examples/app.oof"), &files, &mut diags);
    assert!(!diags.has_errors(), "{:?}", diags.list);
    let names: Vec<(&str, &str)> = p.modules.iter().map(|m| (m.name.as_str(), m.display_name())).collect();
    // `use src.app` names the root module itself: it is loaded once
    assert_eq!(names[..3], [("src.app", "app"), ("src.geo.shapes", "geo.shapes"), ("std.prelude", "std.prelude")]);
    assert!(p.has_root());
    let missing = load_program_from(FsPath::new("/p/missing.oof"), &files, &mut diags);
    assert!(!missing.has_root());
}

/// The modules of the prelude a program loads: only those it uses a name or member of (with the modules they
/// build on), all of them on request.
#[test]
fn prelude_modules_are_loaded_when_used() {
    let loaded = |src: &str| {
        let (p, d) = load(src);
        assert!(!d.has_errors(), "{:?}", d.list);
        p.modules.iter().map(|m| m.name.clone()).collect::<Vec<_>>()
    };
    let io = ["std.io", "sal.console", "sal.fs", "sal.net"];
    let plain = loaded("u8 main() {\n x := 1\n 0\n}\n");
    assert!(!plain.iter().any(|m| io.contains(&m.as_str()) || m == "std.str"), "{plain:?}");
    // a call of a method of `Read` (resolved by the type checker later) loads it, a function of that name does not
    let call = |callee: &str| format!("u0 f(u32 x) {{\n mut [u8] out = []\n {callee}(&mut out)\n}}\nu8 main() {{ 0 }}\n");
    assert!(loaded(&call("x.read_to_end")).iter().any(|m| m == "std.io"));
    assert!(!loaded(&call("read_to_end")).iter().any(|m| m == "std.io"));
    let sink = "struct Sink(u32 n)\nimpl Write for Sink {\n usize mut.write([]u8 b) { b.len }\n}\n";
    assert!(loaded(&format!("{sink}u8 main() {{ 0 }}\n")).iter().any(|m| m == "std.io"), "the trait's name");
    assert!(loaded("u8 main() {\n t := \"a \".trim()\n 0\n}\n").iter().any(|m| m == "std.str"));
    let (p, _) = load("u8 main() { 0 }\n");
    assert!(p.deferred_prelude.iter().any(|m| m == "std.io"), "{:?}", p.deferred_prelude);
    let mut diags = Diags::default();
    let mut files = Overlay::default();
    files.set(PathBuf::from("/p/main.oof"), "u8 main() { 0 }\n".into());
    let all = load_program_with(FsPath::new("/p/main.oof"), &Dependencies::default(), &files, PreludeModules::All, &mut diags);
    assert!(all.deferred_prelude.is_empty() && io.iter().all(|m| all.module_named(m).is_some()));
}

#[test]
fn line_col_counts_lines_and_columns_from_one() {
    let (p, d) = load("u8 a() { 0 }\n\nu8 b() { 1 }\n");
    assert!(!d.has_errors(), "{:?}", d.list);
    let m = p.module(p.root);
    // the start, the newline that ends the first line, the empty line, the next line, and past the end
    assert_eq!(m.line_col(0), (1, 1));
    assert_eq!(m.line_col(12), (1, 13));
    assert_eq!(m.line_col(13), (2, 1));
    assert_eq!(m.line_col(17), (3, 4));
    assert_eq!(m.line_col(10_000), (4, 1));
}
