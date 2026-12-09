//! Debugging (D245): debug information of `oofc build -g` (the LLVM backend) and the debugger support
//! (`src/runtime/debug/`, `oofc debug-support`).
//!
//! The DWARF is checked with `llvm-dwarfdump` (the one next to `clang`); lldb and gdb run scripted sessions on the
//! programs of `tests/debugging/`. Each test is skipped (with a note on stderr) when its tool is missing or does not
//! start.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// The directory of the test programs.
const PROGRAMS: &str = "tests/debugging";

/// The build directory of these tests.
fn out_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("debugging");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Runs `oofc` with `args`: its exit code, stdout and stderr.
fn oofc(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_oofc")).args(args).output().expect("failed to run the compiler");
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    (out.status.code(), text(&out.stdout), text(&out.stderr))
}

/// The executable of `tests/debugging/<name>.oof` built with `-g` (once per test process).
fn debug_build(name: &str) -> PathBuf {
    static BUILT: OnceLock<std::sync::Mutex<BTreeSet<String>>> = OnceLock::new();
    let exe = out_dir().join(format!("{name}-g"));
    let mut built = BUILT.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner());
    if built.insert(name.to_string()) {
        let source = format!("{PROGRAMS}/{name}.oof");
        let (code, _, stderr) = oofc(&["build", &source, "-g", "-o", exe.to_str().unwrap()]);
        assert_eq!(code, Some(0), "{stderr}");
    }
    exe
}

/// Whether `program --version` runs (a debugger linked against a missing library does not); prints why a test is
/// skipped otherwise.
fn available(program: &str) -> bool {
    let ok = Command::new(program).arg("--version").output().is_ok_and(|o| o.status.success());
    if !ok {
        eprintln!("note: `{program}` is missing or does not start; skipping");
    }
    ok
}

/// `llvm-dwarfdump` of the clang the LLVM backend uses (an older one may not read its DWARF 5), if there is one.
fn dwarfdump() -> Option<PathBuf> {
    let clang = std::env::var("OOFC_CLANG").unwrap_or_else(|_| "clang".to_string());
    let path = Command::new("sh").arg("-c").arg(format!("command -v {clang}")).output().ok()?;
    let clang = PathBuf::from(String::from_utf8_lossy(&path.stdout).trim());
    let dump = clang.canonicalize().ok()?.parent()?.join("llvm-dwarfdump");
    if available(dump.to_str()?) { Some(dump) } else { None }
}

/// The (file name, line) rows of the line tables of `exe`.
fn line_rows(dump: &Path, exe: &Path) -> BTreeSet<(String, u32)> {
    let out = Command::new(dump).arg("--debug-line").arg(exe).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let mut rows = BTreeSet::new();
    let (mut files, mut index): (Vec<(String, String)>, String) = (Vec::new(), String::new());
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("debug_line[") {
            files.clear();
        } else if let Some(rest) = trimmed.strip_prefix("file_names[") {
            index = rest.split(']').next().unwrap_or("").trim().to_string();
        } else if let Some(name) = trimmed.strip_prefix("name: ") {
            files.push((index.clone(), name.trim_matches('"').to_string()));
        } else if trimmed.starts_with("0x") {
            let fields: Vec<&str> = trimmed.split_whitespace().collect();
            let line = fields.get(1).and_then(|l| l.parse().ok());
            let file = fields.get(3).and_then(|f| files.iter().find(|(i, _)| i == f));
            if let (Some(line), Some((_, name))) = (line, file) {
                rows.insert((name.clone(), line));
            }
        }
    }
    rows
}

#[test]
fn the_line_table_maps_the_code_to_the_oof_lines() {
    let Some(dump) = dwarfdump() else { return };
    let rows = line_rows(&dump, &debug_build("locals"));
    for line in [14, 16, 22, 24, 28, 30] {
        assert!(rows.contains(&("locals.oof".to_string(), line)), "no code at locals.oof:{line}: {rows:?}");
    }
    // the C parts are compiled with debug information too
    assert!(rows.iter().any(|(file, _)| file.ends_with(".c")), "{rows:?}");
}

#[test]
fn the_variables_have_their_names_and_oof_types() {
    let Some(dump) = dwarfdump() else { return };
    let exe = debug_build("locals");
    let out = Command::new(&dump).args(["--debug-info", "--name=name", "--name=nums", "--name=maybe", "--name=p"])
        .args(["--name=s", "--name=xs", "--name=total"])
        .arg(&exe)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    for (variable, ty) in [("name", "[char]"), ("nums", "[u32]"), ("maybe", "?u32"), ("p", "Point"), ("s", "Shape")]
        .into_iter()
        .chain([("xs", "[]u32"), ("total", "u32")])
    {
        let declared = text.split("DW_AT_name\t(\"").skip(1).any(|d| {
            d.starts_with(&format!("{variable}\")")) && d.contains("locals.oof") && d.contains(&format!("\"{ty}\")"))
        });
        assert!(declared, "`{variable}` of type `{ty}` is not described:\n{text}");
    }
    let types = Command::new(&dump).args(["--debug-info", "--name=Shape", "-c"]).arg(&exe).output().unwrap();
    let shape = String::from_utf8_lossy(&types.stdout);
    for part in ["\"tag\"", "\"u\""] {
        assert!(shape.contains(part), "the enum lacks {part}:\n{shape}");
    }
}

#[test]
fn debug_information_changes_neither_the_program_nor_the_report() {
    let programs = ["ownership_parents", "catch_else_chains", "user_interp", "dlist"];
    for program in programs {
        let source = format!("tests/programs/{program}.oof");
        let run = |flags: &[&str], suffix: &str| {
            let exe = out_dir().join(format!("{program}-{suffix}"));
            let mut args = vec!["build", source.as_str(), "--report=json", "-o", exe.to_str().unwrap()];
            args.extend(flags);
            let (code, report, stderr) = oofc(&args);
            assert_eq!(code, Some(0), "{program} {flags:?}: {stderr}");
            let out = Command::new(&exe).output().unwrap();
            (without_stack_bytes(&report), out.status.code(), out.stdout)
        };
        let plain = run(&["--backend=llvm"], "llvm");
        let debug = run(&["-g"], "g");
        assert!(plain == debug, "{program}: debug information changed the program or its report");
    }
}

/// The JSON report without the sizes of the stack bounds (`bytes`, `reserve`), which depend on the frames
/// (unoptimized with `-g`).
fn without_stack_bytes(report: &str) -> serde_json::Value {
    fn strip(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(map) => {
                map.retain(|key, _| key != "bytes" && key != "reserve");
                map.values_mut().for_each(strip);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut value = serde_json::from_str(report).expect("a JSON report");
    strip(&mut value);
    value
}

#[test]
fn debugging_needs_the_llvm_backend() {
    let (code, _, stderr) = oofc(&["build", "tests/debugging/locals.oof", "-g", "--backend=c", "-o", "/dev/null"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("debugging needs the LLVM backend"), "{stderr}");
}

#[test]
fn debug_support_writes_the_scripts() {
    let (code, stdout, stderr) = oofc(&["debug-support", "--print-path"]);
    assert_eq!(code, Some(0), "{stderr}");
    let dir = PathBuf::from(stdout.trim());
    for script in ["oof_core.py", "oof_lldb.py", "oof_gdb.py"] {
        assert!(dir.join(script).is_file(), "{script} in {}", dir.display());
    }
    let (code, stdout, _) = oofc(&["debug-support", "--lldb-commands"]);
    assert_eq!(code, Some(0));
    assert!(stdout.contains("command script import") && stdout.contains("oof-break-panics"), "{stdout}");
    assert_eq!(oofc(&["debug-support"]).0, Some(2));
}

#[test]
fn the_formatters_show_oof_values() {
    if !available("python3") {
        return;
    }
    let out = Command::new("python3")
        .args(["-B", "-m", "unittest", "-q", "test_oof_core"])
        .current_dir("src/runtime/debug")
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// The directory of the debugger support (`oofc debug-support --print-path`).
fn support_dir() -> String {
    oofc(&["debug-support", "--print-path"]).1.trim().to_string()
}

/// Runs lldb in batch mode on `exe` with the oof support and the commands `commands`; its output.
fn lldb(exe: &Path, commands: &[&str]) -> String {
    let mut cmd = Command::new("lldb");
    cmd.arg("-b").arg("-o").arg(format!("command script import \"{}/oof_lldb.py\"", support_dir()));
    for c in commands {
        cmd.arg("-o").arg(c);
    }
    let out = cmd.arg(exe).output().unwrap();
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

#[test]
fn lldb_stops_at_oof_lines_and_shows_oof_values() {
    if !available("lldb") {
        return;
    }
    let out = lldb(&debug_build("locals"), &["b locals.oof:30", "run", "frame variable", "next", "frame info", "kill"]);
    assert!(out.contains("locals.oof:30"), "the breakpoint is not hit:\n{out}");
    let values = ["name = \"oof\"", "nums = len=4", "maybe = some(7)", "nothing = none", "s = Rect(w: 2, h: 3)"];
    for shown in values.into_iter().chain(["t = 10"]) {
        assert!(out.contains(shown), "lldb does not show `{shown}`:\n{out}");
    }
    // a `match` on a place has no code of its own: the next stop is the test of its first arm
    assert!(out.contains("locals.oof:32"), "`next` does not step to the next line:\n{out}");
}

#[test]
fn lldb_stops_at_the_oof_line_of_a_failed_check() {
    if !available("lldb") {
        return;
    }
    let out = lldb(&debug_build("panic"), &["oof-break-panics", "run", "frame info", "kill"]);
    assert!(out.contains("panic.oof:7"), "the panic does not stop at the failing index:\n{out}");
}

/// Runs gdb in batch mode on `exe` with the oof support and the commands `commands`; its output.
fn gdb(exe: &Path, commands: &[&str]) -> String {
    let mut cmd = Command::new("gdb");
    cmd.args(["-batch", "-nx", "-ex"]).arg(format!("source {}/oof_gdb.py", support_dir()));
    for c in commands {
        cmd.arg("-ex").arg(c);
    }
    let out = cmd.arg(exe).output().unwrap();
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

#[test]
fn gdb_stops_at_oof_lines_and_shows_oof_values() {
    if !available("gdb") {
        return;
    }
    let out = gdb(&debug_build("locals"), &["break locals.oof:30", "run", "info locals", "next", "frame", "kill"]);
    assert!(out.contains("locals.oof:30"), "the breakpoint is not hit:\n{out}");
    for shown in ["name = \"oof\"", "maybe = some(7)", "nothing = none", "s = Rect(w: 2, h: 3)", "t = 10"] {
        assert!(out.contains(shown), "gdb does not show `{shown}`:\n{out}");
    }
    assert!(out.contains("\n32\t"), "`next` does not step to the next line:\n{out}");
}

#[test]
fn gdb_stops_at_the_oof_line_of_a_failed_check() {
    if !available("gdb") {
        return;
    }
    let out = gdb(&debug_build("panic"), &["oof-break-panics", "run", "frame", "kill"]);
    assert!(out.contains("panic.oof:7"), "the panic does not stop at the failing index:\n{out}");
}
