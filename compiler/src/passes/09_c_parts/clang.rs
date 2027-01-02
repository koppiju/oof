//! Compiling with clang, which builds every part of a program (the C support, the bridge, the IR module and the
//! runtime), and reading the frames and calls of the compiled functions for the stack bounds.
//!
//! **Frames.** clang reports the frame of every function it compiled (`-fstack-usage`); the calls are read from the
//! optimized IR itself: a source is optimized into IR first (`-S -emit-llvm`), then compiled without further IR
//! passes (`-disable-llvm-passes`), so the calls in that IR are the calls of the machine code (the code generator
//! inlines nothing; it may turn a large copy into a call of `memcpy`, which [`call_graph`] counts). An internal
//! function `oofll_f_N` of the LLVM backend and its C entry point `oof_f_N` count as one function of both frames: the
//! stack analysis knows the program's functions by their C names. A function local to its object (`static` in C,
//! `internal` in IR) is known as `<file>:<name>`, so that the copies of different objects stay apart.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::stack_usage::{Frames, POINTER_CALL};
use crate::utils::timing;

/// The compiler of every part of a program.
const CLANG: &str = "clang";

/// The environment variable that names another clang (`OOFC_CLANG`).
pub const CLANG_VAR: &str = "OOFC_CLANG";

/// The environment variables that add flags to every run of clang, past the check of [`super::user_flags`].
const HIDDEN_FLAGS_VARS: [&str; 2] = ["CCC_OVERRIDE_OPTIONS", "CLANG_CONFIG_PATH"];

/// Keeps `a * b + c` two operations, each rounded: with one instruction for both, the result would depend on the
/// processor and on whether the optimizer computes it (see [`super::user_flags`]).
const TWO_ROUNDINGS: &str = "-ffp-contract=off";

/// The flags of clang for C sources.
pub const C_FLAGS: [&str; 5] = ["-std=c11", "-O1", "-w", "-pthread", TWO_ROUNDINGS];

/// The flags of clang for IR.
pub const IR_FLAGS: [&str; 3] = ["-O1", "-Wno-override-module", TWO_ROUNDINGS];

/// The copies of a constant size up to which the code generator inlines `memcpy`/`memset` (x86-64: 8 stores of 16
/// bytes); larger ones may become calls of the C library.
const INLINE_COPY_BYTES: u64 = 128;

/// The bytes a call takes besides the callee's frame: clang's stack usage report leaves out the return address that
/// the call pushes (on x86-64; on targets with a link register the function saves it in its frame, and the extra
/// word only overestimates).
const RETURN_ADDRESS: u64 = 8;

/// The clang command (`$OOFC_CLANG`, default `clang`).
pub fn program() -> String {
    std::env::var(CLANG_VAR).ok().filter(|s| !s.trim().is_empty()).unwrap_or_else(|| CLANG.to_string())
}

/// A run of clang ([`program`]) that takes flags from its arguments only.
pub fn command() -> Command {
    let mut cmd = Command::new(program());
    for var in HIDDEN_FLAGS_VARS {
        cmd.env_remove(var);
    }
    cmd
}

/// One compilation by clang of a source (C or IR) into an object file.
#[derive(Debug, Clone)]
pub struct Job {
    pub source: PathBuf,
    /// the optimized IR, from which the object is compiled when the frames are read
    pub optimized: PathBuf,
    pub object: PathBuf,
    /// the flags before those of the build
    pub args: Vec<OsString>,
    /// the working directory of clang, against which the paths are named (the build's own if `None`)
    pub cwd: Option<PathBuf>,
}

impl Job {
    /// The stack usage report clang writes next to the object file.
    pub fn usage_path(&self) -> PathBuf {
        self.in_cwd(&self.object.with_extension("su"))
    }

    /// `path`, named relative to the build's working directory.
    pub fn in_cwd(&self, path: &Path) -> PathBuf {
        self.cwd.as_ref().map_or_else(|| path.to_path_buf(), |cwd| cwd.join(path))
    }

    /// clang with the arguments of the job, then `flags`, in the job's working directory.
    fn command(&self, args: &[OsString], flags: &[&str]) -> Command {
        let mut cmd = command();
        cmd.args(args).args(flags);
        if let Some(cwd) = &self.cwd {
            cmd.current_dir(cwd);
        }
        cmd
    }

    /// Compiles the source into the object with the flags of the build `flags` and reads the frames and calls of
    /// its functions ([`module_frames`]), through the optimized IR.
    pub fn compile(&self, flags: &[&str]) -> Result<Frames, String> {
        let name = self.source.file_name().map(|f| f.to_string_lossy().into_owned()).unwrap_or_default();
        let mut cmd = self.command(&self.args, flags);
        // the names keep the printed IR valid (clang 21 may print two values of a function under one discarded name)
        cmd.args(["-S", "-emit-llvm", "-fno-discard-value-names"]).arg(&self.source).arg("-o").arg(&self.optimized);
        timing::time(&format!("clang optimize {name}"), || run(&mut cmd))?;
        let usage = self.usage_path();
        let _ = std::fs::remove_file(&usage);
        let ir_flags: Vec<OsString> = IR_FLAGS.iter().map(Into::into).collect();
        let mut cmd = self.command(&ir_flags, flags);
        cmd.args(["-Xclang", "-disable-llvm-passes", "-fstack-usage", "-c"]).arg(&self.optimized).arg("-o").arg(&self.object);
        timing::time(&format!("clang {name}"), || run(&mut cmd))?;
        let read = |p: &Path| std::fs::read_to_string(p).map_err(|e| format!("cannot read {}: {e}", p.display()));
        // clang writes no report for a source without functions
        let usage = if usage.exists() { read(&usage)? } else { String::new() };
        Ok(module_frames(&usage, &read(&self.in_cwd(&self.optimized))?))
    }
}

/// Runs a compiler command; its output is the error if it fails.
pub fn run(cmd: &mut Command) -> Result<(), String> {
    let output = cmd.output().map_err(|e| format!("cannot run `{}`: {e}", cmd.get_program().to_string_lossy()))?;
    if output.status.success() {
        return Ok(());
    }
    Err(format!(
        "`{}` failed ({}):\n{}{}",
        cmd.get_program().to_string_lossy(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    ))
}

/// The name the stack analysis knows a function of the program by: the C name `oof_f_N` for an internal function
/// `oofll_f_N` of the LLVM backend (which its C entry point calls).
fn c_name(name: &str) -> String {
    match name.strip_prefix("oofll_f_") {
        Some(n) => format!("oof_f_{n}"),
        None => name.to_string(),
    }
}

/// The frames of an object from clang's stack usage report (`file:function<TAB>bytes<TAB>kind` per function) and
/// the calls in its optimized IR `ir`; each frame includes the return address (see [`RETURN_ADDRESS`]). An exported
/// runtime function (`@export`, an alias of its IR function) is a node of no frame of its own that calls the IR
/// function: the runtime library's definition of the same symbol (`llvm::runtime_library`) adds its call to that
/// node, so the bound covers whichever of the two the linker keeps.
pub fn module_frames(usage: &str, ir: &str) -> Frames {
    let graph = call_graph(ir);
    let mut frames = Frames::default();
    // the file clang names the functions of the object by (one for all of them)
    let object_file = usage.lines().find_map(|line| line.split('\t').next()?.rsplit_once(':')).map_or("", |(file, _)| file);
    for (alias, target) in aliases(ir) {
        frames.add(&alias, Some(0), false, [graph.node_name(object_file, &target)]);
    }
    for line in usage.lines() {
        let mut fields = line.split('\t');
        let (Some(node), Some(bytes), kind) = (fields.next(), fields.next(), fields.next().unwrap_or("")) else { continue };
        let (file, name) = node.rsplit_once(':').unwrap_or(("", node));
        let node_name = |name: &str| graph.node_name(file, name);
        let dynamic = kind.contains("dynamic") && !kind.contains("bounded");
        let node = node_name(name);
        let calls = graph.calls.iter().filter(|(caller, _)| caller == name);
        // the call of an internal function by its C entry point is no call of the merged function itself
        let entry_call = |c: &String| c != name && node_name(c) == node;
        let callees: Vec<String> = calls.flat_map(|(_, c)| c.iter().filter(|c| !entry_call(c)).map(|c| node_name(c))).collect();
        let bytes = bytes.trim().parse::<u64>().ok().map(|b| b + RETURN_ADDRESS);
        frames.add(&node, bytes, dynamic, callees);
    }
    frames
}

/// The aliases the IR `ir` defines (`@sym = [weak] hidden alias <type>, ptr @target`), with their targets.
fn aliases(ir: &str) -> Vec<(String, String)> {
    ir.lines()
        .filter_map(|line| {
            let (name, rest) = line.strip_prefix('@')?.split_once(" = ")?;
            let target = rest.contains("alias ").then(|| rest.rsplit_once(", ptr @"))??.1;
            Some((symbol(name), symbol(target)))
        })
        .collect()
}

/// The calls of the functions defined in an IR module, and which of them are local to it.
#[derive(Debug, Default)]
struct CallGraph {
    /// every defined function with the functions it calls by name, [`POINTER_CALL`] for a call through a pointer,
    /// and `memcpy`/`memset` for copies the code generator may not inline
    calls: Vec<(String, Vec<String>)>,
    /// the functions with internal or private linkage
    local: std::collections::BTreeSet<String>,
}

impl CallGraph {
    /// The node of the function `name` of the object compiled from `file`: `<file>:<name>` if it is local to the
    /// object, otherwise its C name.
    fn node_name(&self, file: &str, name: &str) -> String {
        if self.local.contains(name) { format!("{file}:{name}") } else { c_name(name) }
    }
}

/// The call graph of the IR `ir`.
fn call_graph(ir: &str) -> CallGraph {
    let mut graph = CallGraph::default();
    for line in ir.lines() {
        if let Some(rest) = line.strip_prefix("define ") {
            let Some(at) = rest.find(" @") else { continue };
            let name = symbol(&rest[at + 2..]);
            if rest.starts_with("internal ") || rest.starts_with("private ") {
                graph.local.insert(name.clone());
            }
            graph.calls.push((name, Vec::new()));
            continue;
        }
        let Some((_, callees)) = graph.calls.last_mut() else { continue };
        let trimmed = line.trim_start();
        let call = match trimmed.strip_prefix("call ") {
            Some(rest) => rest,
            None => match line.find(" call ") {
                Some(i) => &line[i + 6..],
                None => continue,
            },
        };
        match callee(call) {
            Some(Callee::Named(name)) => match name.strip_prefix("llvm.") {
                Some(intrinsic) if ["memcpy", "memmove", "memset"].iter().any(|m| intrinsic.starts_with(m)) => {
                    if large_copy(call) {
                        callees.push(intrinsic.split('.').next().unwrap_or("memcpy").to_string());
                    }
                }
                Some(_) => {}
                None => callees.push(name),
            },
            Some(Callee::Pointer) => callees.push(POINTER_CALL.to_string()),
            None => {}
        }
    }
    graph
}

/// The target of a call instruction.
enum Callee {
    Named(String),
    Pointer,
}

/// The target of the call whose text (after `call `) is `call`: the first global or local name followed by the
/// argument list (the result type may be a function type with a parenthesized parameter list of its own).
fn callee(call: &str) -> Option<Callee> {
    let bytes = call.as_bytes();
    for (i, c) in call.char_indices() {
        if c != '@' && c != '%' {
            continue;
        }
        let name = symbol(&call[i + 1..]);
        let quoted = usize::from(call[i + 1..].starts_with('"')) * 2;
        if bytes.get(i + 1 + name.len() + quoted) == Some(&b'(') {
            return Some(if c == '@' { Callee::Named(name) } else { Callee::Pointer });
        }
    }
    None
}

/// The symbol at the start of `text` (after `@`): a bare name, or a quoted one.
fn symbol(text: &str) -> String {
    if let Some(quoted) = text.strip_prefix('"') {
        return quoted.split('"').next().unwrap_or_default().to_string();
    }
    text.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$'))).next().unwrap_or_default().to_string()
}

/// Whether the arguments of a call of `llvm.memcpy`/`memset` (from the callee on) copy a size that is not a constant
/// up to [`INLINE_COPY_BYTES`].
fn large_copy(call: &str) -> bool {
    let size = call.split("i64 ").nth(1).and_then(|s| s.split([',', ')']).next());
    !size.and_then(|s| s.trim().parse::<u64>().ok()).is_some_and(|n| n <= INLINE_COPY_BYTES)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::c_parts::stack_usage::{StackNeeds, Symbols};

    const IR: &str = "\
define hidden i64 @oof_f_1(i64 %a0) #0 {
  %t1 = call i64 @oof_f_2(i64 %a0)
  tail call void @oofll_f_3(ptr %x)
  call void %fp()
  %t2 = call i32 (ptr, ...) @printf(ptr @fmt)
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %b, i64 16, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %b, i64 4096, i1 false)
  call void @helper()
  ret i64 %t1
}
define hidden void @oofll_f_3(ptr %x) {
  ret void
}
define internal void @helper() {
  ret void
}
";

    #[test]
    fn the_call_graph_names_the_callees_and_large_copies() {
        let graph = call_graph(IR);
        assert_eq!(graph.calls.len(), 3);
        assert_eq!(graph.calls[0].0, "oof_f_1");
        assert_eq!(graph.calls[0].1, ["oof_f_2", "oofll_f_3", POINTER_CALL, "printf", "memcpy", "helper"]);
        assert!(graph.calls[1].1.is_empty());
        assert_eq!(graph.local.iter().collect::<Vec<_>>(), ["helper"]);
    }

    #[test]
    fn internal_functions_count_as_their_c_entry_points() {
        let frames = module_frames("oof_program.opt.ll:oof_f_1\t32\tstatic\noof_program.opt.ll:oofll_f_3\t16\tstatic\n", IR);
        assert!(!frames.is_empty());
        assert_eq!(c_name("oofll_f_3"), "oof_f_3");
    }

    #[test]
    fn an_exported_function_is_a_node_that_calls_its_ir_function() {
        let ir = format!("@oofrt_probe = weak hidden alias i64 (i64), ptr @oofll_f_3\n{IR}");
        assert_eq!(aliases(&ir), [("oofrt_probe".to_string(), "oofll_f_3".to_string())]);
        let mut frames = module_frames("oof_program.opt.ll:oofll_f_3\t16\tstatic\n", &ir);
        let symbols = Symbols::default();
        assert_eq!(StackNeeds::new(&frames, &symbols).of("oofrt_probe"), Ok(16 + RETURN_ADDRESS));
        // the runtime library's definition, an alias of a function local to its object, adds that function's frame
        let library = format!("@oofrt_probe = hidden alias void (), ptr @helper\n{IR}");
        let library = module_frames("rt_library.opt.ll:helper\t40\tstatic\n", &library);
        assert!(library.text().contains("oofrt_probe\t0\tstatic\trt_library.opt.ll:helper"), "{}", library.text());
        frames.extend(library);
        assert_eq!(StackNeeds::new(&frames, &symbols).of("oofrt_probe"), Ok(40 + RETURN_ADDRESS));
    }

    #[test]
    fn frames_include_the_return_address() {
        let frames = module_frames("oof_program.opt.ll:oofll_f_3\t16\tstatic\n", IR);
        let symbols = Symbols::default();
        assert_eq!(StackNeeds::new(&frames, &symbols).of("oof_f_3"), Ok(16 + RETURN_ADDRESS));
    }

    #[test]
    fn local_functions_are_known_by_their_file() {
        let usage = "a.opt.ll:oof_f_1\t32\tstatic\na.opt.ll:helper\t40\tstatic\n";
        let frames = module_frames(usage, IR);
        let other = module_frames("b.opt.ll:helper\t1000\tstatic\n", IR);
        let mut all = frames.clone();
        all.extend(other);
        let symbols = Symbols::default();
        // the call of `helper` in `a` needs a's copy, not b's
        let alone = StackNeeds::new(&frames, &symbols).of("oof_f_1");
        assert_eq!(StackNeeds::new(&all, &symbols).of("oof_f_1"), alone);
        // a function asked for by its name needs the most of its copies
        assert_eq!(StackNeeds::new(&all, &symbols).of("helper"), Ok(1000 + RETURN_ADDRESS));
    }
}
