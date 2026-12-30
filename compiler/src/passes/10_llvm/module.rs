//! The IR module: the function definitions, the declarations of what they call and name (functions and data of the
//! C parts, the runtime's wrappers in the bridge) and the constants of the messages they pass.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;

use super::ir::{AbiScalar, c_string, global};
use crate::passes::c_parts::partition;

/// The target the module is compiled for (clang overrides it with the host's, which the C parts use).
const TARGET: &str = "target triple = \"x86_64-pc-linux-gnu\"\n";

/// The intrinsics every module may call.
const INTRINSICS: &str = "\
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare ptr @llvm.frameaddress.p0(i32)
";

/// A function the module calls but does not define: its result (none for `void`) and parameters as the C ABI passes
/// them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Callee {
    pub(crate) ret: Option<AbiScalar>,
    pub(crate) params: Vec<AbiScalar>,
    /// it does not return (`oofrt_panic`)
    pub(crate) noreturn: bool,
}

impl Callee {
    /// The `declare` line of the function `name`.
    fn declaration(&self, name: &str) -> String {
        let ret = self.ret.map_or_else(|| "void".to_string(), AbiScalar::ret);
        let params: Vec<String> = self.params.iter().map(|p| p.param()).collect();
        let attrs = if self.noreturn { " noreturn" } else { "" };
        format!("declare {ret} {}({}){attrs}\n", global(name), params.join(", "))
    }
}

/// A function defined in the module.
#[derive(Debug, Clone)]
struct Function {
    /// its `declare` line, by which the other parts of a split module call it ([`Module::parts`])
    declaration: String,
    /// its definition
    text: String,
}

/// The IR module being generated.
#[derive(Debug, Clone, Default)]
pub(crate) struct Module {
    /// the definitions of the functions, in generation order
    functions: Vec<Function>,
    /// the names of the functions defined
    defined: std::collections::HashSet<String>,
    /// the functions declared, by name
    declared: BTreeMap<String, Callee>,
    /// the data of the C parts named, by name (`external` globals): whether it is thread-local
    data: BTreeMap<String, bool>,
    /// the declarations of the intrinsics called beyond [`INTRINSICS`]
    intrinsics: std::collections::BTreeSet<String>,
    /// the message constants, by their bytes
    strings: HashMap<Vec<u8>, String>,
    string_defs: String,
}

impl Module {
    /// Adds the definition `text` of the function `name`, which other modules declare with `declaration`.
    pub(crate) fn define(&mut self, name: &str, declaration: String, text: String) {
        self.defined.insert(name.to_string());
        self.functions.push(Function { declaration, text });
    }

    /// Records that the module defines `name` besides its functions (the alias of an exported function), so that no
    /// part declares it as a function of the C parts.
    pub(crate) fn mark_defined(&mut self, name: &str) {
        self.defined.insert(name.to_string());
    }

    /// Declares the function `name` (once) with the signature `callee`; returns its LLVM name.
    pub(crate) fn declare(&mut self, name: &str, callee: Callee) -> String {
        self.declared.entry(name.to_string()).or_insert(callee);
        global(name)
    }

    /// The signature `name` was declared with.
    pub(crate) fn declared(&self, name: &str) -> Option<&Callee> {
        self.declared.get(name)
    }

    /// Declares an intrinsic (its whole `declare` line), once.
    pub(crate) fn intrinsic(&mut self, declaration: &str) {
        self.intrinsics.insert(declaration.to_string());
    }

    /// Declares the global object `name` of the C parts (once); returns its LLVM name.
    pub(crate) fn data(&mut self, name: &str, thread_local: bool) -> String {
        self.data.entry(name.to_string()).or_insert(thread_local);
        global(name)
    }

    /// The name of a private constant holding `bytes` with a terminating zero (a C string).
    pub(crate) fn c_str(&mut self, bytes: &[u8]) -> String {
        if let Some(name) = self.strings.get(bytes) {
            return name.clone();
        }
        let name = format!("@.str.{}", self.strings.len());
        let _ = writeln!(
            self.string_defs,
            "{name} = private unnamed_addr constant [{} x i8] {}, align 1",
            bytes.len() + 1,
            c_string(bytes)
        );
        self.strings.insert(bytes.to_vec(), name.clone());
        name
    }

    /// The size of the functions' code in bytes, which decides how many parts the module is compiled in.
    pub(crate) fn size(&self) -> usize {
        self.functions.iter().map(|f| f.text.len()).sum()
    }

    /// The text of the module.
    pub(crate) fn text(&self) -> String {
        self.parts(1).remove(0)
    }

    /// The text of the module split into `count` modules (at least one): the functions are distributed in
    /// contiguous runs of about equal size (as the C parts are split into units, `c_parts::partition`); every part
    /// declares what it uses of the C parts and the functions defined in the other parts.
    pub(crate) fn parts(&self, count: usize) -> Vec<String> {
        let sizes: Vec<usize> = self.functions.iter().map(|f| f.text.len()).collect();
        let owners = without_empty_parts(&partition(&sizes, 0, count));
        let count = owners.last().map_or(1, |&last| last + 1);
        (0..count).map(|part| self.part(&owners, part)).collect()
    }

    /// The text of the part `part` of the module, whose functions belong to the parts `owners`.
    fn part(&self, owners: &[usize], part: usize) -> String {
        let mut out = String::from("; generated by oofc\n");
        out.push_str(TARGET);
        out.push('\n');
        out.push_str(&self.string_defs);
        for (name, thread_local) in &self.data {
            // A thread-local variable is not declared hidden (its definition is): LLVM would name it in the object
            // file even if no use of it is left after the optimizations, but then as an ordinary symbol, which the
            // linker rejects. `dso_local` gives the same access code.
            let kind = if *thread_local { "dso_local thread_local" } else { "hidden" };
            let _ = writeln!(out, "{} = external {kind} global [0 x i8]", global(name));
        }
        out.push('\n');
        out.push_str(INTRINSICS);
        for declaration in &self.intrinsics {
            let _ = writeln!(out, "{declaration}");
        }
        for (name, callee) in &self.declared {
            if !self.defined.contains(name) {
                out.push_str(&callee.declaration(name));
            }
        }
        let (own, others): (Vec<_>, Vec<_>) = self.functions.iter().zip(owners).partition(|(_, owner)| **owner == part);
        for (f, _) in others {
            let _ = writeln!(out, "{}", f.declaration);
        }
        for (f, _) in own {
            out.push('\n');
            out.push_str(&f.text);
        }
        // the weights of the branches to panics and to the growth of an array: they are cold
        out.push_str("\n!0 = !{!\"branch_weights\", i32 1, i32 2000}\n");
        // what the loops that repeat a value ask for (`body/bulk.rs`): `-O1` vectorizes no others (1 and 2 belong to the
        // debug information)
        out.push_str("!3 = distinct !{!3, !4}\n!4 = !{!\"llvm.loop.vectorize.enable\", i1 true}\n");
        out
    }
}

/// The parts `owners` (non-decreasing, from [`partition`]) numbered without gaps: more parts than functions leave
/// some empty.
fn without_empty_parts(owners: &[usize]) -> Vec<usize> {
    let mut dense = Vec::with_capacity(owners.len());
    for (i, owner) in owners.iter().enumerate() {
        let previous = dense.last().copied();
        dense.push(match previous {
            Some(p) if owners[i - 1] == *owner => p,
            Some(p) => p + 1,
            None => 0,
        });
    }
    dense
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module with the functions `names`, each of which calls the next one.
    fn chain(names: &[&str]) -> Module {
        let mut module = Module::default();
        for (i, name) in names.iter().enumerate() {
            let call = names.get(i + 1).map(|next| format!("  call void @{next}()\n")).unwrap_or_default();
            module.define(name, format!("declare hidden void @{name}()"), format!("define hidden void @{name}() {{\n{call}  ret void\n}}\n"));
        }
        module
    }

    #[test]
    fn one_part_declares_none_of_its_functions() {
        let text = chain(&["f", "g"]).text();
        assert!(text.contains("define hidden void @f()") && text.contains("define hidden void @g()"), "{text}");
        assert!(!text.contains("declare hidden void @g()"), "{text}");
    }

    #[test]
    fn each_part_declares_the_functions_of_the_others() {
        let parts = chain(&["f", "g", "h", "k"]).parts(2);
        assert_eq!(parts.len(), 2);
        assert!(parts[0].contains("define hidden void @f()") && parts[0].contains("declare hidden void @h()"), "{}", parts[0]);
        assert!(parts[1].contains("define hidden void @h()") && parts[1].contains("declare hidden void @g()"), "{}", parts[1]);
        assert!(!parts[1].contains("declare hidden void @h()"), "{}", parts[1]);
    }

    #[test]
    fn thread_locals_are_not_declared_hidden() {
        let mut module = Module::default();
        module.data("oof_g_1", true);
        module.data("oof_g_2", false);
        let text = module.text();
        assert!(text.contains("@oof_g_1 = external dso_local thread_local global [0 x i8]"), "{text}");
        assert!(text.contains("@oof_g_2 = external hidden global [0 x i8]"), "{text}");
    }

    #[test]
    fn a_module_has_at_most_one_part_per_function() {
        assert_eq!(chain(&["f", "g"]).parts(8).len(), 2);
        assert_eq!(Module::default().parts(4).len(), 1, "an empty module is one part");
    }
}
