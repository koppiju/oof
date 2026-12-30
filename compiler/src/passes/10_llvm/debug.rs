//! Debug information (D245): DWARF metadata for the IR module, so that lldb and gdb step through the `.oof` lines
//! and show the variables with their oof types.
//!
//! - one `!DICompileUnit` for the module and a `!DIFile` per source file (`DebugInfo::file`);
//! - a `!DISubprogram` per function (named like the item, `linkageName` the symbol);
//! - a `!DILocation` on every instruction of a body: the line and column of the origin of the MIR statement (or
//!   terminator) it belongs to, the function's own line for the code before the first statement;
//! - a `#dbg_declare` record (LLVM's debug records, which clang 21 reads) for every local declared in the source and
//!   every parameter, at the address of its storage (`names` gives the names, the same for every build);
//! - DWARF types named as oof writes them (`types.rs`): scalars, structs with their fields, enums as a struct of
//!   the tag (an enumeration of the variant names) and a union of the payloads, growable arrays, slices, optionals,
//!   results, links and owners as pointers to their targets. The pretty printers (`src/runtime/debug/`) show them
//!   as oof values.
//!
//! The C parts of the program (glue, bridge, runtime) are compiled with `-g` and carry the C compiler's line tables.
//! Debug information adds no instruction: the program and its report are the same with and without it.

pub(crate) mod names;
mod types;

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::Path;

use super::body::FnLl;
use super::{Ll, ir};
use crate::datastructures::ir::mir::Origin;
use crate::datastructures::types::def::ModuleId;
use crate::passes::c_parts::Cx;
use crate::utils::items;

pub(crate) use self::types::DiTypes;

/// Where the code of a function is in the debug information: its subprogram and its file.
#[derive(Debug, Clone)]
pub(crate) struct Scope {
    pub(crate) subprogram: Md,
    pub(crate) file: Md,
}

impl Ll<'_, '_> {
    /// With debug information: the subprogram of the function `f` defined as `symbol`; the code before the first
    /// statement is located at the function's line. Declares the variables of the function (`names`) at their
    /// storage.
    pub(crate) fn debug_function(&mut self, f: &mut FnLl, symbol: &str) {
        let Some(debug) = &mut self.debug else { return };
        let file = debug.file(self.cx, f.module);
        let (_, line, column) = self.cx.location(f.module, f.body.span.lo);
        let name = items::item_path(self.cx.program, f.body.owner);
        let debug = self.debug.as_mut().expect("checked above");
        let subprogram = debug.subprogram(&name, symbol, &file, line);
        f.b.location = Some(debug.location(line, column, &subprogram));
        f.scope = Some(Scope { subprogram, file });
        self.declare_variables(f);
    }

    /// Declares the locals of `f` that the source names (the parameters with their positions) at their storage.
    fn declare_variables(&mut self, f: &mut FnLl) {
        let Some(scope) = f.scope.clone() else { return };
        for (i, name) in names::local_names(f.body).into_iter().enumerate() {
            let local = crate::datastructures::ir::mir::Local(i as u32);
            let (Some(name), Some(addr)) = (name, f.local(local).cloned()) else { continue };
            let decl = f.body.local(local);
            let Some(ty) = self.di_type(decl.ty) else { continue };
            let (_, line, column) = self.cx.location(f.module, decl.span.lo);
            let arg = (1..=f.body.arg_count).contains(&i).then_some(i);
            let debug = self.debug.as_mut().expect("a scope only with debug information");
            let variable = debug.variable(&name, arg, &scope.subprogram, &scope.file, line, &ty);
            let location = debug.location(line, column, &scope.subprogram);
            f.b.declare(&addr, &variable, &location);
        }
    }

    /// With debug information: locates the instructions emitted from now on at `origin`.
    pub(crate) fn debug_location(&mut self, f: &mut FnLl, origin: Origin) {
        let (Some(debug), Some(scope)) = (&mut self.debug, &f.scope) else { return };
        let (_, line, column) = self.cx.location(f.module, origin.span.lo);
        f.b.location = Some(debug.location(line, column, &scope.subprogram));
    }
}

/// A metadata reference: `!N`.
pub(crate) type Md = String;

/// The metadata of the module's debug information, numbered from [`FIRST_NODE`] (the module's other metadata,
/// the branch weights and the hints for loops, has lower numbers).
#[derive(Debug, Default)]
pub(crate) struct DebugInfo {
    /// the nodes, `!N = ...` for `N = FIRST_NODE + index`
    nodes: Vec<String>,
    /// the compile unit (created with the first file)
    unit: Option<Md>,
    files: HashMap<ModuleId, Md>,
    locations: HashMap<(u32, u32, Md), Md>,
    /// the types of the program, by oof type (`types.rs`)
    pub(crate) types: DiTypes,
}

/// The number of the first node of the debug information.
const FIRST_NODE: usize = 10;

impl DebugInfo {
    /// Adds the node `text` (without `!N = `) and returns its reference.
    pub(crate) fn node(&mut self, text: impl Into<String>) -> Md {
        self.nodes.push(text.into());
        format!("!{}", FIRST_NODE + self.nodes.len() - 1)
    }

    /// Reserves a node whose text is set later ([`DebugInfo::set`]): for types that refer to themselves.
    pub(crate) fn reserve(&mut self) -> Md {
        self.node(String::new())
    }

    /// Sets the text of the reserved node `md`.
    pub(crate) fn set(&mut self, md: &Md, text: String) {
        let index: usize = md[1..].parse().expect("a node reference");
        self.nodes[index - FIRST_NODE] = text;
    }

    /// The `!DIFile` of `module` (an absolute path, so that a debugger finds it from any directory; library modules
    /// keep their name, `<std.io>`, as their sources are embedded in the compiler).
    pub(crate) fn file(&mut self, cx: &Cx, module: ModuleId) -> Md {
        if let Some(md) = self.files.get(&module) {
            return md.clone();
        }
        let path = cx.program.modules.get(module.0 as usize).map(|m| absolute(&m.file));
        let path = path.unwrap_or_else(|| "<unknown>".into());
        let (dir, name) = match path.rsplit_once('/') {
            Some((dir, name)) if !path.starts_with('<') => (if dir.is_empty() { "/" } else { dir }, name),
            _ => ("", path.as_str()),
        };
        let md = self.node(format!("!DIFile(filename: {}, directory: {})", md_string(name), md_string(dir)));
        if self.unit.is_none() {
            let unit = format!(
                "distinct !DICompileUnit(language: DW_LANG_C11, file: {md}, producer: \"oofc {}\", isOptimized: false, \
                 runtimeVersion: 0, emissionKind: FullDebug)",
                env!("CARGO_PKG_VERSION")
            );
            self.unit = Some(self.node(unit));
        }
        self.files.insert(module, md.clone());
        md
    }

    /// The `!DISubprogram` of a function named `name` (the item path) with the symbol `symbol`, defined at `line` of
    /// `file`.
    pub(crate) fn subprogram(&mut self, name: &str, symbol: &str, file: &Md, line: u32) -> Md {
        let ty = self.node("!DISubroutineType(types: !{null})");
        let unit = self.unit.clone().expect("the file of the function created the compile unit");
        self.node(format!(
            "distinct !DISubprogram(name: {}, linkageName: {}, scope: {file}, file: {file}, line: {line}, type: {ty}, \
             scopeLine: {line}, spFlags: DISPFlagDefinition, unit: {unit})",
            md_string(name),
            md_string(symbol)
        ))
    }

    /// The `!DILocation` of `line` and `column` in `scope` (each once).
    pub(crate) fn location(&mut self, line: u32, column: u32, scope: &Md) -> Md {
        let key = (line, column, scope.clone());
        if let Some(md) = self.locations.get(&key) {
            return md.clone();
        }
        let md = self.node(format!("!DILocation(line: {line}, column: {column}, scope: {scope})"));
        self.locations.insert(key, md.clone());
        md
    }

    /// The `!DILocalVariable` `name` of the type `ty` declared at `line` in the function `scope` (`arg`: the 1-based
    /// position of a parameter).
    pub(crate) fn variable(&mut self, name: &str, arg: Option<usize>, scope: &Md, file: &Md, line: u32, ty: &Md) -> Md {
        let arg = arg.map(|a| format!("arg: {a}, ")).unwrap_or_default();
        self.node(format!(
            "!DILocalVariable(name: {}, {arg}scope: {scope}, file: {file}, line: {line}, type: {ty})",
            md_string(name)
        ))
    }

    /// The metadata section of the module: the nodes, the compile unit and the module flags of debug information
    /// (DWARF 5).
    pub(crate) fn text(&self) -> String {
        let Some(unit) = &self.unit else { return String::new() };
        let mut out = format!(
            "\n!llvm.dbg.cu = !{{{unit}}}\n!llvm.module.flags = !{{!1, !2}}\n\
             !1 = !{{i32 7, !\"Dwarf Version\", i32 5}}\n\
             !2 = !{{i32 2, !\"Debug Info Version\", i32 3}}\n"
        );
        for (i, node) in self.nodes.iter().enumerate() {
            let _ = writeln!(out, "!{} = {node}", FIRST_NODE + i);
        }
        out
    }
}

/// A metadata string.
pub(crate) fn md_string(text: &str) -> String {
    ir::quoted(text.as_bytes())
}

/// `file` as an absolute path (unchanged if it names no file on disk, like `<std.io>`).
fn absolute(file: &Path) -> String {
    if file.to_string_lossy().starts_with('<') {
        return file.display().to_string();
    }
    std::path::absolute(file).unwrap_or_else(|_| file.to_path_buf()).display().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nodes_are_numbered_after_the_other_metadata() {
        let mut d = DebugInfo::default();
        let a = d.node("!{}");
        let b = d.reserve();
        d.set(&b, "!{a}".to_string());
        assert_eq!((a.as_str(), b.as_str()), ("!10", "!11"));
        d.unit = Some("!12".into());
        let text = d.text();
        assert!(text.contains("!10 = !{}\n!11 = !{a}\n"), "{text}");
        assert!(text.contains("!llvm.dbg.cu = !{!12}"), "{text}");
    }
}
