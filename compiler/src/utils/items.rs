//! Names and source locations of items, shared by the code generator's runtime sites and the instrumentation
//! report.

use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::passes::resolver::{Binding, Layer, Program};

/// Path of an item as used in the instrumentation report and in runtime failures, e.g. `List::push_back` or
/// `main`.
pub fn item_path(program: &Program, def: DefId) -> String {
    if (def.0 as usize) >= program.defs.len() {
        return format!("fn{}", def.0);
    }
    let mut parts = Vec::new();
    let mut cur = Some(def);
    while let Some(d) = cur {
        let data = program.defs.get(d);
        match data.kind {
            DefKind::Module => {}
            DefKind::Impl => {
                let name = program
                    .impls
                    .iter()
                    .find(|i| i.def == d)
                    .and_then(|i| match &i.self_ty.kind {
                        ast::TypeKind::Path { path, .. } => impl_type_name(program, i.module, path),
                        _ => None,
                    })
                    .unwrap_or_else(|| data.name.clone());
                parts.push(name);
            }
            _ => parts.push(data.name.clone()),
        }
        cur = data.parent;
    }
    let module = program.defs.get(def).module;
    if module != program.root
        && let Some(m) = program.modules.get(module.0 as usize)
        && let Some(last) = m.name.rsplit('.').next()
    {
        parts.push(last.to_string());
    }
    parts.reverse();
    parts.join("::")
}

/// The name of the type that the impl header `path` in `module` names, as written but without its module; the full
/// name (`LexerErr::Kind`) for a type declared inside a struct.
fn impl_type_name(program: &Program, module: ModuleId, path: &ast::Path) -> Option<String> {
    match program.resolve_path(module, path) {
        Some(Binding::Def(d)) if program.nested_types.outer(d).is_some() => Some(program.def(d).name.clone()),
        _ => path.segments.last().map(|s| s.name.clone()),
    }
}

/// The module an item belongs to.
pub fn def_module(program: &Program, def: DefId) -> ModuleId {
    if (def.0 as usize) < program.defs.len() { program.defs.get(def).module } else { program.root }
}

/// Whether `def` belongs to the runtime written in oof, the liboof layer `rt` (D-2026-12-22j).
pub fn in_runtime(program: &Program, def: DefId) -> bool {
    Layer::of_module(&program.module(def_module(program, def)).name) == Some(Layer::Rt)
}

/// Whether `def` belongs to the library modules for raw memory. Their functions check that no link leads into the memory
/// that the caller passes, so the caller decides whether such a check can be left out.
pub fn in_raw_memory(program: &Program, def: DefId) -> bool {
    matches!(program.module(def_module(program, def)).name.as_str(), "std.mem" | "sal.heap")
}

/// The file of a module as given when the program was loaded (`<unknown>` for an unknown module).
pub fn file_name(program: &Program, module: ModuleId) -> String {
    match program.modules.get(module.0 as usize) {
        Some(m) => m.file.display().to_string(),
        None => "<unknown>".into(),
    }
}

/// `(file, line, column)` of a byte offset in a module; `file` as in [`file_name`]. An offset in generated code
/// (D239) is located at the `@impl(..)` that requested the code.
pub fn location(program: &Program, module: ModuleId, offset: usize) -> (String, usize, usize) {
    let Some(m) = program.modules.get(module.0 as usize) else { return (file_name(program, module), 0, 0) };
    // code a generator added is shown at the `@impl(..)` that requested it (D239)
    let (line, col) = m.line_col(program.expansions.shown_at(module, offset));
    (file_name(program, module), line, col)
}

/// Like [`location`], with the file shown relative to the directory of the root module (for reports).
pub fn short_location(program: &Program, module: ModuleId, offset: usize) -> (String, usize, usize) {
    let (_, line, col) = location(program, module, offset);
    (short_file_name(program, module), line, col)
}

/// The file of a module relative to the directory of the root module (for reports); as in [`file_name`] if it is
/// not below that directory.
pub fn short_file_name(program: &Program, module: ModuleId) -> String {
    match program.modules.get(module.0 as usize) {
        Some(m) => {
            let root_dir =
                program.modules.get(program.root.0 as usize).and_then(|r| r.file.parent().map(|p| p.to_path_buf()));
            match root_dir.and_then(|d| m.file.strip_prefix(&d).ok().map(|p| p.to_path_buf())) {
                Some(rel) if !rel.as_os_str().is_empty() => rel.display().to_string(),
                _ => m.file.display().to_string(),
            }
        }
        None => "<unknown>".into(),
    }
}

/// The module of threads and executors (D232).
pub const STD_THREAD: &str = "std.thread";

/// Whether the struct `def` is an executor of `std.thread` (`e.spawn { .. }`, D232): `Some(true)` for `Serial`,
/// `Some(false)` for `Pool`, `None` for every other item.
pub fn thread_executor(program: &Program, def: DefId) -> Option<bool> {
    let d = program.def(def);
    if program.module(d.module).name != STD_THREAD {
        return None;
    }
    match d.name.as_str() {
        "Serial" => Some(true),
        "Pool" => Some(false),
        _ => None,
    }
}
