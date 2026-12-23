//! The function `oofc check-fn` checks, from its path: a function or method of the program as the root module
//! writes it (`stats::mean`, `Stack::push`), private ones included. Every overload is checked, and a generic
//! function in each of its instances.

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::driver::Checked;
use crate::passes::resolver::Binding;

/// The functions with bodies at `path`, in the order of their definitions; why there is none otherwise.
pub fn resolve(checked: &Checked, path: &str) -> Result<Vec<DefId>, String> {
    let program = &checked.program;
    let segments = path.split("::").map(|name| ast::Ident { name: name.to_string(), span: Span::default() }).collect();
    let ast_path = ast::Path { segments, span: Span::default() };
    let every_module: Vec<ModuleId> = (0..program.modules.len() as u32).map(ModuleId).collect();
    let declared = match program.resolve_path_seeing(program.root, &every_module, &ast_path) {
        Some(Binding::Def(d)) if !matches!(program.def(d).kind, DefKind::Fn | DefKind::AssocFn) => {
            let what = program.def(d).kind.described();
            return Err(format!("error: `{path}` is {what}, not a function\nhint: name a function or a method"));
        }
        Some(Binding::Def(d)) => vec![d],
        Some(Binding::Fns(fs)) => fs,
        Some(Binding::Module(_)) => {
            return Err(format!(
                "error: `{path}` is a module, not a function\nhint: name one of its functions: `{path}::<function>`"
            ));
        }
        None => {
            return Err(format!(
                "error: the program has no function `{path}`\nhint: write the path as the root module writes it, \
                 e.g. `stats::mean` for a function of the module `stats`, `Stack::push` for a method"
            ));
        }
    };
    let bodies = &checked.mir.bodies;
    let mut found: Vec<DefId> = Vec::new();
    for d in declared {
        if bodies.contains_key(&d) {
            found.push(d);
        }
        let instances = checked.typed.generic_of.iter().filter(|(_, g)| **g == d).map(|(i, _)| *i);
        found.extend(instances.filter(|i| bodies.contains_key(i)));
    }
    found.sort();
    if found.is_empty() {
        return Err(format!(
            "error: `{path}` has no body to check\nhint: a foreign function has none, and a generic function that \
             nothing calls has no instance"
        ));
    }
    Ok(found)
}
