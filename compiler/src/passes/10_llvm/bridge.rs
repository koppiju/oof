//! The bridge: C code that clang compiles to bitcode and links into the IR module before optimizing it, so that
//! everything in it inlines into the IR functions. It includes the program's shared header (`oof_program.h`: the
//! runtime, the types, the prototypes of the glue and of the functions, the data) and holds
//!
//! - *runtime wrappers* `oofll_rt_<name>`: the runtime's functions and inline functions with a C signature of
//!   scalars and pointers only, callable from IR ([`RUNTIME`]);
//! - *helpers* `oofll_h_<n>`: functions whose body is a statement the C parts generate for a type (the counting of
//!   a link, the walk of an ownership check), so that the IR runs exactly the operation of the glue;
//! - *adapters*: the C-ABI entry points of IR functions that take or return aggregates (`abi.rs`), and the calls of
//!   C functions with aggregates from IR;
//! - the checks of the layouts the IR relies on (`layout.rs`).
//!
//! The entry points are kept apart ([`BridgeCode`]): an IR module split into several links only what it calls of
//! the rest, as internal copies, while the entry points, which C calls and whose addresses the IR compares, must
//! exist once.

use std::collections::{BTreeMap, HashMap};
use super::ir::{AbiScalar, Ext, Scalar};
use super::layout::Layouts;
use super::module::Callee;
use crate::passes::c_parts::Cx;

/// The runtime functions the IR calls, with their C result and parameter types. Each is called through a wrapper
/// in the bridge, which also makes the runtime's `static inline` functions callable.
const RUNTIME: &[(&str, &str, &[&str])] = &[
    ("oofrt_panic", "void", &["const char *", "const char *", "uint32_t", "uint32_t"]),
    ("oofrt_fail", "void", &["const oofrt_site *", "const char *"]),
    ("oofrt_stack_slow", "void", &["uintptr_t", "const oofrt_site *"]),
    ("oofrt_stack_need", "void", &["uintptr_t", "uint64_t", "uint64_t", "const size_t *", "const oofrt_site *"]),
    ("oofrt_out", "void", &["void *", "const void *", "size_t"]),
    ("oofrt_fmt_i64", "void", &["void *", "int64_t", "const oofrt_spec *"]),
    ("oofrt_fmt_u64", "void", &["void *", "uint64_t", "const oofrt_spec *"]),
    ("oofrt_fmt_f32", "void", &["void *", "float", "const oofrt_spec *"]),
    ("oofrt_fmt_f64", "void", &["void *", "double", "const oofrt_spec *"]),
    ("oofrt_fmt_bool", "void", &["void *", "bool", "const oofrt_spec *"]),
    ("oofrt_fmt_char", "void", &["void *", "uint8_t", "const oofrt_spec *"]),
    ("oofrt_fmt_str", "void", &["void *", "const uint8_t *", "uint64_t", "const oofrt_spec *"]),
    ("oofrt_fmt_cstr", "void", &["void *", "const char *", "const oofrt_spec *"]),
    ("oofrt_check_bounds", "void", &["uint64_t", "uint64_t", "const oofrt_site *"]),
    ("oofrt_check_measure", "void", &["uint64_t", "uint64_t", "const oofrt_site *"]),
    ("oofrt_check_unlinked", "void", &["oofrt_header *", "const oofrt_site *"]),
    ("oofrt_check_not_frozen", "void", &["const void *", "const oofrt_site *"]),
    ("oofrt_check_unlinked_atomic", "void", &["oofrt_header *", "const oofrt_site *"]),
    ("oofrt_check_values_unlinked", "void", &["const void *", "uint64_t", "const oofrt_site *"]),
    ("oofrt_tally_end", "void", &[]),
    ("oofrt_check_linked_at_most", "void", &["oofrt_header *", "uint64_t", "const oofrt_site *"]),
    ("oofrt_check_linked_at_most_atomic", "void", &["oofrt_header *", "uint64_t", "const oofrt_site *"]),
    ("oofrt_check_access", "void", &["oofrt_header *", "bool", "bool", "const oofrt_site *"]),
    ("oofrt_check_access_lent", "void", &["oofrt_header *", "bool", "bool", "bool", "const oofrt_site *"]),
    ("oofrt_check_access_beside", "void", &["oofrt_header *", "bool", "bool", "uint32_t", "bool", "const oofrt_site *"]),
    ("oofrt_enter_view", "void", &["oofrt_header *", "bool", "bool", "const oofrt_site *"]),
    ("oofrt_exit_view", "void", &["oofrt_header *", "bool", "bool"]),
    ("oofrt_enter_part", "void", &["void *", "oofrt_header *", "bool", "const void *", "size_t", "const oofrt_site *"]),
    ("oofrt_exit_part", "void", &["oofrt_header *", "bool"]),
    ("oofrt_enter_view_of_part", "void", &["oofrt_header *", "bool", "const void *", "size_t", "const oofrt_site *"]),
    (
        "oofrt_check_write_of_part",
        "void",
        &["oofrt_header *", "bool", "uint32_t", "bool", "const void *", "size_t", "const oofrt_site *"],
    ),
    ("oofrt_check_no_locks", "void", &["const oofrt_site *"]),
    ("oofrt_check_opened_root", "void", &["oofrt_header *", "const oofrt_site *"]),
    ("oofrt_check_opened_element", "void", &["const void *", "const void *", "const oofrt_site *"]),
    ("oofrt_check_distinct_locks", "void", &["oofrt_header *", "oofrt_header *", "const oofrt_site *"]),
    ("oofrt_header_at", "oofrt_header *", &["void *", "unsigned"]),
    ("oofrt_root_at", "oofrt_header *", &["const void *"]),
    ("oofrt_exposed_root", "oofrt_header *", &["const void *"]),
    ("oofrt_slice_root", "oofrt_header *", &["const void *", "uint64_t"]),
    ("oofrt_alloc", "void *", &["size_t", "size_t", "unsigned"]),
    ("oofrt_alloc_start", "void *", &["size_t", "size_t"]),
    ("oofrt_free", "void", &["void *", "unsigned"]),
    ("oofrt_free_start", "void", &["void *"]),
    ("oofrt_init_smu", "void", &["void *"]),
    ("oofrt_variable_enter", "void", &["void *", "size_t", "bool", "bool"]),
    ("oofrt_root_leave", "void", &["void *"]),
    ("oofrt_forget", "void", &["const void *", "oofrt_header *"]),
    ("oofrt_expose", "void", &["const void *", "size_t", "oofrt_header *"]),
    (
        "oofrt_buffer_reserve",
        "void",
        &["oofrt_buffer *", "uint64_t", "size_t", "size_t", "unsigned", "oofrt_header *", "const oofrt_site *"],
    ),
    (
        "oofrt_buffer_try_reserve",
        "bool",
        &["oofrt_buffer *", "uint64_t", "size_t", "size_t", "unsigned", "oofrt_header *", "const oofrt_site *"],
    ),
    ("oofrt_cancelled", "bool", &[]),
    ("oofrt_trace_raise", "void", &["uint32_t", "uint32_t"]),
    ("oofrt_trace_pass", "void", &["uint32_t", "uint32_t"]),
    ("oofrt_trace_convert", "void", &["uint32_t", "uint32_t"]),
    ("oofrt_panic_error", "void", &["uint32_t", "const char *", "const char *", "const char *", "uint32_t", "uint32_t"]),
    (
        "oofrt_panic_error_text",
        "void",
        &["uint32_t", "const char *", "const uint8_t *", "uint64_t", "const char *", "const char *", "uint32_t", "uint32_t"],
    ),
];

/// The linkage of the functions of the bridge that the IR calls: inlined wherever they are called (an out-of-line
/// copy remains, which nothing calls).
pub(crate) const INLINE: &str = "OOF_INTERNAL __attribute__((always_inline))";

/// The runtime functions that do not return.
const NORETURN: &[&str] = &["oofrt_panic", "oofrt_fail", "oofrt_panic_error", "oofrt_panic_error_text"];

/// The scalar the C ABI passes a value of the C type `cty` as (a scalar or pointer type).
pub(crate) fn c_scalar(cty: &str) -> AbiScalar {
    let cty = cty.trim();
    if cty.ends_with('*') {
        return AbiScalar::PTR;
    }
    let (ty, ext) = match cty {
        "bool" => (Scalar::I1, Ext::Zero),
        "uint8_t" | "unsigned char" => (Scalar::I8, Ext::Zero),
        "int8_t" | "char" => (Scalar::I8, Ext::Sign),
        "uint16_t" => (Scalar::I16, Ext::Zero),
        "int16_t" => (Scalar::I16, Ext::Sign),
        "uint32_t" | "int32_t" | "unsigned" | "int" => (Scalar::I32, Ext::None),
        "float" => (Scalar::F32, Ext::None),
        "double" => (Scalar::F64, Ext::None),
        _ => (Scalar::I64, Ext::None),
    };
    AbiScalar { ty, ext }
}

/// The signature of a C function with the C result type `ret` and parameter types `params`.
fn c_callee(ret: &str, params: &[&str], noreturn: bool) -> Callee {
    let ret = (ret != "void").then(|| c_scalar(ret));
    Callee { ret, params: params.iter().map(|p| c_scalar(p)).collect(), noreturn }
}

/// The C code of the bridge being generated.
#[derive(Debug, Default)]
pub(crate) struct Bridge {
    /// the runtime wrappers, by the runtime function's name
    wrappers: BTreeMap<&'static str, String>,
    /// the helpers by their parameters and body, with their names
    helpers: HashMap<String, String>,
    /// the definitions of the helpers and of the adapters the IR calls, in generation order
    code: Vec<String>,
    /// the C-ABI entry points of IR functions, in generation order
    entries: Vec<String>,
}

/// The C code of the bridge, without the includes ([`BridgeCode::source`]).
#[derive(Debug, Clone, Default)]
pub(crate) struct BridgeCode {
    /// what the IR calls (wrappers, helpers, adapters, constants) and the checks of the layouts
    called: String,
    /// the C-ABI entry points of IR functions
    entries: String,
}

/// The parts of the bridge in one C source.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BridgeParts {
    All,
    Called,
    Entries,
}

impl BridgeCode {
    /// The C source with the parts `parts`.
    pub(crate) fn source(&self, parts: BridgeParts) -> String {
        let mut out = String::from("/* generated by oofc: the bridge of the LLVM code */\n");
        out.push_str("#include \"oof_program.h\"\n#include <stddef.h>\n\n");
        if parts != BridgeParts::Entries {
            out.push_str(&self.called);
        }
        if parts != BridgeParts::Called {
            out.push_str(&self.entries);
        }
        out
    }

    /// The size of the code in bytes.
    pub(crate) fn len(&self) -> usize {
        self.called.len() + self.entries.len()
    }
}

impl Bridge {
    /// The wrapper of the runtime function `name` (in [`RUNTIME`]) and its signature.
    pub(crate) fn runtime(&mut self, name: &str) -> (String, Callee) {
        let &(rt, ret, params) =
            RUNTIME.iter().find(|(n, ..)| *n == name).unwrap_or_else(|| panic!("runtime function `{name}` is not in the table"));
        let wrapper = format!("oofll_rt_{}", &rt["oofrt_".len()..]);
        self.wrappers.entry(rt).or_insert_with(|| {
            let decls: Vec<String> = params.iter().enumerate().map(|(i, t)| format!("{t} a{i}")).collect();
            let args: Vec<String> = (0..params.len()).map(|i| format!("a{i}")).collect();
            let call = format!("{rt}({})", args.join(", "));
            let body = if ret == "void" { format!("{call};") } else { format!("return {call};") };
            let decls = if decls.is_empty() { "void".to_string() } else { decls.join(", ") };
            format!("{INLINE} {ret} {wrapper}({decls}) {{ {body} }}\n")
        });
        (wrapper, c_callee(ret, params, NORETURN.contains(&rt)))
    }

    /// The helper with the C parameters `params` (type and name) and the statements `body`, defined once; its name
    /// and signature. The body may name the parameters, the program's types, glue and data.
    pub(crate) fn helper(&mut self, params: &[(String, &str)], body: &str) -> (String, Callee) {
        let decls: Vec<String> = params.iter().map(|(t, n)| format!("{t} {n}")).collect();
        let decls = if decls.is_empty() { "void".to_string() } else { decls.join(", ") };
        let key = format!("{decls}\n{body}");
        let next = self.helpers.len();
        let name = self.helpers.entry(key).or_insert_with(|| {
            let name = format!("oofll_h_{next}");
            self.code.push(format!("{INLINE} void {name}({decls}) {{\n    {body}\n}}\n"));
            name
        });
        let types: Vec<&str> = params.iter().map(|(t, _)| t.as_str()).collect();
        (name.clone(), c_callee("void", &types, false))
    }

    /// The constant of the C type `cty` (`const oofrt_spec`) with the initializer `init`, defined once; its name.
    pub(crate) fn constant(&mut self, cty: &str, init: &str) -> String {
        let key = format!("{cty}\n{init}");
        let next = self.helpers.len();
        let name = self.helpers.entry(key).or_insert_with(|| {
            let name = format!("oofll_k_{next}");
            self.code.push(format!("OOF_INTERNAL {cty} {name} = {init};\n"));
            name
        });
        name.clone()
    }

    /// Adds a C definition that the IR calls (an adapter, `abi.rs`).
    pub(crate) fn define(&mut self, code: String) {
        self.code.push(code);
    }

    /// Adds the C-ABI entry point of an IR function (`abi.rs`).
    pub(crate) fn define_entry(&mut self, code: String) {
        self.entries.push(code);
    }

    /// The code of the bridge, with the checks of the layouts `layouts` used.
    pub(crate) fn code(&self, cx: &mut Cx, layouts: &Layouts) -> BridgeCode {
        let mut called: String = self.wrappers.values().map(String::as_str).collect();
        called.push('\n');
        called.extend(self.code.iter().map(String::as_str));
        called.push('\n');
        called.push_str(&layouts.assertions(cx));
        BridgeCode { called, entries: self.entries.concat() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn c_types_map_to_their_abi_scalars() {
        assert_eq!(c_scalar("const oofrt_site *"), AbiScalar::PTR);
        assert_eq!(c_scalar("bool"), AbiScalar::BOOL);
        assert_eq!(c_scalar("uint8_t"), AbiScalar { ty: Scalar::I8, ext: Ext::Zero });
        assert_eq!(c_scalar("int16_t"), AbiScalar { ty: Scalar::I16, ext: Ext::Sign });
        assert_eq!(c_scalar("size_t"), AbiScalar::I64);
        assert_eq!(c_scalar("unsigned"), AbiScalar { ty: Scalar::I32, ext: Ext::None });
    }

    #[test]
    fn runtime_wrappers_call_the_runtime_function() {
        let mut bridge = Bridge::default();
        let (name, callee) = bridge.runtime("oofrt_check_bounds");
        assert_eq!(name, "oofll_rt_check_bounds");
        assert_eq!(callee.params, [AbiScalar::I64, AbiScalar::I64, AbiScalar::PTR]);
        let wrapper = &bridge.wrappers["oofrt_check_bounds"];
        assert!(wrapper.contains("{ oofrt_check_bounds(a0, a1, a2); }"), "{wrapper}");
        assert!(bridge.runtime("oofrt_panic").1.noreturn);
    }

    #[test]
    fn the_entry_points_are_a_part_of_their_own() {
        let code = BridgeCode { called: "void oofll_h_0(void) {}\n".into(), entries: "int oof_f_1(void) {}\n".into() };
        let all = code.source(BridgeParts::All);
        assert!(all.contains("oofll_h_0") && all.contains("oof_f_1"), "{all}");
        let called = code.source(BridgeParts::Called);
        assert!(called.contains("oofll_h_0") && !called.contains("oof_f_1"), "{called}");
        let entries = code.source(BridgeParts::Entries);
        assert!(entries.starts_with("/* generated") && entries.contains("#include \"oof_program.h\""), "{entries}");
        assert!(!entries.contains("oofll_h_0") && entries.contains("oof_f_1"), "{entries}");
    }

    #[test]
    fn helpers_are_defined_once() {
        let mut bridge = Bridge::default();
        let params = [("int *".to_string(), "p")];
        let (a, _) = bridge.helper(&params, "*p = 1;");
        let (b, _) = bridge.helper(&params, "*p = 1;");
        let (c, _) = bridge.helper(&params, "*p = 2;");
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(bridge.code.len(), 2);
    }
}
