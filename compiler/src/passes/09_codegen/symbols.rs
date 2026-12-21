//! Names in the generated C code: functions and their prototypes, string literals, instrumentation sites and
//! source locations.

use std::fmt::Write as _;

use super::units::{DataDef, INTERNAL};
use super::{Cx, stack_usage};
use crate::datastructures::ir::mir::{self, InstrId};
use crate::datastructures::stack::{NeedCheck, STACK_CHECK_ID};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::TyId;
use crate::utils::items;

/// The hidden parameter of an implicit destructor: one bit per field of the receiver (1 = available; fields from
/// index 63 on share bit 63). The destruction running the destructor passes it; the ownership bookkeeping of the
/// destructor on its receiver's fields (`o`) applies only to available fields (book: `hbc/destruction.md`, "Partially
/// moved objects").
pub(crate) const AVAIL_PARAM: &str = "oof_avail";
const AVAIL_PARAM_DECL: &str = "uint64_t oof_avail";

/// The second hidden parameter of an implicit destructor: the address of the destroyed value. The receiver is a copy
/// of it; an optional field the destructor takes out of the receiver is set to `none` in the destroyed value too, so
/// that the destruction does not destroy the taken value again after the destructor returns.
pub(crate) const ORIGINAL_PARAM: &str = "oof_orig";
const ORIGINAL_PARAM_DECL: &str = "void *oof_orig";

/// The third hidden parameter of an implicit destructor: set to `true` if the destructor unpacks its receiver. The
/// destroyed value is then zeroed (an empty value: no owners, links or buffers), and the destruction does not run
/// the destructors of its parts; its other phases find nothing to do.
pub(crate) const UNPACKED_PARAM: &str = "oof_unpacked";
const UNPACKED_PARAM_DECL: &str = "bool *oof_unpacked";

/// The hidden lending flag of the link parameter `p` (D193, `mir::Body::lending_flags`): set if the caller passed a
/// link lent by the holder of a held view.
pub(crate) fn lending_flag(p: mir::Local) -> String {
    format!("oof_lent_{}", p.0)
}

impl Cx<'_> {
    /// Whether the body of `def` is a C function (functions and global initializers).
    pub(crate) fn is_fn_def(&self, def: DefId) -> bool {
        if (def.0 as usize) >= self.program.defs.len() {
            return true;
        }
        matches!(self.program.def(def).kind, DefKind::Fn | DefKind::AssocFn | DefKind::Static)
    }

    /// Type of a global variable.
    pub(crate) fn global(&self, def: DefId) -> TyId {
        match self.typed.statics.get(&def) {
            Some((ty, _)) => *ty,
            None => self.typed.common.error,
        }
    }

    /// `R name(T1, ...)`-style prototype: zero-sized parameters are dropped, a zero-sized result is `void`;
    /// `hidden` parameters (C declarations) follow the others.
    fn prototype(
        &mut self,
        name: &str,
        ret: TyId,
        params: impl IntoIterator<Item = (TyId, Option<String>)>,
        hidden: &[String],
    ) -> String {
        let ret = if self.is_zst(ret) { "void".to_string() } else { self.cty(ret) };
        let mut ps = Vec::new();
        for (ty, param_name) in params {
            if self.is_zst(ty) {
                continue;
            }
            let cty = self.cty(ty);
            ps.push(match param_name {
                Some(n) => format!("{cty} {n}"),
                None => cty,
            });
        }
        ps.extend(hidden.iter().map(|h| h.to_string()));
        let ps = if ps.is_empty() { "void".to_string() } else { ps.join(", ") };
        format!("{ret} {name}({ps})")
    }

    /// C name of a function; declares functions without MIR body from their signature.
    ///
    /// An `extern "C"` function is declared under the private C name `oof_x_<name>`, bound to the symbol `name` with
    /// an assembler label (`OOFRT_SYMBOL`), so that its oof signature never clashes with a declaration of the same
    /// function in a system header the runtime includes (`#char malloc(usize)` against `void *malloc(size_t)`).
    pub(crate) fn fn_name(&mut self, def: DefId) -> String {
        if self.bodies.contains_key(&def) {
            self.referenced.insert(def);
        }
        let is_extern = self.typed.fns.get(&def).map(|s| s.is_extern).unwrap_or(false);
        let symbol = (is_extern && !self.bodies.contains_key(&def)).then(|| self.program.def(def).name.clone());
        let name = match &symbol {
            Some(symbol) => format!("oof_x_{symbol}"),
            None => stack_usage::body_symbol(def),
        };
        if !self.bodies.contains_key(&def)
            && self.protos_done.insert(def)
            && let Some(sig) = self.typed.fns.get(&def)
        {
            let proto = self.prototype(&name, sig.result, sig.params.iter().map(|p| (p.ty, None)), &[]);
            let label = symbol.map(|s| format!(" __asm__(OOFRT_SYMBOL(\"{s}\"))")).unwrap_or_default();
            let _ = writeln!(self.fn_protos, "{proto}{label};");
        }
        name
    }

    /// `R oof_f_N(T1 p1, ...)` for a body. An implicit destructor also takes the availability mask of its
    /// receiver's fields ([`AVAIL_PARAM`]), the address of the destroyed value ([`ORIGINAL_PARAM`]) and the flag
    /// that it unpacked its receiver ([`UNPACKED_PARAM`]).
    pub(crate) fn body_prototype(&mut self, body: &mir::Body) -> String {
        let name = self.fn_name(body.owner);
        let params: Vec<(TyId, Option<String>)> =
            body.args().map(|arg| (body.local(arg).ty, Some(format!("p{}", arg.0)))).collect();
        let mut hidden: Vec<String> = match self.typed.implicit_destructor_owner(body.owner) {
            Some(_) => [AVAIL_PARAM_DECL, ORIGINAL_PARAM_DECL, UNPACKED_PARAM_DECL].map(String::from).to_vec(),
            None => Vec::new(),
        };
        hidden.extend(body.lending_flags.iter().map(|p| format!("bool {}", lending_flag(*p))));
        // a program symbol: internal in one unit, so that the C compiler may inline any function (small methods like
        // the `next` of an iterator) and drop the ones it inlined everywhere; hidden if the program is split
        format!("{INTERNAL} {}", self.prototype(&name, body.local(mir::RETURN_PLACE).ty, params, &hidden))
    }

    /// Name of a static string literal holding `bytes`.
    pub(crate) fn string_literal(&mut self, bytes: &[u8]) -> String {
        if let Some(name) = self.strings.get(bytes) {
            return name.clone();
        }
        let name = format!("oof_str_{}", self.strings.len());
        let mut init: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
        init.push("0".into());
        self.define_data(DataDef::internal(format!("uint8_t {name}[]"), Some(format!("{{{}}}", init.join(", ")))));
        self.strings.insert(bytes.to_vec(), name.clone());
        name
    }

    /// Name of the static table of the names of all variants, indexed by their numbers: qualified by their
    /// enums (`Enum::V`, what panics print, book: `errors.md#panics`, and `{e:#}`) or not (`V`, `{e}`, D154).
    pub(crate) fn error_names(&mut self, qualified: bool) -> &'static str {
        let name = if qualified { "oof_error_names" } else { "oof_error_ids" };
        if !std::mem::replace(&mut self.error_names_done[usize::from(qualified)], true) {
            let mut names = vec![c_str(b"?")];
            for id in &self.typed.variant_ids.ids {
                let def = self.program.def(*id);
                let text = match (qualified, def.parent) {
                    (true, Some(set)) => format!("{}::{}", self.program.def(set).name, def.name),
                    (true, None) => format!("?::{}", def.name),
                    (false, _) => def.name.clone(),
                };
                names.push(c_str(text.as_bytes()));
            }
            let init = format!("{{{}}}", names.join(", "));
            self.define_data(DataDef::internal(format!("const char *const {name}[]"), Some(init)));
        }
        name
    }

    /// Name of the static `oofrt_site` of an instrumentation site (code, item, file, line, column; what runtime
    /// failures report, book: `hbc/runtime-checks.md`, "Failure").
    pub(crate) fn site(&mut self, id: InstrId, module: ModuleId, span_lo: usize) -> String {
        if let Some(name) = self.sites.get(&id) {
            return name.clone();
        }
        let name = format!("oof_site_{}", self.sites.len());
        let item = items::item_path(self.program, id.item);
        self.define_site(&name, &id.to_string(), &item, module, span_lo);
        self.sites.insert(id, name.clone());
        name
    }

    /// Name of the static `oofrt_site` of the stack check of the function `func` (`P0001`), which starts at
    /// `span_lo` in `module`; defined once.
    pub(crate) fn stack_site(&mut self, func: DefId, module: ModuleId, span_lo: usize) -> String {
        let name = format!("oof_stack_site_{}", func.0);
        if self.stack_sites.insert(func) {
            let item = items::item_path(self.program, func);
            self.define_site(&name, STACK_CHECK_ID, &item, module, span_lo);
        }
        name
    }

    /// Name of the static `oofrt_site` of the stack check `check` before a call that enters a measured recursion
    /// (defined by [`Self::define_stack_need_site`]).
    pub(crate) fn stack_need_site(check: &NeedCheck) -> String {
        format!("oof_stack_site_{}_{}", check.caller.0, check.block)
    }

    /// Defines the `oofrt_site` of the stack check `check` ([`Self::stack_need_site`]).
    pub(crate) fn define_stack_need_site(&mut self, check: &NeedCheck) {
        let item = items::item_path(self.program, check.caller);
        let module = items::def_module(self.program, check.caller);
        self.define_site(&Self::stack_need_site(check), &check.id, &item, module, check.span.lo);
    }

    /// Defines the `oofrt_site` `name` of the instrumentation `code` in the item `item`, at `span_lo` in `module`.
    fn define_site(&mut self, name: &str, code: &str, item: &str, module: ModuleId, span_lo: usize) {
        let (file, line, col) = self.location(module, span_lo);
        let (code, item, file) = (c_str(code.as_bytes()), c_str(item.as_bytes()), c_str(file.as_bytes()));
        let init = format!("{{{code}, {item}, {file}, {line}, {col}, NULL}}");
        self.define_data(DataDef::internal(format!("const oofrt_site {name}"), Some(init)));
    }

    /// File name, 1-based line and column of a byte offset in a module (like [`items::location`], with the line
    /// starts of every module computed once).
    pub(crate) fn location(&mut self, module: ModuleId, offset: usize) -> (String, u32, u32) {
        let Some(m) = self.program.modules.get(module.0 as usize) else {
            return ("<unknown>".to_string(), 0, 0);
        };
        let starts = self.line_cache.entry(module).or_insert_with(|| {
            let newlines = m.source.bytes().enumerate().filter(|(_, b)| *b == b'\n').map(|(i, _)| i + 1);
            std::iter::once(0).chain(newlines).collect()
        });
        let offset = offset.min(m.source.len());
        let line = match starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let col = offset - starts[line];
        (m.file.display().to_string(), line as u32 + 1, col as u32 + 1)
    }
}

/// A C string literal for arbitrary bytes.
pub(crate) fn c_str(bytes: &[u8]) -> String {
    let mut s = String::from("\"");
    for &b in bytes {
        match b {
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            b'\n' => s.push_str("\\n"),
            b'\t' => s.push_str("\\t"),
            0x20..=0x7e => s.push(b as char),
            _ => {
                let _ = write!(s, "\\{:03o}", b);
            }
        }
    }
    s.push('"');
    s
}
