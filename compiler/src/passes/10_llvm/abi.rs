//! Signatures and calls.
//!
//! C sees every function of the program with the prototype the C parts declare (`R oof_f_N(T1 p1, ...)`), and the
//! C parts call them so: the glue calls destructors, the entry calls `main`, function values are C function
//! pointers. Matching the C ABI's lowering of structs passed by value (x86-64 System V classifies them into
//! registers by their fields) in the IR would be error-prone, so the IR never passes an aggregate across the C ABI:
//!
//! - a function whose parameters and result are all scalars (or have no value) is defined in the IR under its C name,
//!   with the C ABI of scalars (`zeroext`/`signext` for narrow integers);
//! - a function with an aggregate parameter or result is defined in the IR under an internal name `oofll_f_N` that
//!   takes aggregates by address (the callee copies them) and returns an aggregate result through an address passed
//!   first; its C name is an *adapter* in the bridge with the C prototype, which clang lowers ([`Ll::body_abi`]);
//! - the IR calls a C function with aggregates (an `extern` function, a function pointer) through an adapter in the
//!   bridge that takes them by address ([`Ll::extern_call`], [`Ll::indirect_call`]).
//!
//! The IR calls the program's own functions by their IR names.

use std::fmt::Write as _;

use super::ir::{AbiScalar, FnBuilder, Value, global};
use super::bridge::INLINE;
use super::layout::Repr;
use super::module::Callee;
use super::{Gen, Ll};
use crate::datastructures::ir::mir::{self, Body};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::{AVAIL_PARAM, ORIGINAL_PARAM, UNPACKED_PARAM, lending_flag};

/// How a function is called from the IR: its IR name, its result and its parameters (those with a value, then the
/// hidden ones).
#[derive(Debug, Clone)]
pub(crate) struct FnAbi {
    /// the LLVM name of the function the IR calls (`@oof_f_3`, `@oofll_f_3`)
    pub(crate) callee: String,
    pub(crate) ret: Repr,
    pub(crate) params: Vec<Repr>,
    /// aggregates are passed by address and returned through an address passed first
    pub(crate) internal: bool,
    /// the function may be a foreign one, which the optimizer must not know by its name: it would compute `pow` or `strlen`
    /// of the C library itself where it sees the arguments, or call another function (`pow(2.0, y)` becomes `exp2(y)`),
    /// so that equal arguments give different results
    pub(crate) opaque: bool,
}

/// An argument of a call: a scalar, or the address of an aggregate.
#[derive(Debug, Clone)]
pub(crate) enum Arg {
    Scalar(Value),
    Address(Value),
}

impl FnAbi {
    /// The ABI of a function with the results and parameters `ret` and `params` (the zero-sized ones dropped by
    /// the caller) called as `callee`.
    fn new(callee: String, ret: Repr, params: Vec<Repr>) -> FnAbi {
        let internal = matches!(ret, Repr::Aggregate(_)) || params.iter().any(|p| matches!(p, Repr::Aggregate(_)));
        FnAbi { callee, ret, params, internal, opaque: false }
    }

    /// The ABI of a foreign function or of a call through a function pointer ([`FnAbi::opaque`]).
    fn opaque(callee: String, ret: Repr, params: Vec<Repr>) -> FnAbi {
        FnAbi { opaque: true, ..FnAbi::new(callee, ret, params) }
    }

    /// The IR parameter list (`ptr %r, i64 %a0, ...`) with the names `%a<i>` and the result address `%ret`.
    pub(crate) fn param_list(&self) -> String {
        let mut ps = Vec::new();
        if let Repr::Aggregate(_) = self.ret {
            ps.push("ptr noalias %ret".to_string());
        }
        for (i, p) in self.params.iter().enumerate() {
            ps.push(format!("{} %a{i}", param_type(*p)));
        }
        ps.join(", ")
    }

    /// The IR result type (with its extension attribute).
    /// The IR type of the function, without extension attributes (`i64 (ptr, i64)`): the value type of an alias.
    pub(crate) fn fn_type(&self) -> String {
        let plain = |r: Repr| match r {
            Repr::Scalar(s) => s.ty.name().to_string(),
            _ => "ptr".to_string(),
        };
        let mut params = Vec::new();
        if let Repr::Aggregate(_) = self.ret {
            params.push("ptr".to_string());
        }
        params.extend(self.params.iter().map(|p| plain(*p)));
        let ret = match self.ret {
            Repr::Scalar(s) => s.ty.name().to_string(),
            _ => "void".to_string(),
        };
        format!("{ret} ({})", params.join(", "))
    }

    pub(crate) fn ret_type(&self) -> String {
        match self.ret {
            Repr::Scalar(s) => s.ret(),
            _ => "void".to_string(),
        }
    }

    /// Emits the call with the arguments `args` (one per parameter) and returns the result: a scalar, or `None`;
    /// an aggregate result is written to `result` (an address).
    pub(crate) fn call(&self, b: &mut FnBuilder, args: &[Arg], result: Option<&Value>) -> Option<Value> {
        let mut list = Vec::new();
        if let Repr::Aggregate(_) = self.ret {
            list.push(format!("ptr {}", result.expect("the address of an aggregate result").text));
        }
        for (p, a) in self.params.iter().zip(args) {
            let (Arg::Scalar(v) | Arg::Address(v)) = a;
            list.push(format!("{} {}", param_type(*p), v.text));
        }
        let attribute = if self.opaque { " nobuiltin" } else { "" };
        let call = format!("call {} {}({}){attribute}", self.ret_type(), self.callee, list.join(", "));
        match self.ret {
            Repr::Scalar(s) => Some(b.value(s.ty, call)),
            _ => {
                b.emit(call);
                None
            }
        }
    }
}

/// The IR type of a parameter: a scalar with its extension, or the address of an aggregate.
fn param_type(p: Repr) -> String {
    match p {
        Repr::Scalar(s) => s.param(),
        _ => "ptr".to_string(),
    }
}

/// The C type of a parameter of an internal function as the bridge declares it: aggregates by address.
fn bridge_param_type(ll: &mut Ll, ty: TyId) -> String {
    match ll.repr(ty) {
        Repr::Aggregate(_) => "void *".to_string(),
        _ => ll.cx.cty(ty),
    }
}

impl Ll<'_, '_> {
    /// How values of `ty` are held.
    pub(crate) fn repr(&mut self, ty: TyId) -> Repr {
        self.layouts.repr(self.cx, ty)
    }

    /// The hidden parameters of the function of `body` (after the others): the three of an implicit destructor
    /// (book: `hbc/destruction.md`) and the lending flags (D193).
    fn hidden_params(&self, body: &Body) -> Vec<Repr> {
        let destructor = self.cx.typed.implicit_destructor_owner(body.owner).is_some();
        let mut hidden = Vec::new();
        if destructor {
            hidden.extend([Repr::Scalar(AbiScalar::I64), Repr::Scalar(AbiScalar::PTR), Repr::Scalar(AbiScalar::PTR)]);
        }
        hidden.extend(body.lending_flags.iter().map(|_| Repr::Scalar(AbiScalar::BOOL)));
        hidden
    }

    /// The ABI of the function of `body` as the IR defines and calls it; defines the adapter that gives it its C
    /// prototype in the bridge when it takes or returns aggregates (once per function, when it is defined).
    pub(crate) fn body_abi(&mut self, body: &Body) -> FnAbi {
        let ret = self.repr(body.local(mir::RETURN_PLACE).ty);
        let mut params: Vec<Repr> = body.args().map(|a| self.repr(body.local(a).ty)).filter(|r| *r != Repr::Zst).collect();
        params.extend(self.hidden_params(body));
        let c_name = self.cx.fn_name(body.owner);
        let probe = FnAbi::new(String::new(), ret, params.clone());
        let name = if probe.internal { format!("oofll_f_{}", body.owner.0) } else { c_name };
        FnAbi::new(global(&name), ret, params)
    }

    /// Defines the C entry point of the internal function of `body` in the bridge: the C prototype, which calls the
    /// IR function with the aggregates by address.
    pub(crate) fn define_adapter(&mut self, body: &Body, abi: &FnAbi) {
        let internal = abi.callee.trim_start_matches('@').to_string();
        let ret_ty = body.local(mir::RETURN_PLACE).ty;
        let mut decls = Vec::new();
        let mut args = Vec::new();
        let returns = !self.cx.is_zst(ret_ty);
        let ret_c = if returns { self.cx.cty(ret_ty) } else { "void".to_string() };
        let aggregate_ret = matches!(abi.ret, Repr::Aggregate(_));
        if aggregate_ret {
            decls.push("void *".to_string());
            args.push("&r".to_string());
        }
        for a in body.args() {
            let ty = body.local(a).ty;
            if self.cx.is_zst(ty) {
                continue;
            }
            decls.push(bridge_param_type(self, ty));
            let by_address = matches!(self.repr(ty), Repr::Aggregate(_));
            args.push(format!("{}p{}", if by_address { "&" } else { "" }, a.0));
        }
        if self.cx.typed.implicit_destructor_owner(body.owner).is_some() {
            decls.extend(["uint64_t", "void *", "bool *"].map(String::from));
            args.extend([AVAIL_PARAM, ORIGINAL_PARAM, UNPACKED_PARAM].map(String::from));
        }
        for p in &body.lending_flags {
            decls.push("bool".to_string());
            args.push(lending_flag(*p));
        }
        let internal_ret = if aggregate_ret || !returns { "void".to_string() } else { ret_c.clone() };
        let proto = self.cx.body_prototype(body);
        let mut code = format!("OOF_INTERNAL {internal_ret} {internal}({});\n{proto} {{\n", join_or_void(&decls));
        let call = format!("{internal}({})", args.join(", "));
        match (aggregate_ret, returns) {
            (true, _) => _ = writeln!(code, "    {ret_c} r;\n    {call};\n    return r;"),
            (false, true) => _ = writeln!(code, "    return {call};"),
            (false, false) => _ = writeln!(code, "    {call};"),
        }
        code.push_str("}\n");
        self.bridge.define_entry(code);
    }

    /// The ABI of a call of the function `def` with a MIR body, or of an `extern` function (through an adapter in
    /// the bridge if its signature has aggregates).
    pub(crate) fn fn_abi(&mut self, def: DefId) -> Gen<FnAbi> {
        if let Some(body) = self.cx.bodies.get(&def) {
            return Ok(self.body_abi(body));
        }
        self.extern_call(def)
    }

    /// The ABI of a call of the function `def` without a MIR body (an `extern` function, declared by the C parts
    /// under its private C name with the symbol of the function).
    fn extern_call(&mut self, def: DefId) -> Gen<FnAbi> {
        let sig = self.cx.typed.fns.get(&def).ok_or("a call of a function without signature")?.clone();
        let c_name = self.cx.fn_name(def);
        if !sig.is_extern {
            return Err(format!("a call of the function `{c_name}` without a body"));
        }
        let params: Vec<TyId> = sig.params.iter().map(|p| p.ty).filter(|t| !self.cx.is_zst(*t)).collect();
        let ret = self.repr(sig.result);
        let reprs: Vec<Repr> = params.iter().map(|t| self.repr(*t)).collect();
        let name = self.cx.program.def(def).name.clone();
        let symbol = if self.cx.headers.blocks() { name } else { without_block_roots(name) };
        let abi = FnAbi::opaque(global(&symbol), ret, reprs.clone());
        if !abi.internal {
            self.module.declare(&symbol, callee_of(&abi));
            return Ok(abi);
        }
        // the adapter calls the private C name, which the C parts have declared
        let adapter = format!("oofll_c_{}", def.0);
        let call = |args: &str| format!("{c_name}({args})");
        self.define_call_adapter(&adapter, sig.result, &params, None, call);
        let abi = FnAbi::new(global(&adapter), ret, reprs);
        self.module.declare(&adapter, callee_of(&abi));
        Ok(abi)
    }

    /// The ABI of a call through a function pointer of the function type `fn_ty` (the pointer is the first argument
    /// for an adapter) whose result has the type `result`.
    pub(crate) fn indirect_call(&mut self, fn_ty: TyId, result: TyId, fp: &Value) -> Gen<FnAbi> {
        let TyKind::Fn(fty) = self.cx.kind(fn_ty).clone() else { return Err("a call through a value that is not a function".into()) };
        let params: Vec<TyId> = fty.params.iter().copied().filter(|t| !self.cx.is_zst(*t)).collect();
        let ret = self.repr(result);
        let reprs: Vec<Repr> = params.iter().map(|t| self.repr(*t)).collect();
        let abi = FnAbi::opaque(fp.text.clone(), ret, reprs.clone());
        if !abi.internal {
            return Ok(abi);
        }
        let fp_ty = self.cx.cty(fn_ty);
        let adapter = format!("oofll_call_{}", fn_ty.0);
        let call = |args: &str| format!("fp({args})");
        self.define_call_adapter(&adapter, result, &params, Some(&fp_ty), call);
        let mut with_fp = vec![Repr::Scalar(AbiScalar::PTR)];
        with_fp.extend(reprs);
        let abi = FnAbi::new(global(&adapter), ret, with_fp);
        self.module.declare(&adapter, callee_of(&abi));
        Ok(abi)
    }

    /// Defines (once) the adapter `name` in the bridge that calls a C function with the parameter types `params`
    /// and the result type `result` (`call` builds the call from the argument list) with the aggregates by address;
    /// `fp`: the C type of a function pointer it takes first. A foreign function (`fp` is `None`) gets its arguments through
    /// an empty `asm`, because C has no `nobuiltin` for a call ([`FnAbi::opaque`]); a function pointer never holds one with
    /// aggregates ([`Ll::function_value`]).
    fn define_call_adapter(
        &mut self,
        name: &str,
        result: TyId,
        params: &[TyId],
        fp: Option<&str>,
        call: impl Fn(&str) -> String,
    ) {
        if self.module.declared(name).is_some() {
            return;
        }
        // the order of the internal ABI: the result address, then the parameters (the pointer first)
        let mut decls = Vec::new();
        let returns = !self.cx.is_zst(result);
        let aggregate_ret = matches!(self.repr(result), Repr::Aggregate(_));
        let ret_c = if returns { self.cx.cty(result) } else { "void".to_string() };
        if aggregate_ret {
            decls.push(format!("{ret_c} *r"));
        }
        if let Some(fp) = fp {
            decls.push(format!("{fp} fp"));
        }
        let mut args = Vec::new();
        let mut hidden = String::new();
        for (i, ty) in params.iter().enumerate() {
            let cty = self.cx.cty(*ty);
            if fp.is_none() {
                let value = if matches!(self.repr(*ty), Repr::Aggregate(_)) { format!("*a{i}") } else { format!("a{i}") };
                let _ = write!(hidden, "{cty} v{i} = {value}; __asm__(\"\" : \"+m\"(v{i})); ");
            }
            if matches!(self.repr(*ty), Repr::Aggregate(_)) {
                decls.push(format!("{cty} *a{i}"));
                args.push(format!("*a{i}"));
            } else {
                decls.push(format!("{cty} a{i}"));
                args.push(format!("a{i}"));
            }
        }
        if fp.is_none() {
            args = (0..params.len()).map(|i| format!("v{i}")).collect();
        }
        let call = call(&args.join(", "));
        let (ret, body) = match (aggregate_ret, returns) {
            (true, _) => ("void".to_string(), format!("*r = {call};")),
            (false, true) => (ret_c, format!("return {call};")),
            (false, false) => ("void".to_string(), format!("{call};")),
        };
        self.bridge.define(format!("{INLINE} {ret} {name}({}) {{ {hidden}{body} }}\n", join_or_void(&decls)));
    }
}

/// The declaration of a function with the ABI `abi`, called with the C ABI of scalars or as an internal function.
fn callee_of(abi: &FnAbi) -> Callee {
    let mut params = Vec::new();
    if let Repr::Aggregate(_) = abi.ret {
        params.push(AbiScalar::PTR);
    }
    params.extend(abi.params.iter().map(|p| match p {
        Repr::Scalar(s) => *s,
        _ => AbiScalar::PTR,
    }));
    let ret = match abi.ret {
        Repr::Scalar(s) => Some(s),
        _ => None,
    };
    Callee { ret, params, noreturn: false }
}

/// The C parameter list `decls` joined, or `void`.
fn join_or_void(decls: &[String]) -> String {
    if decls.is_empty() { "void".to_string() } else { decls.join(", ") }
}

/// The function that does the work of the runtime's function `name` in a program that keeps no metadata for the blocks
/// of `sal.heap` (`RootHeaders::blocks`): the one for plain blocks; any other function is itself.
fn without_block_roots(name: String) -> String {
    match name.strip_prefix("oofrt_block_") {
        Some(operation) => format!("oofrt_plain_block_{operation}"),
        None => name,
    }
}
