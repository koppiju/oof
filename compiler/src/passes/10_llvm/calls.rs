//! Calls of the C parts from the IR: the runtime (through its wrappers in the bridge), the glue of the C backend and
//! the helpers of the bridge. All of them take and return scalars and pointers only.

use super::Ll;
use super::ir::{FnBuilder, Value, global};
use super::module::Callee;

/// Emits the call of the function `name` with the signature `callee` and returns its result; a call that does not
/// return ends the block.
fn emit(b: &mut FnBuilder, name: &str, callee: &Callee, args: &[Value]) -> Option<Value> {
    debug_assert_eq!(callee.params.len(), args.len(), "the arguments of `{name}`");
    let list: Vec<String> = callee
        .params
        .iter()
        .zip(args)
        .map(|(p, a)| {
            debug_assert_eq!(p.ty, a.ty, "argument of `{name}`");
            format!("{} {}", p.param(), a.text)
        })
        .collect();
    let ret = callee.ret.map_or_else(|| "void".to_string(), |r| r.ret());
    let call = format!("call {ret} {}({})", global(name), list.join(", "));
    let result = match callee.ret {
        Some(r) => Some(b.value(r.ty, call)),
        None => {
            b.emit(call);
            None
        }
    };
    if callee.noreturn {
        b.terminate("unreachable");
    }
    result
}

impl Ll<'_, '_> {
    /// Calls the runtime function `name` (`bridge::RUNTIME`) with `args`; returns its result.
    pub(crate) fn rt(&mut self, b: &mut FnBuilder, name: &str, args: &[Value]) -> Option<Value> {
        let (wrapper, callee) = self.bridge.runtime(name);
        self.module.declare(&wrapper, callee.clone());
        emit(b, &wrapper, &callee, args)
    }

    /// Calls the glue function `name` of the C backend, which takes pointers (`T *p`, a site) and returns nothing.
    pub(crate) fn call_glue(&mut self, b: &mut FnBuilder, name: &str, args: &[Value]) {
        let params = args.iter().map(|_| super::ir::AbiScalar::PTR).collect();
        let callee = Callee { ret: None, params, noreturn: false };
        self.module.declare(name, callee.clone());
        emit(b, name, &callee, args);
    }

    /// Calls the helper with the C parameters `params` and the statements `body` (`Bridge::helper`) with `args`.
    pub(crate) fn call_helper(&mut self, b: &mut FnBuilder, params: &[(String, &str)], body: &str, args: &[Value]) {
        let (name, callee) = self.bridge.helper(params, body);
        self.module.declare(&name, callee.clone());
        emit(b, &name, &callee, args);
    }
}
