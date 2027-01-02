//! Instances of functions specialized for the closures passed to their parameters of function type (see
//! [`super`]): `g[main::lambda#1]` is `g` with its parameter `f` replaced by an empty `u0` parameter and the captures
//! of the closure appended as parameters, in which `f` is bound to the closure made of those parameters.

use std::collections::HashMap;

use super::{Bound, Cap, Job, MAX_INSTANCES, Origin, Shape, Specializer, Take};
use crate::datastructures::ir::hir::{Body, LocalDecl, LocalId, LocalKind};
use crate::datastructures::types::def::{Def, DefId};
use crate::datastructures::types::sigs::{ParamSig, Typed};
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::Program;
use crate::utils::items::item_path;

impl Specializer {
    /// The instance of the function `g` for the closures `bindings` (each with the position of its parameter, in the
    /// order of the parameters), requested first for closures written at `origins`: made (and queued for its body)
    /// the first time. `None` if the program has [`MAX_INSTANCES`] instances already.
    pub(super) fn instance(
        &mut self,
        program: &mut Program,
        typed: &mut Typed,
        g: DefId,
        bindings: Vec<(usize, Shape)>,
        origins: Vec<Origin>,
    ) -> Option<DefId> {
        let key = (g, bindings);
        if let Some(def) = self.instances.get(&key) {
            return Some(*def);
        }
        if self.instances.len() >= MAX_INSTANCES {
            return None;
        }
        let (_, bindings) = &key;
        let mut sig = typed.fns[&g].clone();
        // (the parameter positions count the receiver `this`, which the signature does not list)
        let receiver = usize::from(sig.receiver.is_some());
        let mut names = Vec::new();
        for (i, shape) in bindings {
            let param = &mut sig.params[i - receiver];
            param.ty = typed.common.unit;
            let prefix = param.name.clone();
            for (name, ty) in leaf_params(typed, shape) {
                sig.params.push(ParamSig { name: format!("{prefix}.{name}"), ty, mutable: false, cond: None });
            }
            names.push(shape_name(program, shape));
        }
        let source = program.def(g).clone();
        let name = format!("{}[{}]", source.name, names.join(", "));
        let def = program.defs.add(Def { name, is_pub: false, ..source });
        typed.fns.insert(def, sig);
        typed.closure_copy_of.insert(def, g);
        self.instances.insert(key.clone(), def);
        self.queue.push_back(Job::Instance { def, source: g, bindings: key.1, origins });
        Some(def)
    }
}

/// The name of a closure of shape `shape` in the names of instances: its lifted function, followed by the closures
/// it captures in brackets.
fn shape_name(program: &Program, shape: &Shape) -> String {
    let nested: Vec<String> = shape.caps.iter().flatten().map(|s| shape_name(program, s)).collect();
    match nested.is_empty() {
        true => item_path(program, shape.func),
        false => format!("{}[{}]", item_path(program, shape.func), nested.join(", ")),
    }
}

/// The names and types of the parameters an instance gets for a closure of shape `shape`: those of the captures of
/// its lifted function (the last parameters), nested closures flattened.
fn leaf_params(typed: &Typed, shape: &Shape) -> Vec<(String, TyId)> {
    let params = &typed.fns[&shape.func].params;
    let first = params.len() - shape.caps.len();
    let mut out = Vec::new();
    for (p, cap) in params[first..].iter().zip(&shape.caps) {
        match cap {
            None => out.push((p.name.clone(), p.ty)),
            Some(s) => out.extend(leaf_params(typed, s)),
        }
    }
    out
}

/// The body of the instance `def` of the function whose body is `source`, for the closures `bindings` written at
/// `origins`: the parameters bound to closures become `u0` parameters, the closures' captures are appended as
/// parameters. Returns the body and the closures its parameters are bound to.
pub(super) fn instance_body(
    typed: &Typed,
    source: &Body,
    def: DefId,
    bindings: &[(usize, Shape)],
    origins: &[Origin],
) -> (Body, HashMap<LocalId, Bound>) {
    let mut body = source.clone();
    body.owner = def;
    let sig = &typed.fns[&def];
    let mut next_param = source.params.len();
    let mut bound = HashMap::new();
    for ((i, shape), origin) in bindings.iter().zip(origins) {
        let param = body.params[*i];
        body.locals[param.0 as usize].ty = typed.common.unit;
        let decl = body.locals[param.0 as usize].clone();
        let mut add_param = || {
            let p = &sig.params[next_param - usize::from(sig.receiver.is_some())];
            next_param += 1;
            let local = LocalId(body.locals.len() as u32);
            let name = p.name.clone();
            body.locals.push(LocalDecl { name, ty: p.ty, mutable: false, kind: LocalKind::Param, cond: None, ..decl.clone() });
            body.params.push(local);
            (local, p.ty)
        };
        bound.insert(param, bound_param(typed, shape, origin, &mut add_param));
    }
    (body, bound)
}

/// The closure of shape `shape` written at `origin` that a parameter of an instance is bound to, made of the
/// parameters `add_param` adds for its captures (in order).
fn bound_param(typed: &Typed, shape: &Shape, origin: &Origin, add_param: &mut dyn FnMut() -> (LocalId, TyId)) -> Bound {
    let caps = shape.caps.iter().map(|c| match c {
        // (a closure that moves a value is only passed on to the closure that captures it: the value is moved on)
        None => {
            let (local, ty) = add_param();
            let take = if typed.is_copy_assuming(ty, false) { Take::Copy } else { Take::Move };
            Cap::Leaf { local, take }
        }
        Some(s) => Cap::Nested(bound_param(typed, s, origin, add_param)),
    });
    Bound::new(shape.func, caps.collect(), origin.clone())
}
