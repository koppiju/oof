//! Expressions: the dispatcher over all expression kinds, literals, names and array literals
//! (`docs/language-reference/src/expr/index.md`). The other expression kinds are checked in the sub-modules.

mod arg_matching;
mod assume;
mod attr_reads;
mod bare_variants;
mod blocks;
mod calls;
pub(super) mod claims;
mod collect;
mod collections;
mod concurrency;
mod constant_patterns;
mod control_flow;
mod default_args;
mod else_errors;
mod error_traces;
mod errors;
mod exhaustiveness;
pub(super) mod for_loops;
mod format;
pub(super) mod inner_locks;
pub(super) mod inner_order;
mod read_locks;
mod iterators;
mod joint_assign;
mod lambda_args;
mod lambdas;
mod membership;
mod memory;
mod method_list;
pub(super) mod methods;
mod move_calls;
mod no_method;
mod operators;
mod optionals;
pub(super) mod overloads;
mod patterns;
mod range_values;
mod predicates;
mod private_destructor;
mod results;
mod sequence_cmp;
mod conversions;
mod string_patterns;
pub(super) mod sync_access;
mod templates;
mod tuples;
mod type_patterns;
mod unpacking;
mod unsafe_code;
mod user_index;

use self::calls::CallSite;
use super::infer::{InferTable, beyond_float_range};
use super::types::{int_suffix_ty, primitive};
use super::body::OutcomeUse;
use super::{Checker, name_span, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::VariantSig;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::lexer::FloatSuffix;
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

pub(super) use constant_patterns::ConstantKey;
pub(super) use memory::is_builtin_receiver;
pub(super) use patterns::visible_constants;

/// What the context expects of an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Expect {
    None,
    /// the value is not used: the expression is a statement, or the last one of a block whose value is not used
    Unused,
    /// a type that guides the typing of literals such as `none`, but is not enforced
    Hint(TyId),
    /// the expression must be converted to this type (branches of block-like expressions are converted
    /// individually)
    Coerce(TyId),
    /// a parameter type of a generic call whose type arguments are not inferred yet (`Tree[T]::Node`): it only tells
    /// what a name stands for (a variant without its enum, a nested type without its struct)
    Names(TyId),
}

impl Expect {
    pub(super) fn ty(self) -> Option<TyId> {
        match self {
            Expect::None | Expect::Unused | Expect::Names(_) => None,
            Expect::Hint(t) | Expect::Coerce(t) => Some(t),
        }
    }

    /// The type whose variants and nested type names stand for themselves.
    pub(super) fn naming_ty(self) -> Option<TyId> {
        match self {
            Expect::Names(t) => Some(t),
            _ => self.ty(),
        }
    }

    /// The same kind of expectation for a component type.
    pub(super) fn with(self, ty: TyId) -> Expect {
        match self {
            Expect::Coerce(_) => Expect::Coerce(ty),
            _ => Expect::Hint(ty),
        }
    }

    /// The expected type as a mere hint (for operands, whose conversion is decided by the operator).
    pub(super) fn hint(self) -> Expect {
        self.ty().map(Expect::Hint).unwrap_or(Expect::None)
    }
}

/// The value of an integer literal, negated for the operand of a unary `-`.
fn signed(value: u64, negative: bool) -> i128 {
    if negative { -(value as i128) } else { value as i128 }
}

/// Strips parentheses.
pub(super) fn unparen(e: &ast::Expr) -> &ast::Expr {
    match &e.kind {
        ast::ExprKind::Paren(inner) => unparen(inner),
        _ => e,
    }
}

impl<'p> Checker<'p> {
    /// Checks `e` and converts it to `ty`.
    pub(super) fn check_coerce(&mut self, e: &ast::Expr, ty: TyId) -> ExprId {
        self.check_expr(e, Expect::Coerce(ty))
    }

    pub(super) fn check_expr(&mut self, e: &ast::Expr, ex: Expect) -> ExprId {
        let mut id = self.check_expr_kind(e, ex);
        if self.expects_no_value(ex) {
            id = self.ignoring_result(id);
        }
        match ex {
            Expect::Coerce(t) => self.coerce(id, t),
            _ => id,
        }
    }

    /// The expectation for a component of the expected type (e.g. the payload of `?T`), which `component`
    /// selects from the kind of the expected type; `Expect::None` if it has no such component.
    fn expect_component(&mut self, ex: Expect, component: impl Fn(TyKind) -> Option<TyId>) -> Expect {
        match ex.ty().map(|t| self.kind_of(t)).and_then(component) {
            Some(t) => ex.with(t),
            None => Expect::None,
        }
    }

    /// Checks an expression without the final conversion to an expected type.
    fn check_expr_kind(&mut self, e: &ast::Expr, ex: Expect) -> ExprId {
        use ast::ExprKind as K;
        let (span, origin) = (e.span, e.id);
        let outcome_use = std::mem::take(&mut self.b.outcome_use);
        match &e.kind {
            K::Lit(lit) => self.check_lit(lit, false, span, origin),
            K::Path { path, type_args } => self.check_path_expr(path, type_args, ex, span, origin),
            K::This => match self.b.this_local {
                Some(l) => self.local_expr(l, span, origin),
                None if let Some(d) = self.sibling_in_default("this", span) => self.reject(d, origin),
                None => {
                    let d = self
                        .err(span, "`this` can only be used in methods")
                        .note("`this` is the receiver of a method declared `.name(..)` or `mut.name(..)`")
                        .hint("declare the function as a method of the type, or pass the value as a parameter");
                    self.reject(d, origin)
                }
            },
            K::None => self.check_none(ex, span, origin),
            K::Some(inner) => self.check_some(inner, ex, span, origin),
            K::List(xs) => self.check_list(xs, ex, span, origin),
            K::Repeat { elem, count } => self.check_repeat(elem, count, ex, span, origin),
            K::Paren(inner) => self.check_expr_kind(inner, ex),
            K::Tuple { elems, names } => self.check_tuple(elems, names, ex, span, origin),
            K::Block(b) => self.check_block(b, ex),
            K::Unsafe(inner) => {
                self.b.unsafe_blocks.push(span);
                let v = self.check_expr(inner, ex);
                self.b.unsafe_blocks.pop();
                let ty = self.ety(v);
                self.add_expr(ExprKind::Unsafe(v), ty, span, origin)
            }
            K::Unary { op, operand } => self.check_unary(*op, operand, ex, span, origin),
            K::Link { mutable, operand } => self.check_link(*mutable, operand, ex, span, origin),
            K::New(inner) => self.check_new(inner, ex, span, origin),
            K::NewBuffer(t) => self.check_new_buffer(t, span, origin),
            K::Discard(inner) => {
                let v = self.check_expr(inner, Expect::None);
                let t = self.ety_default(v);
                if self.is_result_value(t) {
                    self.report_lost_result(t, inner.span);
                }
                let unit = self.common.unit;
                self.add_expr(ExprKind::Discard(v), unit, span, origin)
            }
            K::Assume(cond) => self.check_assume(cond, span, origin),
            K::Ensure(cond) => self.check_ensure(cond, span, origin),
            K::Binary { op, lhs, rhs } => self.check_binary(*op, lhs, rhs, ex, span, origin),
            K::In { negated, elem, seq } => self.check_in(*negated, elem, seq, span, origin),
            K::FStr(parts) => self.check_fstring_value(parts, ex, span, origin),
            K::Template { content, holes } => self.check_template(*content, holes, ex, span, origin),
            K::Assign { op, place, value } => self.check_assign(*op, place, value, span, origin),
            K::Cast { expr, ty } => self.check_cast(expr, ty, span, origin),
            K::Range { lo, hi, inclusive } => {
                self.check_range_value([lo.as_deref(), hi.as_deref()], *inclusive, ex, span, origin)
            }
            K::Call { .. } | K::MethodCall { .. } => {
                // the outcome is stored where a result is expected or a variable takes it (D228)
                let call = self.check_call_expr(e, ex).expect("a call");
                if self.expects_result(ex) {
                    return call;
                }
                match outcome_use {
                    OutcomeUse::Store => self.store_outcome(call),
                    OutcomeUse::Handle => self.require_handled(call, None),
                    OutcomeUse::NonResultPattern(pat) => self.require_handled(call, Some(pat)),
                }
            }
            K::Field { base, name } => self.check_field(base, name, span, origin),
            K::Index { base, index } => self.check_index(base, index, ex, span, origin),
            K::Unwrap(inner) => self.check_unwrap(inner, span, origin),
            K::Abort(call) => self.check_abort(call, span, origin),
            K::Catch { expr, handler } => self.check_catch(expr, handler, ex, span, origin),
            K::Forward(call) => self.check_forward(call, span, origin),
            K::OptChain(inner) => self.check_opt_chain(inner, ex, span, origin),
            K::OptBind(_) => self.chain_payload(e.id, span, origin),
            K::Oof { error, abort } => self.check_oof(error, *abort, span, origin),
            K::If { cond, then, else_ } => self.check_if(cond, then, else_.as_deref(), ex, span, origin),
            K::While { cond, body, invariant, measure } => {
                self.check_while(cond, body, (invariant.as_deref(), measure.as_deref()), span, origin)
            }
            K::Loop { body, invariant, measure } => {
                self.check_loop(body, (invariant.as_deref(), measure.as_deref()), ex, span, origin)
            }
            K::For { binder, ty, binding, iter, body, invariant } => {
                let invariant = invariant.as_deref();
                let parts = for_loops::ForParts { binder: *binder, ty: ty.as_ref(), binding, iter, body, invariant };
                if let Expect::Coerce(t) = ex
                    && let t = self.resolve(t)
                    && let Some(id) = self.check_for_implicit_init(parts, t, span, origin)
                {
                    return id;
                }
                self.check_for(parts, collect::CollectInto::Expected(ex), span, origin)
            }
            K::Match { scrutinee, arms } => self.check_match(scrutinee, arms, ex, span, origin),
            K::Lock { targets, body } => self.check_lock(targets, body, ex, span, origin),
            K::Spawn { executor, keyword, body } => self.check_spawn(executor.as_deref(), *keyword, body, ex, span, origin),
            K::Return(value) => self.check_return(value.as_deref(), span, origin),
            K::Break { value } => self.check_break(value.as_deref(), span, origin),
            K::Continue => self.check_continue(span, origin),
            K::Unreachable { reason } => {
                let never = self.common.never;
                self.add_expr(ExprKind::Unreachable(reason.clone()), never, span, origin)
            }
            K::Lambda { params, body } => self.check_lambda(params, body, ex, span, origin),
            K::Typeof(inner) => {
                let v = self.check_expr(inner, Expect::None);
                let t = self.ety_default(v);
                let name = self.ty_str_qualified(t);
                self.str_literal(name.into_bytes(), span, origin)
            }
            K::Sizeof(t) => {
                let ty = self.lower_ty(t);
                let usize = self.common.usize;
                self.add_expr(ExprKind::SizeOf(ty), usize, span, origin)
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // literals (`docs/language-reference/src/lexical/literals.md`)
    // --------------------------------------------------------------------------------------------

    /// Checks a literal, `negative` for the operand of a unary `-` (so that e.g. `-128i8` is in range).
    /// Unsuffixed numbers get an inference variable.
    fn check_lit(&mut self, lit: &ast::Lit, negative: bool, span: Span, origin: ast::NodeId) -> ExprId {
        let ty = self.lit_ty(lit, negative, span);
        let kind = match lit {
            ast::Lit::Int { value, .. } => ExprKind::Lit(Lit::Int(signed(*value, negative) as u128)),
            ast::Lit::Float { value, .. } => ExprKind::Lit(Lit::Float(if negative { -*value } else { *value })),
            ast::Lit::Bool(b) => ExprKind::Lit(Lit::Bool(*b)),
            ast::Lit::Char(c) => ExprKind::Lit(Lit::Char(*c)),
            ast::Lit::Str(s) => ExprKind::Str(s.clone()),
        };
        self.add_expr(kind, ty, span, origin)
    }

    /// The type of a literal (see [`Self::check_lit`]); reports a suffixed number out of its type's range.
    pub(super) fn lit_ty(&mut self, lit: &ast::Lit, negative: bool, span: Span) -> TyId {
        match lit {
            ast::Lit::Int { value, suffix: Some(s) } => {
                let (it, v) = (int_suffix_ty(*s), signed(*value, negative));
                let (lo, hi) = it.range();
                if negative && !it.is_signed() && v < lo {
                    self.error_because(
                        span,
                        format!("cannot negate a value of the unsigned type `{}`", it.name()),
                        format!("`{}` has no negative values", it.name()),
                        "use a signed type, e.g. the suffix `i64`",
                    );
                } else if (v < lo || v > hi) && !self.error_reported_at(self.module, span) {
                    self.error_because(
                        span,
                        format!("integer literal `{}` does not fit in `{}`", v, it.name()),
                        format!("the range of `{}` is {lo}..={hi}", it.name()),
                        "use a wider type, or a value in the range",
                    );
                }
                self.types.int(it)
            }
            ast::Lit::Int { value, suffix: None } => {
                let t = self.infer.new_int(&mut self.types, signed(*value, negative), span);
                if negative {
                    let var = InferTable::var_of(&self.types, t).unwrap();
                    self.infer.mark_signed(var);
                }
                t
            }
            ast::Lit::Float { value, suffix } => {
                let v = if negative { -*value } else { *value };
                match suffix {
                    Some(FloatSuffix::F32) => {
                        if beyond_float_range(v, FloatTy::F32) {
                            self.float_out_of_range(v, span, self.common.f32);
                        }
                        self.common.f32
                    }
                    Some(FloatSuffix::F64) => self.common.f64,
                    None => self.infer.new_float(&mut self.types, v, span),
                }
            }
            ast::Lit::Bool(_) => self.common.bool,
            ast::Lit::Char(_) => self.common.char,
            ast::Lit::Str(s) => self.types.str_literal(&self.common, s.len()),
        }
    }

    /// A string literal with the `bytes`: a link `&[char; N]` to static storage (D136). It becomes a slice `[]char`
    /// only where one is expected ([`coerce_impl`](Self::coerce_impl)).
    fn str_literal(&mut self, bytes: Vec<u8>, span: Span, origin: ast::NodeId) -> ExprId {
        let t = self.types.str_literal(&self.common, bytes.len());
        self.add_expr(ExprKind::Str(bytes), t, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // names
    // --------------------------------------------------------------------------------------------

    /// A use of local `l`. `sync` variables can only be named in `lock` targets; the binding of a `lock` stands
    /// for the locked place (`docs/language-reference/src/concurrency.md`).
    pub(super) fn local_expr(&mut self, l: hir::LocalId, span: Span, origin: ast::NodeId) -> ExprId {
        let decl = self.b.local(l);
        let (ty, sync, name) = (decl.ty, decl.sync, decl.name.clone());
        if sync && !self.may_be_sync(origin) {
            let decl = self.here(self.b.local(l).span, format!("`{name}` is declared `sync` here"));
            let what = format!("the `sync` variable `{name}`");
            let d = self.sync_outside_lock(span, origin, &what, Some(decl));
            self.emit(d);
        }
        let id = self.add_expr(ExprKind::Local(l), ty, span, origin);
        if self.b.info(l).lock_alias
            && let TyKind::Link { target, .. } = self.kind_of(ty)
        {
            return self.add_expr(ExprKind::Deref(id), target, span, origin);
        }
        id
    }

    fn check_path_expr(
        &mut self,
        path: &ast::Path,
        type_args: &[ast::Type],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if self.reject_nested_type_args(path, type_args, span) || self.misses_alias_args(path, type_args) {
            return self.error_expr(span, origin);
        }
        let explicit = self.leading_args(path, type_args);
        if let [segment] = path.segments.as_slice() {
            if let Some(l) = self.local_at(&segment.name, segment.span) {
                return self.local_expr(l, span, origin);
            }
            if let Some(value) = self.const_param_value(segment, span, origin) {
                return value;
            }
            if primitive(&segment.name).is_some() {
                let n = &segment.name;
                let d = self
                    .err(span, format!("`{}` is a type, not a value", n))
                    .hint(format!("convert a value to `{n}` with `{n}(x)` or `x as {n}`"));
                return self.reject(d, origin);
            }
        }
        let name = path_str(path);
        match self.variant_by_path(path, "", span) {
            Ok(Some((id, via))) => {
                // a variant named through a union enum (`X::V`) is converted into it (D234)
                let own = self.variant_ty(id);
                let e = self.add_expr(ExprKind::Const(id), own, span, origin);
                return self.try_coerce_in_place(e, via).unwrap_or(e);
            }
            Err(()) => return self.error_expr(span, origin),
            Ok(None) => {}
        }
        if let Some((ty, fs)) = self.primitive_assoc_fns(path) {
            if fs.iter().all(|f| self.is_assoc_constant(*f)) {
                return self.assoc_constant_value(path, &explicit, &fs, Some(ty), ex, span, origin);
            }
            let d = self
                .err(span, format!("`{name}` is a function, not a value"))
                .hint(format!("call it: `{name}(..)`"));
            return self.reject(d, origin);
        }
        let Ok(found) = self.value_path(path, ex) else { return self.error_expr(span, origin) };
        match found {
            None => {
                if let Some(t) = ex.ty() {
                    self.b.unresolved_names.push((span, t));
                }
                if let Some(d) = self.sibling_in_default(&name, span) {
                    return self.reject(d, origin);
                }
                let d = self.err(span, format!("cannot find value `{}` in this scope", name));
                let otherwise = "declare the variable before its use, or import the module that declares the global";
                let d = self
                    .hidden_nested_type(d, path, ex.naming_ty())
                    .unwrap_or_else(|d| self.unknown_name_hint(d, path, otherwise));
                self.reject(d, origin)
            }
            Some(Binding::Module(_)) => {
                let d = self
                    .err(span, format!("`{}` is a module, not a value", name))
                    .hint(format!("name an item of the module: `{name}::x`"));
                self.reject(d, origin)
            }
            Some(Binding::Fns(fs)) if self.reject_ctor_path(path, &fs, span) => self.error_expr(span, origin),
            Some(Binding::Fns(fs)) if fs.iter().all(|f| self.is_assoc_constant(*f)) => {
                self.assoc_constant_value(path, &explicit, &fs, None, ex, span, origin)
            }
            Some(Binding::Fns(fs)) => {
                let known = self.args_of_path(path, &fs, &explicit);
                self.fn_ref(&name, &fs, &known, ex, CallSite { span, name: name_span(path), origin })
            }
            Some(Binding::Def(d)) => match self.program.def(d).kind {
                DefKind::Static => {
                    if self.is_sync_static(d) && !self.may_be_sync(origin) {
                        let label = self.def_label(d, format!("`{name}` is declared `sync` here"));
                        let what = format!("the `sync` global `{name}`");
                        let d = self.sync_outside_lock(span, origin, &what, Some(label));
                        self.emit(d);
                    }
                    self.check_pure_global(d, &name, span);
                    let ty = self.static_tys.get(&d).copied().unwrap_or(self.common.error);
                    self.add_expr(ExprKind::Static(d), ty, span, origin)
                }
                DefKind::Variant => {
                    let parent = self.program.def(d).parent.unwrap();
                    if self.variant_has_payload(d) {
                        let label = self.def_label(d, format!("`{name}` is declared here with a payload"));
                        let d = self
                            .err(span, format!("the variant `{}` has a payload", name))
                            .with_label(label)
                            .hint(format!("construct a value with its payload: `{}(..)`", name));
                        return self.reject(d, origin);
                    }
                    let ext = self.ext_prefix(path);
                    let ex = if ext.is_some() { Expect::None } else { ex };
                    let known = self.args_of_variant_path(path, d, &explicit);
                    let args = self.payload_free_variant_args(parent, known, ex, span);
                    let ty = self.types.intern(TyKind::Enum { def: parent, args });
                    let v = self.add_expr(ExprKind::Const(d), ty, span, origin);
                    // a variant named through an `ext` type is a value of it (D150)
                    match ext {
                        Some(ext) => self.as_ext_value(ext, v),
                        None => v,
                    }
                }
                DefKind::Struct | DefKind::Enum | DefKind::Primitive | DefKind::Extension => {
                    let d = self
                        .err(span, format!("`{}` is a type, not a value", name))
                        .hint(format!("call it to construct a value: `{}(..)`", name));
                    self.reject(d, origin)
                }
                kind => {
                    let label = self.def_label(d, format!("`{name}` is declared here as {}", kind.described()));
                    let d = self
                        .err(span, format!("`{}` is not a value", name))
                        .with_label(label)
                        .hint("use a variable, a global, a function or a constant here");
                    self.reject(d, origin)
                }
            },
        }
    }

    /// The type arguments of the generic enum `def` for a payload-free variant: explicit (`E::V[T]`) or those
    /// of the expected type.
    fn payload_free_variant_args(&mut self, def: DefId, mut explicit: Vec<TyId>, ex: Expect, span: Span) -> Vec<TyId> {
        let g = self.generics_of(def);
        if g.is_empty() {
            return vec![];
        }
        if explicit.len() == g.len() {
            self.require_bounds(def, &g, &mut explicit, span);
            return explicit;
        }
        let ex = self.enum_expectation(ex);
        if let Some(TyKind::Enum { def: d, args }) = ex.ty().map(|t| self.kind_of(t))
            && d == def
        {
            return args;
        }
        self.finish_inference(def, vec![None; g.len()], None, span)
    }

    /// The type arguments that `path` with the arguments `explicit` gives the enum of the `variant` it names.
    pub(super) fn args_of_variant_path(&mut self, path: &ast::Path, variant: DefId, explicit: &[TyId]) -> Vec<TyId> {
        match self.program.def(variant).parent {
            Some(def) => self.args_of_member_path(path, def, explicit),
            None => explicit.to_vec(),
        }
    }

    /// Whether the enum variant `variant` has a payload.
    pub(super) fn variant_has_payload(&self, variant: DefId) -> bool {
        self.variant_sig(variant).is_some_and(|(_, v)| !v.fields.is_empty())
    }

    /// The enum of the variant `variant` and the variant's signature.
    pub(super) fn variant_sig(&self, variant: DefId) -> Option<(DefId, VariantSig)> {
        let parent = self.program.def(variant).parent?;
        let v = self.enums.get(&parent)?.variants.iter().find(|v| v.def == variant)?;
        Some((parent, v.clone()))
    }

    /// A function used as a value (`docs/language-reference/src/types/functions.md`). Among overloads, the expected function
    /// pointer type selects one. A generic function is instantiated with the type arguments `known` from the path (those
    /// of the type first, which select the impl) or those that make its type the expected one.
    fn fn_ref(
        &mut self,
        name: &str,
        fs: &[DefId],
        known: &[TyId],
        ex: Expect,
        CallSite { span, name: name_span, origin }: CallSite,
    ) -> ExprId {
        if let Some(kind) = fs.first().and_then(|f| self.program.intrinsics.get(f)).copied()
            && kind.is_memory_predicate()
        {
            return self.predicate_value(kind, span, origin);
        }
        if fs.iter().any(|f| self.program.intrinsics.contains_key(f)) {
            let d = self
                .err(span, format!("the built-in function `{}` cannot be used as a value", name))
                .note("built-in functions are implemented by the compiler and have no address")
                .hint(format!("wrap the call in a function or lambda: `(x) => {name}(..)`"));
            return self.reject(d, origin);
        }
        let fs = self.check_visible_fns(name, fs, name_span, None);
        let expected = ex.ty().map(|t| self.resolve(t));
        let mut fn_tys = Vec::new();
        let of_instance = self.fns_of_instance(name, &fs, known, span);
        if of_instance.is_empty() {
            return self.error_expr(span, origin);
        }
        for (f, known) in of_instance {
            let Some(sig) = self.fns.get(&f) else { continue };
            if sig.receiver.is_some() {
                continue;
            }
            let generic = self.types.intern(TyKind::Fn(sig.fn_ty()));
            let n = self.generics_of(f).len();
            let ty_args = if n == 0 {
                vec![]
            } else if known.len() == n {
                known
            } else {
                let mut subst = vec![None; n];
                if let Some(t) = expected {
                    self.match_ty(generic, t, &mut subst);
                }
                match subst.into_iter().collect::<Option<Vec<TyId>>>() {
                    Some(args) => args,
                    None => continue,
                }
            };
            let ty = self.types.subst(generic, &ty_args);
            fn_tys.push((f, ty, ty_args));
        }
        let chosen = match expected {
            // (functions of two instances may have the same type: the path has to say which one)
            Some(t) if fn_tys.iter().filter(|(_, ft, _)| *ft == t).count() == 1 => {
                fn_tys.iter().position(|(_, ft, _)| *ft == t)
            }
            _ if fn_tys.len() == 1 => Some(0),
            _ => None,
        };
        match chosen {
            Some(i) => {
                let (f, ty, mut ty_args) = fn_tys.swap_remove(i);
                self.check_destructor_value(f, name, span);
                if !ty_args.is_empty() {
                    let g = self.generics_of(f);
                    self.require_bounds(f, &g, &mut ty_args, span);
                }
                self.add_expr(ExprKind::FnRef { def: f, ty_args }, ty, span, origin)
            }
            None if fn_tys.is_empty() && fs.iter().any(|f| !self.generics_of(*f).is_empty()) => {
                let d = self
                    .err(span, format!("cannot infer the type arguments of the generic function `{}`", name))
                    .note("a function used as a value has no arguments to infer the type arguments from")
                    .hint(format!("give them explicitly: `{}[..]`", name));
                self.reject(d, origin)
            }
            None if fn_tys.is_empty() => self.unsupported_expr(span, origin, "methods as values are"),
            None => {
                let msg = format!("`{}` is overloaded; cannot determine which function is meant", name);
                let mut d = self.err(span, msg);
                for f in &fs {
                    d = d.with_label(self.def_label(*f, format!("an overload of `{name}` is declared here")));
                }
                let d = d
                    .note("the expected function pointer type selects the overload")
                    .hint("declare the type of the variable: `fn R (P..) f = ..`");
                self.reject(d, origin)
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // array literals (`docs/language-reference/src/types/arrays.md`)
    // --------------------------------------------------------------------------------------------

    /// `[a, b, c]`: the elements have one common type, taken from the expected array type if there is one. Where a
    /// type with an implicit constructor taking a sequence is the target, the literal is its argument
    /// (`collections.rs`).
    fn check_list(&mut self, xs: &[ast::Expr], ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        if let Expect::Coerce(t) = ex
            && let t = self.resolve(t)
            && let Some(id) = self.check_list_for_implicit_init(xs, t, span, origin)
        {
            return id;
        }
        let (ids, elem) = self.check_list_elements(xs, ex, span);
        let ty = self.types.array(elem, xs.len() as u64);
        self.add_expr(ExprKind::List(ids), ty, span, origin)
    }

    /// The elements of the list literal `xs` (at `span`) and their common type, taken from the expected array or slice
    /// type if there is one; `never` for an empty list without one.
    fn check_list_elements(&mut self, xs: &[ast::Expr], ex: Expect, span: Span) -> (Vec<ExprId>, TyId) {
        let elem_expect = match ex.ty().map(|t| self.kind_of(t)) {
            Some(TyKind::Array { elem, .. } | TyKind::Buffer(elem)) => Some(elem),
            // (an empty list has no storage that a slice could link to: `empty_list.rs`)
            Some(TyKind::Slice { elem, .. }) if !xs.is_empty() => Some(elem),
            _ => None,
        };
        let mut ids: Vec<ExprId> = Vec::new();
        let elem = match elem_expect {
            Some(t) => {
                for x in xs {
                    ids.push(self.check_expr(x, ex.with(t)));
                }
                if matches!(ex, Expect::Coerce(_)) {
                    t
                } else {
                    match self.join_branches(&mut ids) {
                        Some(t) => t,
                        None => {
                            self.report_list_mismatch(span, &ids);
                            self.common.error
                        }
                    }
                }
            }
            None => {
                for x in xs {
                    let hint = ids.first().map(|f| Expect::Hint(self.ety(*f))).unwrap_or(Expect::None);
                    ids.push(self.check_expr(x, hint));
                }
                if xs.is_empty() {
                    self.common.never
                } else {
                    match self.join_branches(&mut ids) {
                        Some(t) => t,
                        None => {
                            self.report_list_mismatch(span, &ids);
                            self.common.error
                        }
                    }
                }
            }
        };
        if self.is_zero_sized_value_ty(elem) {
            self.error_because(
                span,
                "array elements cannot have type `u0`",
                "`u0` has no values to store",
                "store values of another type, or count the elements instead",
            );
        }
        (ids, elem)
    }

    /// `[e; n]` with a constant `n`: a copy value is copied `n` times; a value of a move type implementing `Clone`
    /// is cloned `n - 1` times and moved into the last element (monomorphization expands it, see
    /// `passes::monomorphization::repeat`).
    fn check_repeat(
        &mut self,
        elem: &ast::Expr,
        count: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let elem_ex = self.expect_component(ex, |k| match k {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => Some(elem),
            _ => None,
        });
        let v = self.check_expr(elem, elem_ex);
        // a count computed in a later stage of compile-time evaluation, or not computable (reported, D238)
        if self.const_pending(self.module, count) {
            return self.add_expr(ExprKind::Error, self.common.error, span, origin);
        }
        let Some(n) = self.array_len(count, "the length of a repetition cannot be negative") else {
            return self.error_expr(span, origin);
        };
        let et = self.ety(v);
        self.check_repeatable(elem.span, et);
        let ty = self.types.intern(TyKind::Array { elem: et, len: n });
        self.add_expr(ExprKind::Repeat { elem: v, count: n }, ty, span, origin)
    }

    /// Checks that a value of type `ty`, the element at `span` of a repetition `[x; n]`, can be copied or cloned. A type with
    /// an open literal is checked again for the type that the literal takes.
    pub(super) fn check_repeatable(&mut self, span: Span, ty: TyId) {
        match self.unrepeatable(span, ty) {
            Some(d) => self.emit(d),
            None => self.recheck_repetition(span, ty),
        }
    }

    /// Whether `[x; n]` can be built from an `x` of type `ty`.
    pub(super) fn is_repeatable(&mut self, ty: TyId) -> bool {
        self.is_copy(ty) || self.lang.clone.is_some_and(|c| self.implements(ty, c))
    }

    /// The error that the element at `span` of a repetition has the move type `ty` without `Clone`, `None` if it can be
    /// repeated.
    pub(super) fn unrepeatable(&mut self, span: Span, ty: TyId) -> Option<Diag> {
        if self.is_repeatable(ty) {
            return None;
        }
        let ts = self.ty_str(ty);
        let hint = match self.kind_of(ty) {
            TyKind::Param { name, .. } => format!("add the bound `Clone` to the type parameter: `{name}: Clone`"),
            TyKind::Struct { .. } | TyKind::Enum { .. } => {
                format!("declare the type `@impl(Clone)`, or implement `Clone` for `{ts}`")
            }
            _ => "build the elements one by one, or repeat a value of a copy type".to_string(),
        };
        let d = self
            .err(span, format!("cannot repeat a value of the move type `{ts}`: it does not implement `Clone`"))
            .note("`[x; n]` fills the array with copies of `x`; a move type is cloned `n - 1` times and moved into the \
                   last element, which needs `Clone`")
            .hint(hint);
        Some(d)
    }

    /// Reports the elements `ids` of the list literal at `span`, which have no common type.
    fn report_list_mismatch(&mut self, span: Span, ids: &[ExprId]) {
        let found = self.quoted_types(ids);
        let msg = format!("the elements of an array literal must have the same type, found {}", found);
        let mut d = self.err(span, msg);
        for id in ids {
            let ts = self.ety(*id);
            let ts = self.ty_str(ts);
            d = d.local_label(self.ex(*id).span, format!("this element has type `{ts}`"));
        }
        let d = d
            .note("an array stores values of one type")
            .hint("convert the elements to one type (e.g. with `as`), or declare the element type: `[T; n] a = [..]`");
        self.emit(d);
    }

    /// The types of `ids` for diagnostics: "`a`, `b`, `c`".
    pub(super) fn quoted_types(&mut self, ids: &[ExprId]) -> String {
        let tys: Vec<String> = ids
            .iter()
            .map(|i| {
                let t = self.ety(*i);
                format!("`{}`", self.ty_str(t))
            })
            .collect();
        tys.join(", ")
    }
}
