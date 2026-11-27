//! Blocks, statements, variable declarations and unpacking (`docs/language-reference/src/expr/blocks.md`,
//! `docs/language-reference/src/expr/index.md#statements`).

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, Intrinsic, LocalId, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FieldSig;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::{Checker, plural};
use crate::utils::diag::{Diag, Fix};

/// A local variable declaration as written (`[modifier] [T] name [: cond] [= init]`).
struct LocalDecl<'a> {
    modifier: ast::DeclModifier,
    ty: Option<&'a ast::Type>,
    name: &'a ast::Ident,
    cond: Option<&'a ast::Expr>,
    init: Option<&'a ast::Expr>,
}

impl<'p> Checker<'p> {
    pub(super) fn check_block(&mut self, b: &ast::Block, ex: Expect) -> ExprId {
        self.b.push_scope();
        let mut stmts = Vec::new();
        let mut diverges = false;
        for s in &b.stmts {
            stmts.extend(self.check_stmt(s, &mut diverges));
        }
        let (tail, ty) = match &b.tail {
            Some(t) => {
                let id = self.check_expr(t, ex);
                (Some(id), self.ety(id))
            }
            None => (None, if diverges { self.common.never } else { self.common.unit }),
        };
        self.b.pop_scope();
        self.add_expr(ExprKind::Block(hir::Block { stmts, tail }), ty, b.span, b.id)
    }

    /// The body of a function: its value is returned. A missing value is reported at the end of the body.
    pub(in crate::passes::type_checker) fn check_fn_block(
        &mut self,
        b: &ast::Block,
        ret: TyId,
        sig: &ast::FnSig,
    ) -> ExprId {
        let unit = self.common.unit;
        // a final `if` without `else` (or a loop) without a value has type `u0`: report the missing value instead of
        // a mismatch; with a value (D65: `?T`, a collection) it is converted like any other final expression
        let tail_is_unit_form = b.tail.as_ref().is_some_and(|t| {
            matches!(
                &unparen(t).kind,
                ast::ExprKind::If { else_: None, .. } | ast::ExprKind::While { .. } | ast::ExprKind::For { .. }
            )
        });
        let ex = if tail_is_unit_form && ret != unit { Expect::Hint(ret) } else { Expect::Coerce(ret) };
        let tail = b.tail.as_ref().map_or(b.span, |t| t.span);
        let because = self.return_type_label();
        let mut id = self.with_source(tail, because, |c| c.check_block(b, ex));
        let mut t = self.resolve(self.ety(id));
        if tail_is_unit_form && !self.is_unit_like(t) {
            id = self.coerce(id, ret);
            t = self.resolve(self.ety(id));
        }
        if ret != unit && t == unit {
            let r = self.ty_str(ret);
            let end = Span::new(b.span.hi.saturating_sub(1), b.span.hi);
            let note = if tail_is_unit_form {
                "the final expression has type `u0` (an `if` without `else` or a loop); every path must end with a value or `return`"
            } else {
                "end the body with an expression without `;`, or use `return`"
            };
            let msg = format!("missing return value: `{}` must return a value of type `{}`", sig.name.name, r);
            let d = Diag::error(self.module, end, msg)
                .label(self.module, sig.ret.span, "return type declared here")
                .note(note);
            self.diags.push(d);
        }
        id
    }

    /// Checks a statement; `diverges` is set if it never completes.
    fn check_stmt(&mut self, s: &ast::Stmt, diverges: &mut bool) -> Vec<hir::Stmt> {
        match &s.kind {
            ast::StmtKind::Local { modifier, ty, name, cond, init } => {
                let decl = LocalDecl { modifier: *modifier, ty: ty.as_ref(), name, cond: cond.as_deref(), init: init.as_ref() };
                vec![self.check_local_decl(decl, s.span, diverges)]
            }
            ast::StmtKind::Unpack { targets, value } => self.check_unpack(targets, value, s.span),
            ast::StmtKind::Expr { expr, semi } => {
                let id = self.check_expr(expr, Expect::None);
                let t = self.ety_default(id);
                if t == self.common.never {
                    *diverges = true;
                }
                self.check_unused_value(id, t, expr.span, *semi);
                vec![hir::Stmt::Expr(id)]
            }
        }
    }

    /// `T x = e`, `x := e`, `mut T x`, `T x: cond = e`, ...: the type is declared or inferred from the initializer.
    fn check_local_decl(&mut self, decl: LocalDecl, span: Span, diverges: &mut bool) -> hir::Stmt {
        let LocalDecl { modifier, ty, name, cond, init } = decl;
        let declared = ty.map(|t| self.lower_ty(t));
        let init_id = match (declared, init) {
            (Some(t), Some(e)) => {
                let ts = self.ty_str(t);
                let declared = format!("`{}` is declared with type `{ts}` here", name.name);
                let because = ty.map(|a| self.here(a.span, declared));
                Some(self.check_coerce_because(e, t, because))
            }
            (None, Some(e)) => Some(self.check_expr(e, Expect::None)),
            (_, None) => None,
        };
        let ty = match (declared, init_id) {
            (Some(t), _) => t,
            (None, Some(id)) => self.inferred_local_ty(id, name),
            (None, None) => {
                self.error_because(
                    name.span,
                    format!("`{}` needs a type or an initializer", name.name),
                    "the type of a variable is declared or taken from its initial value",
                    format!("write `T {} = ..`, `T {}` or `{} := ..`", name.name, name.name, name.name),
                );
                self.common.error
            }
        };
        self.check_value_ty(ty, span, "a variable");
        if let Some(id) = init_id
            && self.resolve(self.ety(id)) == self.common.never
        {
            *diverges = true;
        }
        let assign = self.assign_instead(name, declared.is_none(), init, ty);
        let l = self.add_var_local(name, ty, modifier);
        self.b.local_mut(l).cond = cond.and_then(|c| self.variable_condition(c, name, ty));
        self.b.info_mut(l).declared_uninit = init.is_none();
        self.declare_local_or_fix(&name.name, l, name.span, assign);
        hir::Stmt::Local { local: l, init: init_id }
    }

    /// The fix that turns `x := e` into `x = e` if `x` names a visible variable of the type `ty` that may be
    /// assigned (D152: `:=` always declares a new variable, which may not reuse the name).
    fn assign_instead(&mut self, name: &ast::Ident, shorthand: bool, init: Option<&ast::Expr>, ty: TyId) -> Option<Fix> {
        let (true, Some(e)) = (shorthand, init) else { return None };
        let old = self.visible_local(&name.name)?;
        let assignable = self.b.local(old).mutable || self.b.info(old).declared_uninit;
        let fits = self.resolve(self.b.local(old).ty) == self.resolve(ty);
        let title = format!("assign the existing `{}` instead", name.name);
        (assignable && fits).then(|| Fix::replace(title, Span::new(name.span.hi, e.span.lo), " = "))
    }

    /// The type of a variable declared without a type: the (defaulted) type of its initializer, which must not
    /// contain `never` (as the type of `none` or `[]` does).
    fn inferred_local_ty(&mut self, init: ExprId, name: &ast::Ident) -> TyId {
        let t = self.ety_default(init);
        if t == self.common.never {
            self.common.error
        } else if self.contains_never(t) {
            self.error_because(
                name.span,
                format!("cannot infer the type of `{}`", name.name),
                "a part of the initializer never has a value (e.g. an empty list or `none`)",
                format!("declare the type explicitly: `T {} = ..`", name.name),
            );
            self.common.error
        } else {
            t
        }
    }

    /// Adds a variable declared with `modifier` (not yet in scope).
    fn add_var_local(&mut self, name: &ast::Ident, ty: TyId, modifier: ast::DeclModifier) -> LocalId {
        let mutable = matches!(modifier, ast::DeclModifier::Mut | ast::DeclModifier::Smu);
        let l = self.b.add_local(&name.name, ty, mutable, LocalKind::Var, name.span);
        if modifier == ast::DeclModifier::Smu {
            self.b.local_mut(l).smu = true;
        }
        l
    }

    // --------------------------------------------------------------------------------------------
    // unused values (`docs/language-reference/src/expr/blocks.md#statement-termination`)
    // --------------------------------------------------------------------------------------------

    /// Values must be used: only the last expression of a block is its value, and the result of a statement
    /// `e;` must be `u0`, unless `e` calls a `@implicit_discardable` function (or `pop`). `discard e` drops a value.
    fn check_unused_value(&mut self, id: ExprId, t: TyId, span: Span, semi: bool) {
        if self.is_unit_like(t) {
            return;
        }
        let ts = self.ty_str(t);
        if let Some(note) = self.unused_block_value_note(id) {
            let d = self
                .err(span, format!("unused value of type `{}`", ts))
                .note(note)
                .hint("end the block with a statement, or use `discard e` to evaluate and drop the value");
            self.emit(d);
        } else if !semi {
            self.error_because(
                span,
                format!("unused value of type `{}`", ts),
                "only the last expression of a block is its value",
                "use `discard e` to evaluate and drop a value",
            );
        } else if !self.is_implicitly_discardable_call(id) {
            let what = if self.is_call(id) { "result" } else { "value" };
            self.error_because(
                span,
                format!("unused {} of type `{}`", what, ts),
                "a value that is computed but never used is likely a mistake",
                "use `discard e` to evaluate and drop a value",
            );
        }
    }

    /// The note for an unused value of a `for` loop or an `if` without `else` whose block has a value (D65).
    fn unused_block_value_note(&self, id: ExprId) -> Option<&'static str> {
        match &self.ex(id).kind {
            ExprKind::For { collect: Some(_), .. } => {
                Some("a `for` loop whose body has a value collects the values; use the collection or `discard` it")
            }
            _ if self.ends_with_optional_if(id) => {
                Some("an `if` without `else` whose block has a value yields an optional; use it or `discard` it")
            }
            _ => None,
        }
    }

    /// The function called by `id`, looking through `unsafe` and the argument temporaries of named arguments.
    fn call_callee(&self, id: ExprId) -> Option<DefId> {
        match &self.ex(id).kind {
            ExprKind::Call { callee, .. } => Some(*callee),
            ExprKind::Block(b) if b.stmts.iter().all(|s| matches!(s, hir::Stmt::Local { .. })) => {
                b.tail.and_then(|t| self.call_callee(t))
            }
            ExprKind::Unsafe(e) => self.call_callee(*e),
            _ => None,
        }
    }

    fn is_call(&self, id: ExprId) -> bool {
        self.call_callee(id).is_some()
            || matches!(self.ex(id).kind, ExprKind::CallIndirect { .. } | ExprKind::Intrinsic { .. })
    }

    fn is_implicitly_discardable_call(&self, id: ExprId) -> bool {
        match self.call_callee(id) {
            Some(d) => self.fn_items.get(&d).is_some_and(|i| Self::has_attr(&i.item.attrs, "implicit_discardable")),
            None => matches!(self.ex(id).kind, ExprKind::Intrinsic { kind: Intrinsic::Pop, .. }),
        }
    }

    // --------------------------------------------------------------------------------------------
    // unpacking (`docs/language-reference/src/expr/blocks.md#unpacking`)
    // --------------------------------------------------------------------------------------------

    /// `a, mut b, .. := s`: binds the fields of a struct value in declaration order; `..` skips fields. Unpacking a
    /// link `&s` / `&mut s` binds links to the fields instead (D145).
    fn check_unpack(&mut self, targets: &[ast::UnpackTarget], value: &ast::Expr, span: Span) -> Vec<hir::Stmt> {
        let v = self.check_expr(value, Expect::None);
        let t = self.ety_default(v);
        let link = match self.kind_of(t) {
            TyKind::Link { mutable, target } => Some((mutable, target)),
            _ => None,
        };
        let fields = self.unpacked_fields(link.map_or(t, |(_, target)| target), value.span);
        let bound = self.unpack_targets(targets, fields.as_ref().map(Vec::len), span);
        let n_fields = fields.as_ref().map_or(bound.len(), Vec::len);
        // the field types of the locals: the parts of a frozen value are frozen; links to them through a link
        let field_ty = |this: &mut Self, i: Option<usize>| match (&fields, i, link) {
            (Some(fs), Some(i), None) => this.part_ty(v, fs[i].ty),
            (Some(fs), Some(i), Some((mutable, _))) => this.types.link(mutable, fs[i].ty),
            _ => this.common.error,
        };
        let mut locals: Vec<(LocalId, Option<usize>)> = Vec::new();
        let mut to_declare = Vec::new();
        for (name, modifier, field_idx) in bound {
            let fty = field_ty(self, field_idx);
            let l = self.add_var_local(name, fty, modifier);
            locals.push((l, field_idx));
            to_declare.push((name.name.clone(), l, name.span));
        }
        for (name, l, span) in to_declare {
            self.declare_local(&name, l, span);
        }
        match (link, fields) {
            (Some((mutable, target)), Some(fields)) => self.unpack_link(v, t, target, mutable, &fields, &locals),
            _ => {
                let mut out: Vec<Option<LocalId>> = vec![None; n_fields];
                for (l, i) in locals {
                    if let Some(i) = i.filter(|i| *i < out.len()) {
                        out[i] = Some(l);
                    }
                }
                vec![hir::Stmt::Unpack { targets: out, value: v }]
            }
        }
    }

    /// The bindings of the unpacking `targets` with the index of the field each one binds (`None` if there is no
    /// such field), for a struct with `n_fields` fields (`None`: not known after an error); reports a wrong number of
    /// targets and a second `..`.
    fn unpack_targets<'t>(
        &mut self,
        targets: &'t [ast::UnpackTarget],
        n_fields: Option<usize>,
        span: Span,
    ) -> Vec<(&'t ast::Ident, ast::DeclModifier, Option<usize>)> {
        let rest: Vec<usize> = targets
            .iter()
            .enumerate()
            .filter(|(_, t)| matches!(t, ast::UnpackTarget::Rest(_)))
            .map(|(i, _)| i)
            .collect();
        if rest.len() > 1 {
            self.error_because(
                span,
                "`..` can appear at most once in an unpacking",
                "with two `..` it is not clear which fields each one skips",
                "keep one `..`",
            );
        }
        let n_targets = targets.len() - rest.len();
        let known = n_fields.is_some();
        let n_fields = n_fields.unwrap_or(n_targets);
        let ok_count = if rest.is_empty() { n_targets == n_fields } else { n_targets <= n_fields };
        if known && !ok_count {
            self.error_because(
                span,
                format!("{} for {}", plural(n_targets, "target"), plural(n_fields, "field")),
                "an unpacking binds one target per field, in field order",
                "write one target per field, `_` for the ones you do not need, or `..` for the rest",
            );
        }
        let rest_at = rest.first().copied();
        let mut out = Vec::new();
        for (i, target) in targets.iter().enumerate() {
            // targets after `..` count from the last field
            let field_idx = match rest_at {
                Some(r) if i > r => n_fields as isize - (targets.len() - i) as isize,
                _ => i as isize,
            };
            let field_idx = usize::try_from(field_idx).ok().filter(|i| *i < n_fields);
            if let ast::UnpackTarget::Binding { modifier, name } = target {
                out.push((name, *modifier, field_idx));
            }
        }
        out
    }

    /// `x, y := &p` (D145): the link value `v` (of type `link_ty`, to a `target` struct with `fields`) is kept in a
    /// hidden local, and each bound local is initialized with a link to its field, `&(*hidden).f` (`&mut` through a
    /// mutable link). Nothing is moved and the struct's destructor is not involved.
    fn unpack_link(
        &mut self,
        v: ExprId,
        link_ty: TyId,
        target: TyId,
        mutable: bool,
        fields: &[FieldSig],
        locals: &[(LocalId, Option<usize>)],
    ) -> Vec<hir::Stmt> {
        let span = self.ex(v).span;
        let hidden = self.b.add_local("<unpacked>", link_ty, false, LocalKind::Var, span);
        let mut stmts = vec![hir::Stmt::Local { local: hidden, init: Some(v) }];
        for &(l, i) in locals {
            let Some(f) = i.and_then(|i| fields.get(i).map(|f| (i, f))) else { continue };
            let (i, f) = f;
            let origin = self.ex(v).origin;
            let base = self.add_expr(ExprKind::Local(hidden), link_ty, span, origin);
            let place = self.add_expr(ExprKind::Deref(base), target, span, origin);
            let field = self.add_expr(ExprKind::Field { base: place, field: f.def, index: i as u32 }, f.ty, span, origin);
            let ty = self.types.link(mutable, f.ty);
            let link = self.add_expr(ExprKind::Link { mutable, place: field }, ty, span, origin);
            stmts.push(hir::Stmt::Local { local: l, init: Some(link) });
        }
        stmts
    }

    /// The fields of the unpacked value of type `t`, which must be a struct whose fields are all visible; `None` after
    /// an error. Unpacking takes the value apart as a whole: its destructor (if any) does not run, and the code that
    /// unpacks it becomes responsible for every field.
    fn unpacked_fields(&mut self, t: TyId, span: Span) -> Option<Vec<FieldSig>> {
        match self.kind_of(t) {
            TyKind::Struct { def, args } => {
                let mut sig = self.structs[&def].clone();
                for f in &mut sig.fields {
                    f.ty = self.types.subst(f.ty, &args);
                }
                // the module declaring the struct (an `ext` of it in another module does not count)
                let private = sig.fields.iter().find(|f| !f.is_pub);
                if let Some(f) = private
                    && self.program.def(def).module != self.module
                {
                    let (n, decl) = (&self.program.def(def).name, self.program.def(f.def));
                    let msg = format!("`{n}` cannot be unpacked here: its field `{}` is private", f.name);
                    let diag = Diag::error(self.module, span, msg)
                        .label(decl.module, decl.span, format!("`{n}.{}` is declared here without `pub`", f.name))
                        .note(format!(
                            "unpacking takes every field out of the value and skips its destructor, which only the \
                             module declaring `{n}` may do"
                        ))
                        .hint(format!("use the functions of `{n}` that take its values apart"));
                    self.diags.push(diag);
                }
                Some(sig.fields)
            }
            TyKind::Error => None,
            _ => {
                let ts = self.ty_str(t);
                self.error_hint(
                    span,
                    format!("unpacking requires a value of a struct type, found `{}`", ts),
                    "unpack a struct value, or bind the value to one variable",
                );
                None
            }
        }
    }
}
