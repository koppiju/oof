//! The numeric marker traits in the type checker (`docs/language-reference/src/stdlib/numeric-bounds.md`): which
//! types implement them, what a type parameter bounded by one may do, and the literal fitting rule.
//!
//! - **Closed membership.** The markers hold for the machine number types of their class
//!   ([`NumClass::admits`]) and for type parameters bounded by a marker of the class or of a stronger one; they
//!   cannot be implemented by hand (`items.rs`).
//! - **Implied traits.** A marker bound implies `Copy`, `Clone`, `Eq`, `Ord` and `Fmt`.
//! - **Built-in operations.** A parameter with a marker bound counts as a number of its class in the type predicates
//!   (`is_int`, `is_numeric`, `supports_eq`, ...), so its operators and `as` conversions are the built-in ones.
//! - **Literals.** An untyped literal takes a marker-bounded parameter type only if it fits *every* member of the
//!   class (checked once, when the generic body is checked), see [`Checker::bind_literal_to_param`].

use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::numeric::NumClass;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::infer::{BindCheck, InferTable};

impl Checker<'_> {
    /// The numeric class of a type parameter with a marker bound (`T: int` → `Int`); `None` for other types.
    pub(super) fn param_num_class(&mut self, ty: TyId) -> Option<NumClass> {
        let TyKind::Param { index, .. } = self.kind_of(ty) else { return None };
        let bounds = &self.generics.params.get(index as usize)?.bounds;
        self.lang.num.strongest(bounds)
    }

    /// Whether `ty` implements the marker trait of `class`: a member type, or a parameter whose marker bound
    /// implies it.
    pub(super) fn implements_marker(&mut self, ty: TyId, class: NumClass) -> bool {
        if let Some(c) = self.param_num_class(ty) {
            return c.implies(class);
        }
        let kind = self.kind_of(ty);
        class.admits(&kind)
    }

    /// Whether a marker bound of the parameter `ty` implies the trait `tr` (`Copy`, `Clone`, `Eq`, `Ord`, `Fmt`).
    pub(super) fn marker_implies(&mut self, ty: TyId, tr: DefId) -> bool {
        let l = self.lang;
        self.param_num_class(ty).is_some() && [l.copy, l.clone, l.eq, l.ord, l.fmt].contains(&Some(tr))
    }

    /// The note explaining why a type does not implement the marker trait `tr`, if it is one.
    pub(super) fn marker_note(&self, tr: DefId) -> Option<String> {
        let class = self.lang.num.class_of(tr)?;
        let members: Vec<String> = class.members().iter().map(|m| format!("`{}`", primitive_name(m))).collect();
        Some(format!(
            "`{}` is implemented by the compiler for exactly {}; it cannot be implemented for other types",
            class.name(),
            members.join(", ")
        ))
    }

    /// Binds the literal variable `v` to the marker-bounded parameter `param` of class `class`: the literal must fit
    /// every member type. Returns the outcome for the first member it does not fit, with the names of all members it
    /// does not fit (for the message).
    pub(super) fn literal_fits_class(&mut self, v: u32, class: NumClass) -> (BindCheck, Vec<&'static str>) {
        let mut first = BindCheck::Ok;
        let mut misfits = Vec::new();
        for m in class.members() {
            let t = self.types.intern(m.clone());
            let check = self.infer.can_bind(&self.types, v, t);
            if check != BindCheck::Ok {
                if first == BindCheck::Ok {
                    first = check;
                }
                misfits.push(primitive_name(&m));
            }
        }
        (first, misfits)
    }

    /// Reports a literal that does not fit every member of the class of the parameter type `param`.
    pub(super) fn report_literal_misfit(&mut self, param: TyId, class: NumClass, check: &BindCheck, misfits: &[&str]) {
        let ps = self.ty_str(param);
        let all_ints = misfits.len() == NumClass::Int.members().len() && misfits.iter().all(|m| !m.starts_with('f'));
        let list = match all_ints {
            true => "the integer types".to_string(),
            false => misfits.iter().map(|m| format!("`{m}`")).collect::<Vec<_>>().join(" and "),
        };
        let (span, what) = match check {
            BindCheck::OutOfRange { value, span } | BindCheck::InexactInt { value, span } => {
                (*span, format!("integer literal `{value}`"))
            }
            BindCheck::FloatOutOfRange { value, span } => (*span, format!("float literal `{value}`")),
            BindCheck::Unsigned => (self.last_literal_span(), "a negative literal".to_string()),
            // only a float literal is incompatible with some members (the integer types)
            BindCheck::Incompatible | BindCheck::Ok => (self.last_literal_span(), "a float literal".to_string()),
        };
        let bound = class.name();
        let negative = matches!(check, BindCheck::Unsigned);
        let hint = match check {
            BindCheck::Incompatible => format!("convert the value explicitly: `(..) as {ps}`"),
            _ if class == NumClass::Int && negative => format!("bound the parameter by `signed` (`{ps}: signed`)"),
            _ if class == NumClass::Int && misfits.iter().all(|m| m.starts_with('i')) => {
                format!("bound the parameter by `unsigned` (`{ps}: unsigned`), whose types all hold it")
            }
            _ => format!("take the value as a parameter of type `{ps}`, or compute it from smaller literals"),
        };
        let quoted: Vec<String> = misfits.iter().map(|m| format!("`{m}`")).collect();
        let d = self
            .err(span, format!("{what} does not fit in every type `{ps}: {bound}` may stand for: not in {list}"))
            .local_label(
                span,
                format!(
                    "this literal has type `{ps}`, which may be {}",
                    match all_ints {
                        true => "an integer type".to_string(),
                        false => quoted.join(" or "),
                    }
                ),
            )
            .note(
                "a literal of a type parameter must fit every member of its bound: the generic function is checked \
                   once for all of them",
            )
            .hint(hint);
        self.emit(d);
    }

    /// The span of the most recent literal expression (for messages about a literal variable).
    fn last_literal_span(&self) -> Span {
        let lit = self.b.exprs.iter().rev().find(|e| InferTable::var_of(&self.types, e.ty).is_some());
        lit.map(|e| e.span).unwrap_or_default()
    }
}

/// The name of a primitive number type.
fn primitive_name(kind: &TyKind) -> &'static str {
    match kind {
        TyKind::Int(i) => i.name(),
        TyKind::Float(FloatTy::F32) => "f32",
        TyKind::Float(_) => "f64",
        _ => "?",
    }
}
