//! Typed high-level IR.
//!
//! The type checker produces one `Body` per function. Compared to the AST, a HIR body
//!
//! - refers to definitions and locals by id instead of by name,
//! - has a type on every expression,
//! - makes implicit operations explicit: coercions, automatic dereferencing of owners and links,
//!   automatic linking of method receivers, the implicit `some(..)` wrapping, and literal typing,
//! - keeps the source structure (blocks, `if`, loops); lowering to a control-flow graph happens in MIR.
//!
//! Every expression keeps the `NodeId` of the AST node it was created from (`origin`), which
//! identifies the source construct for diagnostics and stable instrumentation ids.

use crate::datastructures::cix::CixCall;
use crate::datastructures::types::conditions::{Condition, Measure, VarCond};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::datastructures::ir::ast::{BinOp, NodeId, UnOp};
use crate::datastructures::span::Span;

use std::collections::{BTreeSet, HashMap};

/// A condition the compiler proves statically where it is written (D215): the condition of `ensure c` or a loop
/// invariant. Its terms read the places of the expressions `reads` as its arguments: [`TermBase::Arg`]`(i)` is the
/// place of `reads[i]`, a local (possibly dereferenced, for a lock binding or a captured variable). The reads are
/// ordinary sub-expressions, so every pass that renames, captures or lifts locals sees them; they are never
/// evaluated.
///
/// Written with `assume` instead (D-2026-12-21j), the condition is checked at run time: `check` is the `u1`
/// expression that is evaluated (free of side effects, like the condition of the statement `assume`), and the claim
/// is what the analyses learn from it; the compiler tries to prove it only to suggest `ensure`.
///
/// [`TermBase::Arg`]: crate::datastructures::types::conditions::TermBase::Arg
#[derive(Debug, Clone)]
pub struct Claim {
    pub cond: Condition,
    pub reads: Vec<ExprId>,
    /// the condition as an expression checked at run time, if it is written with `assume`
    pub check: Option<ExprId>,
}

impl Claim {
    /// The sub-expressions of the claim: the reads and the check.
    pub fn exprs(&self) -> impl Iterator<Item = &ExprId> {
        self.reads.iter().chain(&self.check)
    }

    /// The sub-expressions of the claim, mutable.
    pub fn exprs_mut(&mut self) -> impl Iterator<Item = &mut ExprId> {
        self.reads.iter_mut().chain(&mut self.check)
    }
}

/// The measure of a loop (`decreases e`): its term reads the places of the expressions `reads` as its arguments, as
/// the condition of a [`Claim`] does.
#[derive(Debug, Clone)]
pub struct LoopMeasure {
    pub measure: Measure,
    pub reads: Vec<ExprId>,
}

/// A local variable (parameter, binding or temporary) of a body: an index into [`Body::locals`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);

/// An expression of a body: an index into [`Body::exprs`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(pub u32);

/// A pattern of a body: an index into [`Body::pats`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PatId(pub u32);

/// The typed body of a function: its expressions, patterns and locals in arenas, addressed by their ids.
#[derive(Debug, Clone)]
pub struct Body {
    /// the function this body belongs to
    pub owner: DefId,
    pub params: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    /// the function body (a block expression)
    pub value: ExprId,
    /// the names that did not resolve, with the type expected there: where an enum is expected, editors offer its
    /// variants (D120)
    pub unresolved_names: Vec<(Span, TyId)>,
    /// the uses of associated constants that the type checker replaced by their values (D201), with the constant
    /// each one names: editors find the constant through them
    pub folded_constants: Vec<(ExprId, DefId)>,
    /// the constants named in patterns, which the type checker replaced by their values as well
    pub pattern_constants: Vec<PatternConstant>,
    /// a postcondition written with `assume` (D-2026-12-21j): the local that stands for the result (named like the
    /// function) and the `u1` expression checked at every normal return
    pub post_check: Option<(LocalId, ExprId)>,
}

/// A constant named in a pattern (`codes::DENIED`, `i64::MAX`), for editors: the pattern itself holds the value.
#[derive(Debug, Clone)]
pub struct PatternConstant {
    /// the pattern (or bound of a range pattern) that names it, and where
    pub node: NodeId,
    pub span: Span,
    pub def: DefId,
    pub ty: TyId,
    /// its value if that is a number, `char` or `u1`
    pub value: Option<Lit>,
}

impl Body {
    /// The expression `id`.
    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.exprs[id.0 as usize]
    }

    /// The declaration of the local `id`.
    pub fn local(&self, id: LocalId) -> &LocalDecl {
        &self.locals[id.0 as usize]
    }

    /// The pattern `id`.
    pub fn pat(&self, id: PatId) -> &Pat {
        &self.pats[id.0 as usize]
    }

    /// The expressions that are written in the body, with their ids: not those of the default values that the type
    /// checker copied into calls, which are located at the calls.
    pub fn written_exprs(&self) -> impl Iterator<Item = (ExprId, &Expr)> {
        let exprs = self.exprs.iter().enumerate().map(|(i, e)| (ExprId(i as u32), e));
        exprs.filter(|(_, e)| !e.origin.is_inserted())
    }

    /// See [`called_fn`].
    pub fn called_fn(&self, e: ExprId) -> Option<DefId> {
        called_fn(&self.exprs, e)
    }
}

/// The function called directly by the call expression `e` among `exprs` (also through the block evaluating its
/// named arguments); `None` for calls through function pointers and other expressions.
pub fn called_fn(exprs: &[Expr], e: ExprId) -> Option<DefId> {
    match &exprs[e.0 as usize].kind {
        ExprKind::Call { callee, .. } => Some(*callee),
        ExprKind::Block(Block { tail: Some(t), .. }) => called_fn(exprs, *t),
        _ => None,
    }
}

impl Body {
    /// A body consisting of the expression `root` of this body and everything it refers to (the locals are kept,
    /// expressions and patterns are renumbered in visiting order). Used to split a body into parts.
    pub fn extract(&self, root: ExprId) -> Body {
        let mut part = self.extract_exprs(root, true);
        part.locals = self.locals.clone();
        part
    }

    /// The body of a function made of the expression `root` of this body, with the parameters `params` (locals of
    /// this body): like [`Self::extract`], but with only the locals the part names (its parameters, and those its
    /// expressions and patterns name), in their old order and renumbered.
    pub fn extract_function(&self, root: ExprId, params: Vec<LocalId>) -> Body {
        let mut part = self.extract_exprs(root, false);
        part.params = params;
        let mut named = BTreeSet::new();
        let mut mark = |x: &mut LocalId| {
            named.insert(*x);
        };
        part.params.iter_mut().for_each(&mut mark);
        part.exprs.iter_mut().for_each(|e| e.kind.visit_locals_mut(&mut mark));
        part.pats.iter_mut().for_each(|p| p.kind.visit_locals_mut(&mut mark));
        let new_ids: HashMap<LocalId, LocalId> =
            named.iter().enumerate().map(|(i, old)| (*old, LocalId(i as u32))).collect();
        part.locals = named.iter().map(|old| self.local(*old).clone()).collect();
        let mut renumber = |x: &mut LocalId| *x = new_ids[x];
        part.params.iter_mut().for_each(&mut renumber);
        part.exprs.iter_mut().for_each(|e| e.kind.visit_locals_mut(&mut renumber));
        part.pats.iter_mut().for_each(|p| p.kind.visit_locals_mut(&mut renumber));
        part
    }

    /// The expressions and patterns of [`Self::extract`], without locals; with the check of the postcondition if
    /// `keep_post_check` (the part is the function itself, not a function made of a part of it).
    fn extract_exprs(&self, root: ExprId, keep_post_check: bool) -> Body {
        let mut x = Extractor { src: self, exprs: Vec::new(), pats: Vec::new(), expr_map: HashMap::new(), pat_map: HashMap::new() };
        let value = x.expr(root);
        let post_check = self.post_check.filter(|_| keep_post_check).map(|(result, check)| (result, x.expr(check)));
        Body {
            owner: self.owner,
            params: self.params.clone(),
            locals: Vec::new(),
            exprs: x.exprs.into_iter().map(|e| e.expect("copied expression")).collect(),
            pats: x.pats.into_iter().map(|p| p.expect("copied pattern")).collect(),
            value,
            unresolved_names: self.unresolved_names.clone(),
            folded_constants: (self.folded_constants.iter())
                .filter_map(|(e, c)| Some((*x.expr_map.get(e)?, *c)))
                .collect(),
            pattern_constants: self.pattern_constants.clone(),
            post_check,
        }
    }

    /// The first expression (in source order) of kind `is_kind` that is not nested in another such expression.
    pub fn find_outermost(&self, is_kind: impl Fn(&ExprKind) -> bool) -> Option<ExprId> {
        self.outermost(is_kind).next()
    }

    /// The expressions of kind `is_kind` that are not nested in another such expression, in source order.
    pub fn outermost(&self, is_kind: impl Fn(&ExprKind) -> bool) -> impl Iterator<Item = ExprId> {
        let mut stack = vec![self.value];
        std::iter::from_fn(move || {
            while let Some(e) = stack.pop() {
                let kind = &self.expr(e).kind;
                if is_kind(kind) {
                    return Some(e);
                }
                let (mut es, _) = kind.children();
                es.reverse();
                stack.extend(es);
            }
            None
        })
    }
}

/// The state of [`Body::extract`]: the copies made so far and the new ids of the copied originals.
struct Extractor<'b> {
    src: &'b Body,
    exprs: Vec<Option<Expr>>,
    pats: Vec<Option<Pat>>,
    expr_map: HashMap<ExprId, ExprId>,
    pat_map: HashMap<PatId, PatId>,
}

impl Extractor<'_> {
    fn expr(&mut self, e: ExprId) -> ExprId {
        if let Some(n) = self.expr_map.get(&e) {
            return *n;
        }
        let id = ExprId(self.exprs.len() as u32);
        self.exprs.push(None);
        self.expr_map.insert(e, id);
        let mut copy = self.src.expr(e).clone();
        let (es, ps) = copy.kind.children();
        es.into_iter().for_each(|x| {
            self.expr(x);
        });
        ps.into_iter().for_each(|q| {
            self.pat(q);
        });
        copy.kind.visit_ids_mut(&mut |x| *x = self.expr_map[x], &mut |q| *q = self.pat_map[q]);
        self.exprs[id.0 as usize] = Some(copy);
        id
    }

    fn pat(&mut self, p: PatId) -> PatId {
        if let Some(n) = self.pat_map.get(&p) {
            return *n;
        }
        let id = PatId(self.pats.len() as u32);
        self.pats.push(None);
        self.pat_map.insert(p, id);
        let mut copy = self.src.pat(p).clone();
        let mut subs = Vec::new();
        copy.kind.visit_ids_mut(&mut |q| subs.push(*q));
        subs.into_iter().for_each(|q| {
            self.pat(q);
        });
        copy.kind.visit_ids_mut(&mut |q| *q = self.pat_map[q]);
        self.pats[id.0 as usize] = Some(copy);
        id
    }
}

/// How a local was introduced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalKind {
    Param,
    /// the receiver `this` of a method
    This,
    /// declared by a local variable declaration
    Var,
    /// bound by a pattern, `for`, `lock` or `catch e`
    Binding,
}

/// Whether an assignment is part of a joint assignment `p.x, p.y = a, b` (D240), which the type checker lowers to
/// temporaries holding the values and one assignment per place: the obligations of the conditions of the written
/// variables and fields follow the last of them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Joint {
    /// an assignment of its own
    No,
    /// a write of a joint assignment before its last one
    Member,
    /// the last write of a joint assignment
    Last,
}

/// The declaration of a local of a body.
#[derive(Debug, Clone)]
pub struct LocalDecl {
    pub name: String,
    pub ty: TyId,
    pub mutable: bool,
    pub kind: LocalKind,
    /// declared `sync` (shared-mutable): only accessible as the target of a `lock` block
    pub sync: bool,
    /// the condition every value of the variable satisfies (D148), or of the variable that the local stands for as a
    /// link: a binding of a `lock` block (`Checker::check_condition_writes`), a captured variable or binding
    pub cond: Option<Box<VarCond>>,
    pub span: Span,
}

impl LocalDecl {
    /// Whether the local has a name written in the source. The compiler's own locals have names that are no
    /// identifiers: `<arg>`, or the source text of what they hold (`b?` for the payload in an optional chain).
    pub fn has_source_name(&self) -> bool {
        is_source_name(&self.name)
    }
}

/// Whether `name` can be the name of a local written in the source (an identifier), see [`LocalDecl::has_source_name`].
pub fn is_source_name(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// A typed expression: `origin` is the AST node it was checked from.
#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: TyId,
    pub span: Span,
    pub origin: NodeId,
}

/// Implicit conversions inserted by the type checker (see `docs/language-reference/src/types/conversions.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Coercion {
    /// lossless numeric widening or an untyped literal taking its type
    NumericWiden,
    /// `&mut T` → `&T`, `[]mut T` → `[]T`
    LinkWeaken,
    /// `*mut T` → `*T`, `?*mut T` → `?*T` (the representation is unchanged)
    Freeze,
    /// owner place `*T` → link `&T` / `&mut T` to its target
    OwnerToLink,
    /// `?*T` place → `?&T` / `?&mut T`
    OptionalOwnerToLink,
    /// `[T; N]` or `[T]` place or value → `[]T` / `[]mut T`: the slice of all elements, written `&a` (or `&mut a`),
    /// created by the compiler (method receivers, comparisons, glue), or the implicit conversion to a shared slice
    /// `[]T` (D-2026-12-22q; a `[]mut T` needs `&mut a`)
    ToSlice,
    /// `[T; N]`, or `&[T; N]` with copy elements, → `[T]`: a new growable array with the elements. The operand is
    /// the collecting `for` loop that moves or copies them into it, of type `[T]` too; the node marks its
    /// allocations as those of an implicit conversion (for the capability check and its reports)
    ToGrowable,
    /// a value converted by an `@implicit init` of the target type (D224, `Celsius c = 21.5`, `Set[u8] s = [1, 2]`):
    /// the operand is the call of the constructor with the value. The node marks the call as implicit (inlay hints,
    /// diagnostics) and, for a list literal passed as a new growable array, its allocations as those of the literal
    /// (for the capability check and its reports)
    ImplicitInit,
    /// a tuple to the tuple type with the same element types and other names of the elements, or none
    /// (`(u32 x, u32 y)` → `(u32, u32)`); the layout is the same
    TupleNames,
    /// `T` → `?T`
    WrapSome,
    /// `none` to a specific optional type, `never` to any type
    Unify,
    /// a value of an enum set type to a superset (`S` → `T` with `S ⊆ T`, D228), or a pointer to a fallible function
    /// to a pointer type with a superset of its errors (`docs/language-reference/src/items/enums.md#enum-sets`). The
    /// representation is unchanged for variant ids; monomorphization re-wraps a value of a set that holds values, and
    /// replaces a function by its adapter
    SetWiden,
    /// the outcome of a call of a fallible function (`TyKind::Result`) stored as a value of `Result[T, E]` (D228):
    /// `Ok` with the call's value or `Err` with its error
    StoreResult,
    /// a stored `Result[T, S]` to `Result[T, S']` with `S ⊆ S'` (D228): the same variant with the same payload
    ResultWiden,
    /// a value of an enum without payloads to an enum set type containing it (`A` → `A | B`, D228): its
    /// discriminant becomes its variant id
    EnumToSet,
    /// a value of a member of an error union that is no enum to the union (`u32` → `[char] | u32`, D249): wrapped in
    /// the member's variant of the union's wrapper enum (monomorphization, so later passes never see it)
    IntoUnion,
    /// a pointer to a function to a pointer type that requires more (D86): every conjunct of the preconditions of the
    /// source type is one of the target type's (and the error types may widen); the representation is unchanged
    Precondition,
    /// a pointer to a function to a pointer type with fewer capabilities (D170: `@nowait fn u0 ()` to `fn u0 ()`;
    /// the other conversions of function pointers may apply as well); the representation is unchanged
    DropCapabilities,
    /// a value or place of an `ext` type as one of its representation or back (D150): the bits are unchanged
    Reinterpret,
    /// a raw pointer to a weaker plain one, `#own T` → `#mut T` / `#T` (D128) and `#mut T` → `#T` (D231): a copy of
    /// the address; an owning pointer is not consumed
    RawAddress,
}

/// The value of a literal expression.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Lit {
    /// an integer literal of the expression's integer type; negative values (from `-5` with an untyped or suffixed
    /// literal) are stored in two's complement, i.e. as `value as i128 as u128`
    Int(u128),
    Float(f64),
    Bool(bool),
    Char(u8),
    Unit,
}

/// The kinds of typed expressions. Sub-expressions are referenced by id.
#[derive(Debug, Clone)]
pub enum ExprKind {
    Lit(Lit),
    /// a string literal; its bytes are stored in static memory
    Str(Vec<u8>),
    Local(LocalId),
    /// a function item used as a value; `ty_args` instantiate a generic function (empty otherwise, and always empty
    /// after monomorphization)
    FnRef { def: DefId, ty_args: Vec<TyId> },
    Static(DefId),
    /// a payload-free enum variant
    Const(DefId),
    None,
    Some(ExprId),
    List(Vec<ExprId>),
    /// `[elem; count]`; the count is generic only in the bodies of items with const parameters (D164)
    Repeat { elem: ExprId, count: ArrayLen },
    /// the value of a const parameter, or arithmetic of them (`N`, `N + 1`; D164): a const type. Only the bodies of
    /// generic items have it; monomorphization replaces it by the instance's value (a literal)
    ConstArg(TyId),
    Block(Block),
    Unsafe(ExprId),

    Unary { op: UnOp, operand: ExprId },
    /// `&place` / `&mut place` (explicit or inserted for receivers)
    Link { mutable: bool, place: ExprId },
    /// `*e` (explicit, or inserted for field access through owners and links)
    Deref(ExprId),
    /// `new T(..)` — allocates and initializes; the operand is the initializing value
    New(ExprId),
    NewBuffer,
    /// the empty list `[]` as a value without storage of its own (`docs/language-reference/src/types/arrays.md`):
    /// the empty slice `[]T` / `[]mut T`, or a read-only link `&[T]` to the static empty growable array; the type
    /// says which
    EmptySequence,
    Discard(ExprId),
    /// `ignore(e)` (D128): `e` is an owning raw pointer converted to its address (`Cast` to `usize`), which consumes
    /// it without freeing the memory; the address is dropped. Written in the source, so not a report entry.
    Leak(ExprId),
    /// `assume cond` (type `u0`): `cond` is a `u1` expression without side effects, checked at run time and a fact
    /// for the static analyses afterwards (D104); the claim, if the condition lies in the fragment of conditions,
    /// lets the compiler try to prove it, to suggest `ensure` (D-2026-12-21j)
    Assume(ExprId, Option<Box<Claim>>),
    /// `ensure cond` (type `u0`, D215): the condition must be proven statically; it is a fact afterwards
    Ensure(Box<Claim>),
    Binary { op: BinOp, lhs: ExprId, rhs: ExprId },
    /// `place = value`, `place op= value`; `joint`: the write is part of a joint assignment (D240)
    Assign { op: Option<BinOp>, place: ExprId, value: ExprId, joint: Joint },
    Cast(ExprId),
    Coerce { kind: Coercion, expr: ExprId },

    /// direct call of a function or method. `ty_args` are the type arguments of a generic callee (all of its type
    /// parameters, inherited ones first, `docs/language-reference/src/types/generics.md`); for a trait member (`Ord::cmp`), the
    /// first is the `Self` type, and monomorphization replaces the callee by the implementing function. Empty for
    /// non-generic callees and always after monomorphization.
    Call { callee: DefId, ty_args: Vec<TyId>, args: Vec<ExprId> },
    /// call through a function pointer
    CallIndirect { callee: ExprId, args: Vec<ExprId> },
    /// field-wise construction of a struct; `clone`: the field-wise clone of a value of the struct (`@impl(Clone)`),
    /// which satisfies the conditions of its fields already (D240: they compare copies of numbers and lengths, which a
    /// clone keeps)
    StructInit { def: DefId, fields: Vec<ExprId>, clone: bool },
    /// `(a, b, ..)`: a tuple value (D153); monomorphization replaces it by the [`ExprKind::StructInit`] of the struct
    /// it makes for the tuple type
    Tuple(Vec<ExprId>),
    /// construction of an enum value holding the variant `variant` (a variant with a payload) from its payload fields
    VariantInit { variant: DefId, fields: Vec<ExprId> },
    /// an intrinsic (`io::println`, `replace`, `swap`, `len`, `push`, ...)
    Intrinsic { kind: Intrinsic, args: Vec<ExprId> },
    /// the field `index` of the struct `base`; `field` is its definition, `None` for an element of a tuple
    /// (`t.0`, D153) until monomorphization replaces the tuple by a struct
    Field { base: ExprId, field: Option<DefId>, index: u32 },
    Index { base: ExprId, index: ExprId },
    /// `place[lo..hi]`: the slice (the expression has type `[]T` / `[]mut T`).
    /// `base` is an array place, a growable array place or a slice link value.
    Slice { base: ExprId, lo: Option<ExprId>, hi: Option<ExprId>, inclusive: bool },
    Unwrap(ExprId),

    If { cond: Cond, then: ExprId, else_: Option<ExprId> },
    /// `invariant`: the loop invariant (D215), proven on entry and kept by every iteration
    /// `measure`: the measure (`decreases e`) that every iteration decreases
    Loop { body: ExprId, invariant: Option<Box<Claim>>, measure: Option<Box<LoopMeasure>> },
    While { cond: Cond, body: ExprId, invariant: Option<Box<Claim>>, measure: Option<Box<LoopMeasure>> },
    /// `collect`: how a `for` whose body has a value collects the values (D65); the expression then has the type of
    /// the collection, otherwise `u0`. In a loop over a range the invariant may read `binding`: at the loop's head it
    /// is the value of the next iteration
    For { binding: LocalId, iter: ForIter, body: ExprId, collect: Option<Collect>, invariant: Option<Box<Claim>> },
    Match { scrutinee: ExprId, arms: Vec<Arm> },
    /// `lock p as [mut] v, .. { body }`: all targets are locked together; each binding is a link (`&T` / `&mut T`)
    /// to its place
    Lock { targets: Vec<LockTarget>, body: ExprId },
    /// `thread::spawn { body }` / `executor.spawn { body }` (D232; internally a *context*): evaluates `body`
    /// concurrently, on a thread of its own or on the `executor`'s; the expression has type `Future[T]`. Replaced by
    /// [`ExprKind::Spawn`] before MIR construction (`mir_build::contexts`).
    Context { body: ExprId, executor: Option<Executor> },
    /// a context after context lifting: starts the lifted function `func` (on a thread of its own or on the
    /// `executor`'s), passing the captured locals of the enclosing body as its arguments (in order); type `Future[T]`
    Spawn { func: DefId, captures: Vec<Capture>, executor: Option<Executor> },
    /// `(params) => body`: a function without captures (`docs/language-reference/src/expr/lambdas.md`) whose parameters are locals
    /// of the enclosing body; the expression has a function pointer type. Replaced by [`ExprKind::FnRef`] to a function
    /// of its own before MIR construction (`mir_build::lambdas`).
    Lambda { params: Vec<LocalId>, body: ExprId },
    /// a capturing lambda after lambda lifting (D169): the lifted function `func` applied to the lambda's arguments
    /// followed by `captures`, the values of the enclosing body it uses (a link `&x` / `&mut x`, a copy or a moved
    /// value), which are taken anew at every call. Replaced before MIR construction (`mir_build::closures`): its
    /// calls become direct calls of `func`, and the functions it is passed to are specialized for it.
    Closure { func: DefId, captures: Vec<ExprId> },
    /// `sizeof(T)`, of type `usize`
    SizeOf(TyId),

    Return(Option<ExprId>),
    /// `target` is the index of the loop counted from the innermost one (0 = innermost)
    /// leaves the innermost enclosing loop (oof has no loop labels, D66)
    Break { value: Option<ExprId> },
    Continue,
    /// a call of a fallible function handled at the call site (`docs/language-reference/src/errors.md`). `call` evaluates to the
    /// call's outcome (type `Result { ok, err }`): a `Call` or `CallIndirect`, or the block that evaluates
    /// named arguments before it. On success, the value of the expression is `ok`: [`ExprKind::CallValue`],
    /// possibly converted to the type of the expression. On failure, `handler` runs.
    Handle { call: ExprId, ok: ExprId, handler: Handler },
    /// the success value of the call of the innermost enclosing `Handle` (only in its `ok` expression)
    CallValue,
    /// `oof::E` / `oof e`: the current function fails with the error `error` (a value of the error type)
    Throw(ExprId),
    /// `oof::E!!` / `oof e!!`: a panic naming the error `error`, and printing its text if it is a value whose type
    /// implements `Fmt` (`oof "message"!!`)
    PanicWithError { error: ExprId, text: Option<ErrorText> },
    /// `oof::NAME!!` with a name that is no variant of the function's error type (D144): a panic printing the name
    PanicNamed(String),
    /// `unreachable` / `unreachable("reason")` (type `never`): a site claimed never to be reached, a runtime check
    /// (`N`) unless hybrid borrow checking proves the claim
    Unreachable(Option<String>),
    Error,
}

/// The executor a block is spawned on (`executor.spawn { .. }`, D232).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Executor {
    /// the runtime handle of the executor (its field of type `#mut u8`), read by the spawning code
    pub handle: ExprId,
    /// a `std.thread::Serial` (else a `Pool`): its tasks hold it like a lock, so they must not wait (D45)
    pub serial: bool,
}

impl ExprKind {
    /// Calls `e` for every expression and `p` for every pattern the expression refers to directly (in source
    /// order); the callbacks may replace the ids.
    pub fn visit_ids_mut(&mut self, e: &mut dyn FnMut(&mut ExprId), p: &mut dyn FnMut(&mut PatId)) {
        let cond = |c: &mut Cond, e: &mut dyn FnMut(&mut ExprId), p: &mut dyn FnMut(&mut PatId)| match c {
            Cond::Expr(x) => e(x),
            Cond::Pattern { pat, expr } => {
                p(pat);
                e(expr)
            }
        };
        match self {
            ExprKind::Lit(_)
            | ExprKind::Str(_)
            | ExprKind::Local(_)
            | ExprKind::FnRef { .. }
            | ExprKind::Static(_)
            | ExprKind::Const(_)
            | ExprKind::None
            | ExprKind::NewBuffer
            | ExprKind::EmptySequence
            | ExprKind::SizeOf(_)
            | ExprKind::ConstArg(_)
            | ExprKind::Continue
            | ExprKind::CallValue
            | ExprKind::Spawn { executor: None, .. }
            | ExprKind::PanicNamed(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Error => {}
            ExprKind::Some(x)
            | ExprKind::Repeat { elem: x, .. }
            | ExprKind::Unsafe(x)
            | ExprKind::Unary { operand: x, .. }
            | ExprKind::Link { place: x, .. }
            | ExprKind::Deref(x)
            | ExprKind::New(x)
            | ExprKind::Discard(x)
            | ExprKind::Leak(x)
            | ExprKind::Cast(x)
            | ExprKind::Coerce { expr: x, .. }
            | ExprKind::Field { base: x, .. }
            | ExprKind::Unwrap(x)
            | ExprKind::Lambda { body: x, .. }
            | ExprKind::Spawn { executor: Some(Executor { handle: x, .. }), .. }
            | ExprKind::Throw(x)
            | ExprKind::PanicWithError { error: x, text: None } => e(x),
            ExprKind::PanicWithError { error, text: Some(t) } => {
                e(error);
                e(&mut t.text)
            }
            ExprKind::List(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Call { args: xs, .. }
            | ExprKind::Closure { captures: xs, .. }
            | ExprKind::StructInit { fields: xs, .. }
            | ExprKind::VariantInit { fields: xs, .. }
            | ExprKind::Intrinsic { args: xs, .. } => xs.iter_mut().for_each(e),
            ExprKind::Block(b) => b.visit_ids_mut(e),
            ExprKind::Binary { lhs: a, rhs: b, .. }
            | ExprKind::Assign { place: a, value: b, .. }
            | ExprKind::Index { base: a, index: b } => {
                e(a);
                e(b)
            }
            ExprKind::CallIndirect { callee, args } => {
                e(callee);
                args.iter_mut().for_each(e)
            }
            ExprKind::Slice { base, lo, hi, .. } => {
                e(base);
                lo.iter_mut().chain(hi.iter_mut()).for_each(e)
            }
            ExprKind::If { cond: c, then, else_ } => {
                cond(c, e, p);
                e(then);
                else_.iter_mut().for_each(e)
            }
            ExprKind::Ensure(claim) => claim.exprs_mut().for_each(e),
            ExprKind::Assume(x, claim) => {
                e(x);
                claim.iter_mut().flat_map(|c| c.exprs_mut()).for_each(e)
            }
            ExprKind::Loop { body, invariant, measure } => {
                invariant.iter_mut().flat_map(|c| c.exprs_mut()).for_each(&mut *e);
                measure.iter_mut().flat_map(|m| &mut m.reads).for_each(&mut *e);
                e(body)
            }
            ExprKind::While { cond: c, body, invariant, measure } => {
                cond(c, e, p);
                invariant.iter_mut().flat_map(|c| c.exprs_mut()).for_each(&mut *e);
                measure.iter_mut().flat_map(|m| &mut m.reads).for_each(&mut *e);
                e(body)
            }
            ExprKind::For { iter, body, invariant, .. } => {
                match iter {
                    ForIter::Range { lo, hi, .. } => {
                        e(lo);
                        e(hi)
                    }
                    ForIter::Elements { seq, .. } | ForIter::Consume { seq } | ForIter::RangeValue { range: seq } => e(seq),
                    ForIter::Next { init, next, pat, .. } => {
                        e(init);
                        e(next);
                        p(pat)
                    }
                }
                invariant.iter_mut().flat_map(|c| c.exprs_mut()).for_each(&mut *e);
                e(body)
            }
            ExprKind::Match { scrutinee, arms } => {
                e(scrutinee);
                for arm in arms {
                    p(&mut arm.pat);
                    arm.guard.iter_mut().for_each(&mut *e);
                    e(&mut arm.body)
                }
            }
            ExprKind::Lock { targets, body } => {
                targets.iter_mut().for_each(|t| e(&mut t.place));
                e(body)
            }
            ExprKind::Context { body, executor } => {
                if let Some(x) = executor {
                    e(&mut x.handle);
                }
                e(body)
            }
            ExprKind::Return(x) => x.iter_mut().for_each(e),
            ExprKind::Break { value } => value.iter_mut().for_each(e),
            ExprKind::Handle { call, ok, handler } => {
                e(call);
                e(ok);
                match handler {
                    Handler::Catch { block, .. } => e(block),
                    Handler::AbortWithText(ErrorText { text: x, .. })
                    | Handler::ForwardConverted { error: x, .. }
                    | Handler::ReturnFromError { value: x, .. } => e(x),
                    Handler::Forward | Handler::Abort => {}
                }
            }
        }
    }

    /// Calls `f` for every type the expression names besides its own type: type arguments, the operands of `sizeof`
    /// and of const parameters, and the types in the conditions of claims and measures.
    pub fn visit_types_mut(&mut self, f: &mut dyn FnMut(&mut TyId)) {
        if let Some(claim) = self.claim_mut() {
            claim.cond.expr.map_types(&mut |mut t| {
                f(&mut t);
                t
            });
        }
        if let Some(m) = self.measure_mut() {
            m.measure.term.visit_mut(&mut |t| t.own_types_mut().into_iter().for_each(&mut *f));
        }
        match self {
            ExprKind::Call { ty_args, .. } | ExprKind::FnRef { ty_args, .. } => ty_args.iter_mut().for_each(f),
            ExprKind::SizeOf(ty) | ExprKind::ConstArg(ty) => f(ty),
            _ => {}
        }
    }

    /// Calls `l` for every local the expression names itself (uses, declarations, bindings and captures; not those
    /// of its sub-expressions and patterns); the callback may replace the ids.
    pub fn visit_locals_mut(&mut self, l: &mut dyn FnMut(&mut LocalId)) {
        match self {
            ExprKind::Local(x) => l(x),
            ExprKind::For { binding, iter, .. } => {
                if let ForIter::Next { state, .. } = iter {
                    l(state);
                }
                l(binding)
            }
            ExprKind::Lock { targets, .. } => {
                for t in targets {
                    l(&mut t.binding);
                    t.inner.iter_mut().for_each(&mut *l);
                }
            }
            ExprKind::Lambda { params, .. } => params.iter_mut().for_each(l),
            ExprKind::Spawn { captures, .. } => captures.iter_mut().for_each(|c| l(&mut c.local)),
            ExprKind::PanicWithError { text, .. } => text.iter_mut().for_each(|t| l(&mut t.binding)),
            ExprKind::Handle { handler, .. } => match handler {
                Handler::Catch { binding, .. } => binding.iter_mut().for_each(l),
                Handler::AbortWithText(ErrorText { binding, .. })
                | Handler::ForwardConverted { binding, .. }
                | Handler::ReturnFromError { binding, .. } => l(binding),
                Handler::Forward | Handler::Abort => {}
            },
            ExprKind::Block(b) => {
                for st in &mut b.stmts {
                    match st {
                        Stmt::Local { local, .. } => l(local),
                        Stmt::Unpack { targets, .. } => targets.iter_mut().flatten().for_each(&mut *l),
                        Stmt::Expr(_) => {}
                    }
                }
            }
            ExprKind::Lit(_)
            | ExprKind::Str(_)
            | ExprKind::FnRef { .. }
            | ExprKind::Static(_)
            | ExprKind::Const(_)
            | ExprKind::ConstArg(_)
            | ExprKind::None
            | ExprKind::Some(_)
            | ExprKind::List(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Unary { .. }
            | ExprKind::Link { .. }
            | ExprKind::Deref(_)
            | ExprKind::New(_)
            | ExprKind::NewBuffer
            | ExprKind::EmptySequence
            | ExprKind::Discard(_)
            | ExprKind::Leak(_)
            | ExprKind::Assume(..)
            | ExprKind::Ensure(_)
            | ExprKind::Binary { .. }
            | ExprKind::Assign { .. }
            | ExprKind::Cast(_)
            | ExprKind::Coerce { .. }
            | ExprKind::Call { .. }
            | ExprKind::CallIndirect { .. }
            | ExprKind::Closure { .. }
            | ExprKind::StructInit { .. }
            | ExprKind::Tuple(_)
            | ExprKind::VariantInit { .. }
            | ExprKind::Intrinsic { .. }
            | ExprKind::Field { .. }
            | ExprKind::Index { .. }
            | ExprKind::Slice { .. }
            | ExprKind::Unwrap(_)
            | ExprKind::If { .. }
            | ExprKind::Loop { .. }
            | ExprKind::While { .. }
            | ExprKind::Match { .. }
            | ExprKind::Context { .. }
            | ExprKind::SizeOf(_)
            | ExprKind::Return(_)
            | ExprKind::Break { .. }
            | ExprKind::Continue
            | ExprKind::CallValue
            | ExprKind::Throw(_)
            | ExprKind::PanicNamed(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Error => {}
        }
    }

    /// The condition the expression proves statically (D215): that of `ensure`, or a loop's invariant; or that of
    /// the statement `assume`, which the compiler tries to prove.
    pub fn claim_mut(&mut self) -> Option<&mut Claim> {
        match self {
            ExprKind::Ensure(c) => Some(c),
            ExprKind::Assume(_, c) => c.as_deref_mut(),
            ExprKind::Loop { invariant, .. } | ExprKind::While { invariant, .. } | ExprKind::For { invariant, .. } => {
                invariant.as_deref_mut()
            }
            _ => None,
        }
    }

    /// The measure of a loop (`decreases e`), if it has one.
    pub fn measure_mut(&mut self) -> Option<&mut LoopMeasure> {
        match self {
            ExprKind::Loop { measure, .. } | ExprKind::While { measure, .. } => measure.as_deref_mut(),
            _ => None,
        }
    }

    /// The expressions and patterns the expression refers to directly, in source order.
    pub fn children(&self) -> (Vec<ExprId>, Vec<PatId>) {
        let (mut es, mut ps) = (Vec::new(), Vec::new());
        self.clone().visit_ids_mut(&mut |x| es.push(*x), &mut |x| ps.push(*x));
        (es, ps)
    }

    /// The locals the expression declares (for its sub-expressions): the bindings of `for`, `lock`, `catch`,
    /// the parameters of a lambda and the variables declared by the statements of a block (pattern bindings:
    /// [`PatKind::bound_local`]).
    pub fn declared_locals(&self) -> Vec<LocalId> {
        match self {
            ExprKind::For { binding, iter: ForIter::Next { state, .. }, .. } => vec![*state, *binding],
            ExprKind::For { binding, .. } => vec![*binding],
            ExprKind::Lock { targets, .. } => targets.iter().map(|t| t.binding).collect(),
            ExprKind::Lambda { params, .. } => params.clone(),
            ExprKind::Handle { handler: Handler::Catch { binding: Some(b), .. }, .. } => vec![*b],
            ExprKind::PanicWithError { text: Some(t), .. } => vec![t.binding],
            ExprKind::Handle {
                handler:
                    Handler::AbortWithText(ErrorText { binding, .. })
                    | Handler::ForwardConverted { binding, .. }
                    | Handler::ReturnFromError { binding, .. },
                ..
            } => vec![*binding],
            ExprKind::Block(b) => b
                .stmts
                .iter()
                .flat_map(|s| match s {
                    Stmt::Local { local, .. } => vec![*local],
                    Stmt::Unpack { targets, .. } => targets.iter().flatten().copied().collect(),
                    Stmt::Expr(_) => vec![],
                })
                .collect(),
            _ => vec![],
        }
    }
}

impl Block {
    fn visit_ids_mut(&mut self, e: &mut dyn FnMut(&mut ExprId)) {
        for s in &mut self.stmts {
            match s {
                Stmt::Local { init, .. } => init.iter_mut().for_each(&mut *e),
                Stmt::Unpack { value, .. } | Stmt::Expr(value) => e(value),
            }
        }
        self.tail.iter_mut().for_each(e)
    }
}

impl PatKind {
    /// Calls `p` for every sub-pattern (the callback may replace the ids).
    pub fn visit_ids_mut(&mut self, p: &mut dyn FnMut(&mut PatId)) {
        match self {
            PatKind::Some(x) | PatKind::Member { pat: x, .. } => p(x),
            PatKind::Variant { fields: xs, .. } | PatKind::Tuple(xs) | PatKind::Or(xs) => xs.iter_mut().for_each(p),
            _ => {}
        }
    }

    /// Calls `l` for the local a binding pattern binds (the callback may replace the id).
    pub fn visit_locals_mut(&mut self, l: &mut dyn FnMut(&mut LocalId)) {
        if let PatKind::Binding { local, .. } = self {
            l(local)
        }
    }

    /// The local a binding pattern binds.
    pub fn bound_local(&self) -> Option<LocalId> {
        match self {
            PatKind::Binding { local, .. } => Some(*local),
            _ => None,
        }
    }
}

/// What happens when a handled call fails (`docs/language-reference/src/errors.md`).
/// The text a panic prints for an error held as a value whose type implements `Fmt` (D228): the error is moved into
/// `binding`, and `text` formats it (`binding.to_str()`, of type `[char]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ErrorText {
    pub binding: LocalId,
    pub text: ExprId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Handler {
    /// `call catch [e] { .. }`: the error is bound to `binding` (of the callee's error type), and `block`
    /// gives the value of the expression
    Catch { binding: Option<LocalId>, block: ExprId },
    /// `call!`: the current function fails with the same error
    Forward,
    /// `call!!`: a panic naming the error and the callee
    Abort,
    /// `call!!` failing with an error held as a value whose type implements `Fmt` (D228): the panic prints the
    /// error's text with its type and the callee
    AbortWithText(ErrorText),
    /// `call!` whose error converts to the function's error type by an `@implicit` constructor (D228): the error is
    /// moved into `binding`, and the function fails with `error` (the conversion of `binding`)
    ForwardConverted { binding: LocalId, error: ExprId },
    /// `call!` in a function that returns a `FromError` type instead of failing (D228): the error is moved into
    /// `binding`, and the function returns `value` (`R::from_error(binding)`, with the error converted)
    ReturnFromError { binding: LocalId, value: ExprId },
}

/// The function item ([`ExprKind::FnRef`]) or lambda whose value the function value `e` of `exprs` is, if that is
/// known: `e` itself, or what it converts to another function type. `None` for every other function pointer.
pub fn named_function(exprs: &[Expr], mut e: ExprId) -> Option<ExprId> {
    loop {
        match exprs[e.0 as usize].kind {
            ExprKind::FnRef { .. } | ExprKind::Lambda { .. } => return Some(e),
            ExprKind::Coerce {
                kind: Coercion::SetWiden | Coercion::Precondition | Coercion::DropCapabilities, expr
            } => e = expr,
            _ => return None,
        }
    }
}

/// The operations the compiler implements itself (calls of intrinsic functions and built-in operations).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Intrinsic {
    /// writes formatted text (an f-string, D115): `args[0]` is the `std.fmt::Formatter` written to, `args[1]` the
    /// template (`ExprKind::Str`, see `utils::format_spec`), the others the values of its holes (numbers, `u1`,
    /// `char` and `[]char`); `Println` ends with a line break
    Println,
    /// see `Println`, without the line break
    Print,
    /// `replace(&mut place, value)`
    Replace,
    /// `ignore(p)` / `p->ignore()` (D128): gives up the owning raw pointer `p` without freeing its memory; the type
    /// checker lowers it to [`ExprKind::Leak`]
    Ignore,
    /// `swap(&mut a, &mut b)`
    Swap,
    /// `x.len` of arrays, slices and buffers; `args[0]` is the array place, the slice link or the growable
    /// array place (owners and links are already dereferenced)
    Len,
    /// `buf.push(x)`; `args` are `&mut buf` (type `&mut [T]`) and the value
    Push,
    /// `buf.pop()`; `args[0]` is `&mut buf`; the result has type `?T`
    Pop,
    /// `buffer_reserve(&mut buf, n)`, internal to `std.array` (the fallible growth of `try_push`, `try_reserve`,
    /// `try_append`): makes room for `n` more elements, relocating the element storage like `push` (with its
    /// relocation check); the result (`u1`) is whether that succeeded, `false` when no memory is left (the array is
    /// unchanged then). It never changes the length.
    Reserve,
    /// `Future::join(p)`: waits for the context and yields its value (consumes the future)
    Join,
    /// `Future::cancel(p)`: requests cancellation, waits for the context and yields its value, which the caller
    /// discards (consumes the future)
    Cancel,
    /// `thread::cancelled()`: whether the running task has been cancelled
    Cancelled,
    /// `unlinked(p)` (D104): no link points into the storage that destroying the value at the place `p` would check
    /// (the lifetime check `L` of destroying it would succeed); `args[0]` is the place
    Unlinked,
    /// `owns(p, q)`: the value at the place `p` owns (transitively) the storage root containing the place `q`, or is
    /// stored in it (the ownership check `O` of installing `p` into `q` would fail)
    Owns,
    /// `unviewed(p)`: no held view conflicts with a write to the place `p` (the access check `A` would succeed)
    Unviewed,
    /// `unlocked`: the thread holds no lock on shared-mutable storage (the deadlock check `D` would succeed)
    Unlocked,
    /// an operation of the library on the value at the raw pointer `args[0]`, which MIR building lowers to statements
    InPlace(InPlace),
    /// a call of a function declared `@intrinsic` in `cix` (made by monomorphization); `args` are the value
    /// arguments, without the constant orderings, which are part of the call
    Cix(CixCall),
}

/// The operations on the value a raw pointer points to, behind `mem::destroy` and `mem::take` and in `sal.heap`. Each
/// has the lifetime check of the storage that holds the value: a link into it would lead to a value that is gone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InPlace {
    /// `destroy_in_place(p)`: destroys the value (nothing for a type whose values end without a trace)
    Destroy,
    /// `destroy_all_in_place(p, count)`: destroys the `count` values from `p` on as one group
    DestroyAll,
    /// `take_from_place(p)`: moves the value out
    Take,
    /// `check_block_freed(p)`: only the check, before the block that starts at `p` is freed
    CheckFreed,
    /// `check_block_moved(p)`: only the check, before the block that starts at `p` is moved
    CheckMoved,
    /// `counted_size(p)`: the size of a value if one value of a block can end, with the check of the links to it, while
    /// its neighbours stay, otherwise 0; the block keeps a count for each value then
    CountedSize,
}

impl Intrinsic {
    /// The name of the intrinsic in the source.
    pub fn name(self) -> &'static str {
        match self {
            Intrinsic::Println => "io::println",
            Intrinsic::Print => "io::print",
            Intrinsic::Replace => "replace",
            Intrinsic::Swap => "swap",
            Intrinsic::Ignore => "ignore",
            Intrinsic::Len => "len",
            Intrinsic::Push => "push",
            Intrinsic::Pop => "pop",
            Intrinsic::Reserve => "buffer_reserve",
            Intrinsic::Join => "Future::join",
            Intrinsic::Cancel => "Future::cancel",
            Intrinsic::Cancelled => "thread::cancelled",
            Intrinsic::Unlinked => "unlinked",
            Intrinsic::Owns => "owns",
            Intrinsic::Unviewed => "unviewed",
            Intrinsic::Unlocked => "unlocked",
            Intrinsic::InPlace(InPlace::Destroy) => "destroy_in_place",
            Intrinsic::InPlace(InPlace::DestroyAll) => "destroy_all_in_place",
            Intrinsic::InPlace(InPlace::Take) => "take_from_place",
            Intrinsic::InPlace(InPlace::CheckFreed) => "check_block_freed",
            Intrinsic::InPlace(InPlace::CheckMoved) => "check_block_moved",
            Intrinsic::InPlace(InPlace::CountedSize) => "counted_size",
            Intrinsic::Cix(call) => call.op.spec().name,
        }
    }

    /// Whether only the library module declaring the intrinsic may name it (it is not public).
    pub fn is_internal(self) -> bool {
        matches!(self, Intrinsic::Reserve | Intrinsic::InPlace(_))
    }

    /// Whether the intrinsic is a memory predicate (a test of the metadata of hybrid borrow checking).
    pub fn is_memory_predicate(self) -> bool {
        matches!(self, Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked)
    }
}

/// A local of the enclosing body used by a spawned block (`docs/language-reference/src/concurrency.md#what-a-task-may-use`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Capture {
    pub local: LocalId,
    pub mode: CaptureMode,
}

/// How a context uses a local of the enclosing body, i.e. how it is passed to the lifted function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CaptureMode {
    /// a copy of the value (of a copy type without links)
    Copy,
    /// the value is moved into the context; it must be isolated (check `T`)
    Move,
    /// a link `&x`; the context holds a shared view on `x`'s root while it runs
    Read,
    /// a link `&mut x`; the context holds an exclusive view on `x`'s root while it runs
    Write,
    /// a link `&sync x` to a shared-mutable local (accessed in `lock` blocks on both sides)
    Sync,
}

impl CaptureMode {
    /// Whether the local is passed by link (the context must be joined while the local lives).
    pub fn by_link(self) -> bool {
        matches!(self, CaptureMode::Read | CaptureMode::Write | CaptureMode::Sync)
    }

    /// Whether the context holds a view on the local's root while it runs.
    pub fn holds_view(self) -> bool {
        matches!(self, CaptureMode::Read | CaptureMode::Write)
    }
}

/// One target of a `lock` block.
#[derive(Debug, Clone)]
pub struct LockTarget {
    pub binding: LocalId,
    pub mutable: bool,
    pub place: ExprId,
    /// the place is shared-mutable storage: the block acquires its reader-writer lock (instead of a held view)
    pub sync: bool,
    /// an *inner lock* (D142): the place lies inside a shared-mutable root and is reached through `base`, the
    /// binding of the innermost enclosing `lock` block, whose outermost block on the root locks it for reading
    pub inner: Option<LocalId>,
    /// the target is locked `as frame`: the block only keeps the structure of its place, whose parts are locked
    /// further through the binding; `Some(true)` if an inner lock (or one nested in it) writes
    pub frame: Option<bool>,
    /// the other targets of the block that the thread holds while it waits for a lock inside this one, if the program text
    /// doesn't show that they come before it in the lock order
    pub beside: Vec<HeldBeside>,
}

/// Another target of a `lock` block that must come before the one it is stored at (`LockTarget::beside`). It holds positions
/// in the block and no ids, because the ids of expressions and locals change when a body is taken apart.
#[derive(Debug, Clone, Copy)]
pub struct HeldBeside {
    /// its position among the targets of the block
    pub target: usize,
    /// the two places may part at this index of both, counted from their base (`None`: other roots, or it doesn't show)
    pub index: Option<usize>,
}

/// How a collecting `for` loop stores the values of its body (D65,
/// `docs/language-reference/src/expr/control-flow.md#collecting-loops`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Collect {
    /// into a growable array `[T]`; with `filter`, the body has type `?T` and only the payloads of `some` are stored
    Buffer { filter: bool },
    /// into an array `[T; N]` (the type of the loop) of plain copy elements: the loop runs exactly `N` times and
    /// cannot skip an element
    Array,
}

/// What a `for` loop iterates over.
#[derive(Debug, Clone)]
pub enum ForIter {
    /// `for i in lo..hi` / `lo..=hi`
    Range { lo: ExprId, hi: ExprId, inclusive: bool },
    /// `for i in r` over a `Range[T]` value `r` (of integers or characters): the same counting loop from its `lo` to
    /// its `hi`, which it includes if its `inclusive` is set
    RangeValue { range: ExprId },
    /// over the elements of the array, slice or growable array place `seq` (reached through links and owners),
    /// which stays usable: `for &x in a`, `for &mut x in a`, `for x in &a` (links), or `for x in a` with copy
    /// elements (copies)
    Elements { seq: ExprId, access: ElemAccess },
    /// `for x in a` consuming an array or growable array: its elements are moved into `x` (D94)
    Consume { seq: ExprId },
    /// over the values of an iterator (D225): `init` (the iterator, e.g. `c.iter()`) is stored in the mutable local
    /// `state` (an iterator, or a mutable link to one that is iterated in place), and each iteration evaluates
    /// `next` (`state.next()`, of type `?T`) and matches it against `pat` (`some(x)`, binding the loop's variable);
    /// the loop ends at the first `none`
    Next { state: LocalId, init: ExprId, next: ExprId, pat: PatId },
}

/// How the variable of a `for` loop over the elements of a place gets each element.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ElemAccess {
    /// a link (`&T` / `&mut T`) to the element
    Link { mutable: bool },
    /// a copy of the element (copy element types); the length is read once, before the first iteration
    Copy,
}

/// A block: its statements and the expression that gives its value, if any.
#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<ExprId>,
}

/// A statement of a block.
#[derive(Debug, Clone)]
pub enum Stmt {
    /// declaration of a local, with optional initializer
    Local { local: LocalId, init: Option<ExprId> },
    /// unpacking `a, b := value`: the value is moved into the bound locals field by field (`None` = ignored field)
    Unpack { targets: Vec<Option<LocalId>>, value: ExprId },
    Expr(ExprId),
}

/// The condition of an `if` or `while`: a `u1` expression, or a pattern the expression must match (`if some(x) = e`).
#[derive(Debug, Clone)]
pub enum Cond {
    Expr(ExprId),
    Pattern { pat: PatId, expr: ExprId },
}

/// An arm of a `match`: taken if the pattern matches and the guard, if any, holds.
#[derive(Debug, Clone)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

/// How a pattern binding obtains its value (see `docs/language-reference/src/expr/match.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingMode {
    /// copies or moves the matched value
    Value,
    /// binds a link to the matched owner's target (matching through a link); `in_place`: a link to the matched part
    /// itself, a part of a move type matched through a link (D121): the binding denotes the part in place, and the
    /// arm holds a view of the matched value's storage root
    Link { mutable: bool, in_place: bool },
}

/// A typed pattern: `origin` is the AST node it was checked from.
#[derive(Debug, Clone)]
pub struct Pat {
    pub kind: PatKind,
    pub ty: TyId,
    pub span: Span,
    pub origin: NodeId,
}

/// The kinds of typed patterns.
#[derive(Debug, Clone, PartialEq)]
pub enum PatKind {
    Wild,
    Binding { local: LocalId, mode: BindingMode },
    Lit { value: i128 },
    Range { lo: i128, hi: i128, inclusive: bool },
    Bool(bool),
    None,
    Some(PatId),
    /// payload-free variant
    Const(DefId),
    Variant { def: DefId, fields: Vec<PatId> },
    /// `(p, q, ..)`: the elements of a tuple (D153), matched by field
    Tuple(Vec<PatId>),
    Or(Vec<PatId>),
    /// a type pattern `T p` (D249): matches the values of the member `member` of an error union, whose value `pat`
    /// (a binding or `_`) matches. Monomorphization makes it a pattern of the member's variant of the union's
    /// wrapper enum, so later passes never see it
    Member { member: TyId, pat: PatId },
}
