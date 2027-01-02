//! Abstract syntax tree of oof (see `docs/language-reference`).
//!
//! The AST is a faithful representation of the source: no desugaring, no name resolution and no
//! types. Every node that later passes need to refer to carries a `NodeId`, unique within a module,
//! assigned in pre-order by the parser. Node ids double as the basis for stable instrumentation ids.

use crate::datastructures::span::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(pub u32);

impl NodeId {
    /// The first id of nodes that are not written where they are (see [`Self::inserted`]).
    const INSERTED: u32 = 1 << 31;

    /// The id of the `n`th node that belongs to a copy of a default value in a call, which the type checker inserted: no
    /// node of a module has it.
    pub fn inserted(n: u32) -> NodeId {
        NodeId(Self::INSERTED | n)
    }

    /// Whether the node belongs to a copied default value: it is located at the call that leaves the argument out,
    /// but it is not written there.
    pub fn is_inserted(self) -> bool {
        self.0 >= Self::INSERTED && self.0 != u32::MAX
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

/// `a::b::c`
#[derive(Debug, Clone, PartialEq)]
pub struct Path {
    pub segments: Vec<Ident>,
    pub span: Span,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Module {
    pub attrs: Vec<Attribute>, // inner attributes `@!name`
    pub items: Vec<Item>,
    /// the static assertions `assert(cond)` between the items (D238), checked at compile time
    pub asserts: Vec<StaticAssert>,
}

/// `assert(cond)` at module level (D238): `cond` is a `u1` expression evaluated at compile time; the program is
/// rejected if it is false.
#[derive(Debug, Clone, PartialEq)]
pub struct StaticAssert {
    pub cond: Expr,
    /// the whole `assert(..)`
    pub span: Span,
}

/// `@name` or `@name(args)`; inner attributes `@!name` apply to the enclosing module.
#[derive(Debug, Clone, PartialEq)]
pub struct Attribute {
    pub name: Ident,
    pub args: Vec<Expr>,
    pub span: Span,
}

// ------------------------------------------------------------------------------------------------
// ITEMS
// ------------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Item {
    pub id: NodeId,
    pub attrs: Vec<Attribute>,
    pub is_pub: bool,
    pub kind: ItemKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ItemKind {
    Use(UseItem),
    /// `use <type> as Name[params];` (D150)
    Alias(NamedType),
    Ext(ExtItem),
    Struct(StructItem),
    Enum(EnumItem),
    /// `enum X = A | B ..` (D234): a union enum, a new enum with the variants of its members
    UnionEnum(NamedType),
    Fn(FnItem),
    Static(StaticItem),
    Trait(TraitItem),
    Impl(ImplItem),
    Extern(ExternItem),
    /// `attr(targets) for Trait name(params)`: a helper attribute of a generator (D239)
    Attr(AttrDecl),
}

/// `attr(field, variant) for Parser arg(?char short, [char] help)` (D239,
/// `docs/language-reference/src/items/annotations.md#helper-attributes`): an attribute `@arg(..)` that the generator
/// of `Parser` reads, written on the items of a type declared `@impl(Parser)`. After `for`, there may be several traits.
#[derive(Debug, Clone, PartialEq)]
pub struct AttrDecl {
    /// the kinds of places it may be written (`struct`, `enum`, `field`, `variant`, `fn`, `param`), as written
    pub targets: Vec<Ident>,
    /// the traits whose generators read it, at least one
    pub traits: Vec<Path>,
    pub name: Ident,
    pub params: Vec<AttrParam>,
}

/// A parameter `T name` or `T name = value` of a helper attribute.
#[derive(Debug, Clone, PartialEq)]
pub struct AttrParam {
    pub ty: Type,
    pub name: Ident,
    pub default: Option<Box<Expr>>,
    pub span: Span,
}

/// `use .a.b::c as d;`, `use a.b::{c, d as e};`, `use a.b::*;`, `use a.b as m;`
#[derive(Debug, Clone, PartialEq)]
pub struct UseItem {
    /// path starts with `.` (relative to the current module's directory)
    pub relative: bool,
    pub module: Vec<Ident>,
    pub tree: UseTree,
}

#[derive(Debug, Clone, PartialEq)]
pub enum UseTree {
    /// `use a.b;` or `use a.b as m;` — binds the module itself
    Module { alias: Option<Ident> },
    /// `use a.b::*;`
    Glob,
    /// `use a.b::c [as d];` and `use a.b::{c [as d], ...};`
    Items(Vec<UseEntry>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct UseEntry {
    pub attrs: Vec<Attribute>,
    /// the structs a nested type is declared in, outermost first: `LexerErr` in `LexerErr::Kind`
    pub outer: Vec<Ident>,
    pub name: Ident,
    pub alias: Option<Ident>,
}

impl UseEntry {
    /// The name that the entry binds in the importing module: its alias, or else the last part of its path.
    pub fn bound(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.name)
    }

    /// The name of the item in its own module: `LexerErr::Kind` for a type declared inside a struct.
    pub fn item_name(&self) -> String {
        let outer = self.outer.iter().map(|o| format!("{}::", o.name));
        outer.chain([self.name.name.clone()]).collect()
    }

    /// The path of the item as written, without attributes and alias.
    pub fn path_span(&self) -> Span {
        Span::new(self.outer.first().unwrap_or(&self.name).span.lo, self.name.span.hi)
    }
}

impl Type {
    /// Whether this is the type of a field that declares its type itself (`enum Kind(..) kind`, see [`StructItem`]):
    /// the type is then written nowhere, and its span is that of the declared name.
    pub fn is_declared_here(&self) -> bool {
        matches!(&self.kind, TypeKind::Path { path, .. } if path.segments[0].name.contains("::"))
    }
}

/// `<type> as Name[params]` in a `use` or `ext` item (D150): a type expression and the name bound to it. The
/// parameters are the names in brackets after the name (`use [T] as List[T]`), with optional bounds.
#[derive(Debug, Clone, PartialEq)]
pub struct NamedType {
    pub target: Type,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
}

/// An `ext` item: new nominal types with the representation of existing ones.
#[derive(Debug, Clone, PartialEq)]
pub enum ExtItem {
    /// `ext a.b::T [as N];`, `ext a.b::{T, U as V};`: types of another module
    Entries { relative: bool, module: Vec<Ident>, entries: Vec<UseEntry> },
    /// `ext <type> as Name[params];`: any type expression (`ext u64 as Meters`, `ext [u8] as Bytes`)
    Type(NamedType),
}

/// A generic parameter: a type parameter `T: Bound + Bound`, or a const parameter `usize N: N > 0` (D164) with the
/// type of its values and an optional condition.
#[derive(Debug, Clone, PartialEq)]
pub struct GenericParam {
    pub name: Ident,
    pub bounds: Vec<Path>,
    /// the type of a const parameter's values; `None` for a type parameter
    pub kind: Option<Type>,
    /// the condition of a const parameter (`N > 0`)
    pub cond: Option<Box<Expr>>,
}

impl GenericParam {
    /// A type parameter with the given bounds.
    pub fn ty(name: Ident, bounds: Vec<Path>) -> Self {
        GenericParam { name, bounds, kind: None, cond: None }
    }
}

/// The spans of the attributes that say whether the values of a struct or enum are copied and how they end; at most one is
/// written. Without one, the type is a copy type if it can be one, and affine otherwise.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub struct TypeAttrs {
    /// `@copy`: copied
    pub copy: Option<Span>,
    /// `@affine`: moved, and destroyed implicitly
    pub affine: Option<Span>,
    /// `@linear`: moved, and consumed explicitly (D137). Not `@linear(R)`, which makes only some instances linear
    pub linear: Option<Span>,
}

/// A `struct` (`docs/language-reference/src/items/structs.md`): copied if its fields can be, unless declared `@affine` or
/// `@linear`.
///
/// A struct or enum declared as the type of a field (`struct LexerErr(enum Kind(..) kind)`) is an item of its own that
/// directly follows the outer struct in [`Module::items`]: its `name` is the path below the outer struct
/// (`LexerErr::Kind`, located at `Kind`), its `generics` are those of the outer struct, and the field has the type of
/// that name.
#[derive(Debug, Clone, PartialEq)]
pub struct StructItem {
    /// the attributes `@copy`, `@affine` and `@linear`
    pub kind: TypeAttrs,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    pub fields: Vec<FieldDef>,
    /// declared without a field list (`struct File`): an opaque type of a SAL reference module, whose port supplies
    /// the fields (design of liboof §5.2); an error everywhere else
    pub opaque: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FieldDef {
    pub id: NodeId,
    /// helper attributes of generators (D239); the language's own attributes do not apply to fields
    pub attrs: Vec<Attribute>,
    pub is_pub: bool,
    pub ty: Type,
    pub name: Ident,
    /// `T name: cond` (a struct field, D240): the invariant every value of the struct satisfies; it may read the
    /// struct's fields (`docs/language-reference/src/conditions.md#conditions-on-struct-fields`)
    pub cond: Option<Box<Expr>>,
    /// `T name = value`: the argument of a construction that leaves the field out
    /// (`docs/language-reference/src/items/structs.md#default-values`)
    pub default: Option<Box<Expr>>,
    /// the field without its attributes; one that declares its type (`pub enum Kind(..) kind`) only up to the name of
    /// the type, so that messages do not mark the whole declaration
    pub span: Span,
}

/// An `enum` (`docs/language-reference/src/items/enums.md`): copied if its payloads can be, unless declared `@affine` or
/// `@linear`. One declared as the type of a struct field is described at [`StructItem`].
#[derive(Debug, Clone, PartialEq)]
pub struct EnumItem {
    /// the attributes `@copy`, `@affine` and `@linear`
    pub kind: TypeAttrs,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    pub variants: Vec<Variant>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Variant {
    pub id: NodeId,
    /// helper attributes of generators (D239)
    pub attrs: Vec<Attribute>,
    pub name: Ident,
    pub kind: VariantKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum VariantKind {
    /// `A` or `A = 3`
    Unit { discriminant: Option<Box<Expr>> },
    /// `A(T, U)`
    Tuple(Vec<PayloadDef>),
    /// `A(T f, U g)`
    Record(Vec<FieldDef>),
}

/// A value of a variant without a name.
#[derive(Debug, Clone, PartialEq)]
pub struct PayloadDef {
    /// helper attributes of generators (D239)
    pub attrs: Vec<Attribute>,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FnItem {
    pub sig: FnSig,
    /// `None` for trait-required functions and extern declarations
    pub body: Option<Block>,
    /// an associated constant `T NAME = value` of an impl (D201): a function without parameters whose body is the
    /// value; it is named without a call (`Type::NAME`)
    pub constant: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FnSig {
    /// `override` (impl members that replace a provided trait function or the field-wise constructor)
    pub is_override: bool,
    pub is_unsafe: bool,
    pub ret: Type,
    /// `Some` for methods: `.name` (`mutable == false`) or `mut.name` (`mutable == true`)
    pub receiver: Option<Receiver>,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    /// the error type after `!` (`!E`, `!E1 | E2`)
    pub error_ty: Option<Type>,
    /// `ensure cond` after the signature: the postcondition every normal return must establish (D214); the function's
    /// name denotes its result
    pub ensure: Option<Box<Expr>>,
    /// `decreases measure` after the signature (and the postcondition): an unsigned integer over the parameters
    /// that every recursive call decreases
    pub decreases: Option<Box<Expr>>,
    /// the signature up to the error type (without the postcondition)
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Receiver {
    pub mutable: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Param {
    pub id: NodeId,
    /// helper attributes of generators (D239)
    pub attrs: Vec<Attribute>,
    pub is_mut: bool,
    pub ty: Type,
    pub name: Ident,
    /// `T name: cond`: the precondition every call must establish (D86, `docs/language-reference/src/conditions.md`)
    pub cond: Option<Box<Expr>>,
    /// `T name = value`: the argument of a call that leaves the parameter out
    /// (`docs/language-reference/src/items/functions.md#default-values`)
    pub default: Option<Box<Expr>>,
    pub span: Span,
}

/// A parameter of a lambda: `[mut] [T] name`. Without a type, it is taken from the expected function type.
#[derive(Debug, Clone, PartialEq)]
pub struct LambdaParam {
    pub id: NodeId,
    pub is_mut: bool,
    pub ty: Option<Type>,
    pub name: Ident,
    pub span: Span,
}

/// `static [mut|sync] T name [: cond] = value;`
#[derive(Debug, Clone, PartialEq)]
pub struct StaticItem {
    pub modifier: DeclModifier,
    pub ty: Type,
    pub name: Ident,
    /// the condition every value of the global satisfies (D148)
    pub cond: Option<Box<Expr>>,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TraitItem {
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    /// the supertraits after `:` (`trait Ord: Eq`, `trait IndexMut[K, V]: Index[K, V]`): every implementing type
    /// implements them too
    pub supertraits: Vec<SuperTrait>,
    pub items: Vec<Item>,
}

/// A supertrait as written after the `:` of a trait: the trait and, for a generic trait, its arguments in terms of
/// the declaring trait's parameters (`Index[K, V]`).
#[derive(Debug, Clone, PartialEq)]
pub struct SuperTrait {
    pub path: Path,
    pub args: Vec<Type>,
    pub span: Span,
}

/// `impl T { .. }` or `impl Trait for T { .. }`
#[derive(Debug, Clone, PartialEq)]
pub struct ImplItem {
    /// synthesized by the compiler for the provided destructor of a struct or enum (see
    /// `passes::resolver::destructors`), not written in the source
    pub provided: bool,
    /// the type parameters declared in a list: synthesized impls, and the removed form `impl[T] ..` (an error,
    /// kept for recovery). Written impls introduce their parameters in the header instead (D122): every name in a
    /// type-argument position of the header that does not resolve is a parameter (decided by the type checker).
    pub generics: Vec<GenericParam>,
    /// the bounds written in the header at a parameter's occurrence (`impl Vector[T: Copy + Fmt]`)
    pub header_bounds: Vec<GenericParam>,
    pub trait_: Option<Path>,
    /// the type arguments of a generic trait: `impl Iterator[u32] for Counter`
    pub trait_args: Vec<Type>,
    pub self_ty: Type,
    pub items: Vec<Item>,
}

/// `extern "C" { ... }`
#[derive(Debug, Clone, PartialEq)]
pub struct ExternItem {
    pub abi: String,
    pub items: Vec<Item>,
}

// ------------------------------------------------------------------------------------------------
// TYPES
// ------------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeKind {
    /// primitive types are paths too (`u8`, `u1`); resolution decides
    Path { path: Path, args: Vec<Type> },
    SelfType,
    /// `[T; N]`
    Array { elem: Box<Type>, len: Box<Expr> },
    /// `?T`
    Optional(Box<Type>),
    /// `*T`, `*mut T`
    Owner { mutable: bool, target: Box<Type> },
    /// `[T]` (growable array)
    Buffer(Box<Type>),
    /// `&T`, `&mut T`
    Link { mutable: bool, target: Box<Type> },
    /// `[]T`, `[]mut T`
    Slice { mutable: bool, elem: Box<Type> },
    /// `sync T` — shared-mutable qualifier (`&sync Node`, `sync i32` in a field)
    Sync(Box<Type>),
    /// `#T`, `#mut T`, `#own T` (D128; `own` is a contextual keyword after `#`)
    Raw { mutable: bool, own: bool, target: Box<Type> },
    /// `[@cap ..] [unsafe] fn R (A, B) [!E]`, parameters optionally named and with conditions: `fn R (A a, B b: b
    /// != 0)`; the capability qualifiers (`@nowait`, D170) are the names after `@`
    Fn {
        caps: Vec<Ident>,
        is_unsafe: bool,
        ret: Box<Type>,
        params: Vec<FnTypeParam>,
        error_ty: Option<Box<Type>>,
    },
    /// `(A, B, ..)` with at least two elements (D153); `(T)` is `T` itself
    /// `names`: the names of the elements (`(u32 x, u32 y)`), one for each or none
    Tuple { elems: Vec<Type>, names: Vec<Ident> },
    /// `A | B`, `A & B`: the union or intersection of enum set types (D228)
    SetOp { op: SetOp, lhs: Box<Type>, rhs: Box<Type> },
    /// a value given for a const parameter (D164): a literal or an expression of constants and const parameters
    /// (`3`, `'a'`, `true`, `N + 1`). A plain name (`N`) is a `Path`; the type checker decides what it denotes.
    Const(Box<Expr>),
    /// a bare `!` without a type: the error set is inferred from the function's body (D249); only the error clause
    /// of a function with a body may have it (the type checker reports it elsewhere)
    InferredErrors,
}

/// The operator of an enum set type (D228).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SetOp {
    /// `A | B`: the variants of both
    Union,
    /// `A & B`: the variants common to both
    Intersection,
}

impl SetOp {
    pub fn symbol(self) -> &'static str {
        match self {
            SetOp::Union => "|",
            SetOp::Intersection => "&",
        }
    }
}

/// A parameter of a function type: its type, optionally a name and, for a named parameter, a precondition (D86).
#[derive(Debug, Clone, PartialEq)]
pub struct FnTypeParam {
    pub ty: Type,
    pub name: Option<Ident>,
    pub cond: Option<Box<Expr>>,
}

// ------------------------------------------------------------------------------------------------
// STATEMENTS AND BLOCKS
// ------------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub id: NodeId,
    pub stmts: Vec<Stmt>,
    /// trailing expression without `;` — the value of the block
    pub tail: Option<Box<Expr>>,
    pub span: Span,
    /// written `=> expr` (D-2026-12-22c), which is `{ expr }`: only the parser tells them apart, since a statement
    /// ends after such a body as after an expression, not after its closing brace
    pub arrow: bool,
}

/// What handles the error of `e catch ..` (D241).
#[derive(Debug, Clone, PartialEq)]
pub enum CatchHandler {
    /// `catch [name] { .. }`: the block, with the error bound to `name` if one is written
    Block { binding: Option<Ident>, block: Block },
    /// `catch v`: the value in place of the failed one
    Value(Box<Expr>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Stmt {
    pub id: NodeId,
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StmtKind {
    /// `[mut|sync] T name [: cond] [= init];`, `[mut|sync] name := init;` or `[mut|sync] name: cond = init;`
    /// (`ty == None`). `cond` is the condition every value of the variable satisfies (D148).
    Local {
        modifier: DeclModifier,
        ty: Option<Type>,
        name: Ident,
        cond: Option<Box<Expr>>,
        init: Option<Expr>,
    },
    /// `a, mut b, _, .. := e;`
    Unpack { targets: Vec<UnpackTarget>, value: Expr },
    /// `p.x, p.y = a, b;` (D240): the values are computed first, then the places are written, as one write of all of
    /// them (`docs/language-reference/src/expr/operators.md#joint-assignment`)
    JointAssign { places: Vec<Expr>, values: Vec<Expr> },
    /// an expression statement; `semi` records whether it was terminated by `;` (statements end at `;`, before `}`
    /// or at a line break, see `parser`). The last expression of a block without `;` is `Block::tail` instead.
    Expr { expr: Expr, semi: bool },
}

/// The modifier of a declared variable: none (immutable), `mut`, or `sync` (shared by tasks and written in `lock`
/// blocks, D244).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclModifier {
    None,
    Mut,
    Sync,
}

#[derive(Debug, Clone, PartialEq)]
pub enum UnpackTarget {
    Binding { modifier: DeclModifier, name: Ident },
    Ignore(Span),
    Rest(Span),
}

// ------------------------------------------------------------------------------------------------
// EXPRESSIONS
// ------------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    pub id: NodeId,
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    /// The type this expression spells if it is read as a type argument (`f[u32]`, `a[i]`: the brackets after a
    /// name are type arguments or an index, decided by what the name denotes). `None` if it cannot be a type.
    /// Paths are types, `*e` an owner, `&e` / `&mut e` a link, `[e]` a growable array, `[e; n]` an array, and
    /// `P[e]` / `P[e, f]` a generic type, `(e, f)` a tuple type.
    pub fn as_type(&self) -> Option<Type> {
        let kind = match &self.kind {
            ExprKind::Path { path, type_args } => TypeKind::Path { path: path.clone(), args: type_args.clone() },
            ExprKind::Index { base, index } => match &base.kind {
                ExprKind::Path { path, type_args } if type_args.is_empty() => {
                    TypeKind::Path { path: path.clone(), args: vec![index.as_type()?] }
                }
                _ => return None,
            },
            ExprKind::Unary { op: UnOp::Deref, operand } => {
                TypeKind::Owner { mutable: false, target: Box::new(operand.as_type()?) }
            }
            ExprKind::Link { mutable, operand } => {
                TypeKind::Link { mutable: *mutable, target: Box::new(operand.as_type()?) }
            }
            ExprKind::List(elems) if elems.len() == 1 => TypeKind::Buffer(Box::new(elems[0].as_type()?)),
            ExprKind::Repeat { elem, count } => {
                TypeKind::Array { elem: Box::new(elem.as_type()?), len: count.clone() }
            }
            ExprKind::Tuple { elems, names } if names.is_empty() => {
                TypeKind::Tuple { elems: elems.iter().map(Expr::as_type).collect::<Option<_>>()?, names: Vec::new() }
            }
            ExprKind::Paren(inner) => return inner.as_type(),
            _ if self.is_const_arg() => TypeKind::Const(Box::new(self.clone())),
            _ => return None,
        };
        let kind = match kind {
            // `Self` is a keyword type
            TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 && path.segments[0].name == "Self" => {
                TypeKind::SelfType
            }
            kind => kind,
        };
        Some(Type { kind, span: self.span })
    }

    /// Whether the expression can be a value given for a const parameter (D164): a literal of an integer, `u1` or
    /// `char`, or arithmetic (`+ - * / %`, negation) of such values and names (`N + 1`).
    pub fn is_const_arg(&self) -> bool {
        match &self.kind {
            ExprKind::Lit(Lit::Int { .. } | Lit::Char(_) | Lit::Bool(_)) => true,
            ExprKind::Unary { op: UnOp::Neg, operand } => operand.is_const_operand(),
            ExprKind::Binary { op, lhs, rhs } => {
                matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
                    && lhs.is_const_operand()
                    && rhs.is_const_operand()
            }
            ExprKind::Paren(inner) => inner.is_const_arg(),
            // evaluated at compile time (D238)
            ExprKind::Call { callee, args } => {
                matches!(callee.kind, ExprKind::Path { .. }) && args.iter().all(|a| a.value.is_const_operand())
            }
            _ => false,
        }
    }

    /// An operand of a const argument: a const argument or a plain name.
    fn is_const_operand(&self) -> bool {
        matches!(&self.kind, ExprKind::Path { path, type_args } if path.segments.len() == 1 && type_args.is_empty())
            || self.is_const_arg()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Lit {
    Int { value: u64, suffix: Option<crate::passes::lexer::IntSuffix> },
    Float { value: f64, suffix: Option<crate::passes::lexer::FloatSuffix> },
    Bool(bool),
    Char(u8),
    Str(Vec<u8>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    /// `-e`
    Neg,
    /// `!e`
    Not,
    /// `~e`
    BitNot,
    /// `*e`
    Deref,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BinOp {
    Mul,
    Div,
    Rem,
    Add,
    Sub,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    And,
    Or,
    /// `a else b` (D222)
    Coalesce,
    /// `a +% b`, `a -% b`, `a *% b`: integer arithmetic modulo 2^width (D168)
    AddWrap,
    SubWrap,
    MulWrap,
    /// `a +| b`, `a -| b`: integer arithmetic clamped to the range of the type (D168)
    AddSat,
    SubSat,
}

impl BinOp {
    /// The operator as written.
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::BitAnd => "&",
            BinOp::BitXor => "^",
            BinOp::BitOr => "|",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Coalesce => "else",
            BinOp::AddWrap => "+%",
            BinOp::SubWrap => "-%",
            BinOp::MulWrap => "*%",
            BinOp::AddSat => "+|",
            BinOp::SubSat => "-|",
        }
    }

    /// Whether the operator is a wrapping or saturating one (`+%`, `+|`, ..., D168): it never panics.
    pub fn is_wrapping_or_saturating(self) -> bool {
        matches!(self, BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap | BinOp::AddSat | BinOp::SubSat)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Arg {
    pub name: Option<Ident>,
    pub value: Expr,
}

/// How the variable of a `for` loop is bound to the elements (D94).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForBinder {
    /// `for x` / `for mut x`: the variable holds each element (moved out of a consumed container, or copied)
    Value { mutable: bool },
    /// `for &x` / `for &mut x` (written at `span`): the variable links to each element
    Link { mutable: bool, span: Span },
}

/// What a `for` loop binds to each element.
#[derive(Debug, Clone, PartialEq)]
pub enum ForTarget {
    /// `x`: a variable holding (or linking to) the element
    Name(Ident),
    /// `(a, _, mut c)` (written at `span`): the element, a tuple, is unpacked into the targets as by
    /// `a, _, mut c := elem` (D153); through a link binder (`for &(a, b)`) the targets link to its elements (D145)
    Unpack { targets: Vec<UnpackTarget>, span: Span },
}

impl ForTarget {
    /// Where the target is written.
    pub fn span(&self) -> Span {
        match self {
            ForTarget::Name(name) => name.span,
            ForTarget::Unpack { span, .. } => *span,
        }
    }
}

/// The operator of a method-call expression and where it is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallOp {
    /// `->`: the receiver is moved into the called function (D101); `.`: a method gets a link to it
    pub moves: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    Lit(Lit),
    /// a (possibly qualified) name, with optional explicit type arguments `Pair[u8, bool]` (a single one, `f[u32]`, is parsed as an index; see `Expr::as_type`)
    Path { path: Path, type_args: Vec<Type> },
    This,
    /// `none`
    None,
    /// `some(e)`
    Some(Box<Expr>),
    /// `f"text{e}text{e:spec}"` (D115)
    FStr(Vec<FStrPart>),
    /// `code { .. $(e) .. }` (D239): a template, a value of type `std.meta::Code`. `content` is the text between the
    /// braces (kept as written: its syntax is checked with the holes in place, the type checker builds the value)
    Template { content: Span, holes: Vec<TemplateHole> },
    /// `[a, b, c]`
    List(Vec<Expr>),
    /// `[e; n]`
    Repeat { elem: Box<Expr>, count: Box<Expr> },
    Paren(Box<Expr>),
    /// `(a, b, ..)`: a tuple value with at least two elements (D153)
    /// `names`: the names of the elements (`(x: 1, y: 2)`), one for each or none
    Tuple { elems: Vec<Expr>, names: Vec<Ident> },
    Block(Block),
    /// `unsafe { .. }` or `unsafe e`
    Unsafe(Box<Expr>),

    Unary { op: UnOp, operand: Box<Expr> },
    /// `&e`, `&mut e`
    Link { mutable: bool, operand: Box<Expr> },
    /// `new e` — `e` is a constructor call, a list, a repetition or `[T]`
    New(Box<Expr>),
    /// `new [T]` — an empty growable array
    NewBuffer(Type),
    /// `discard e`
    Discard(Box<Expr>),
    /// `assume cond`: the condition is checked at run time (a panic if it is false) and is a fact for the static
    /// analyses afterwards (D104)
    Assume(Box<Expr>),
    /// `ensure cond` (D215): the condition must be proven statically, it is never checked at run time; it is a fact
    /// afterwards
    Ensure(Box<Expr>),
    /// `unreachable` or `unreachable("reason")` (type `never`): a site the program claims is never reached. The
    /// compiler tries to prove it; otherwise it is a runtime check (`N`) that panics with the reason
    Unreachable { reason: Option<String> },
    Binary { op: BinOp, lhs: Box<Expr>, rhs: Box<Expr> },
    /// `place = value` (`op == None`) or `place op= value`
    Assign { op: Option<BinOp>, place: Box<Expr>, value: Box<Expr> },
    /// `e as T`
    Cast { expr: Box<Expr>, ty: Type },
    /// `a..b`, `a..=b`, `..b`, `a..`
    Range { lo: Option<Box<Expr>>, hi: Option<Box<Expr>>, inclusive: bool },
    /// `elem in seq` / `elem !in seq` (`negated`): whether `seq` contains an element equal to `elem` (D129)
    In { negated: bool, elem: Box<Expr>, seq: Box<Expr> },

    Call { callee: Box<Expr>, args: Vec<Arg> },
    /// `receiver.name(args)` (a method, the receiver is linked) or `receiver->name(args)` (an associated function
    /// whose first parameter is `Self`, the receiver is moved into it; D101)
    MethodCall { receiver: Box<Expr>, op: CallOp, name: Ident, type_args: Vec<Type>, args: Vec<Arg> },
    Field { base: Box<Expr>, name: Ident },
    Index { base: Box<Expr>, index: Box<Expr> },
    /// `e?!` — unwrap an optional, panicking on `none` (D76)
    Unwrap(Box<Expr>),
    /// `call!!` — panic if the call fails
    Abort(Box<Expr>),
    /// `e!` — forward an error
    Forward(Box<Expr>),
    /// an optional chain `a?.b.c()` (D222): the expression, whose left spine holds one or more [`ExprKind::OptBind`]s,
    /// is skipped and the chain is `none` if one of them is `none`; otherwise it is the expression's value (made
    /// optional unless it is already)
    OptChain(Box<Expr>),
    /// the operand `e` of `e?.m` / `e?->m(..)` inside an [`ExprKind::OptChain`]: the payload of the optional `e`
    OptBind(Box<Expr>),
    /// `e catch [name] { .. }` or `e catch v` (D241)
    Catch { expr: Box<Expr>, handler: CatchHandler },

    If { cond: Box<Cond>, then: Block, else_: Option<Box<Expr>> },
    /// `while cond [ensure invariant] [decreases measure] { body }`; the loop invariant (D215) is proven on entry and
    /// kept by every iteration; the measure (an unsigned integer) decreases in every iteration
    While { cond: Box<Cond>, body: Block, invariant: Option<Box<Expr>>, measure: Option<Box<Expr>> },
    /// `loop [ensure invariant] [decreases measure] { body }`
    Loop { body: Block, invariant: Option<Box<Expr>>, measure: Option<Box<Expr>> },
    /// `for [mut | & | &mut] [T] x in iter [ensure invariant] { body }`, `for [& | &mut] (a, b) in iter { body }`
    For {
        binder: ForBinder,
        ty: Option<Type>,
        binding: ForTarget,
        iter: Box<Expr>,
        body: Block,
        invariant: Option<Box<Expr>>,
    },
    Match { scrutinee: Box<Expr>, arms: Vec<MatchArm> },
    /// `lock place as [mut] name {, place as [mut] name} { .. }`
    Lock { targets: Vec<LockTarget>, body: Block },
    /// `thread::spawn { .. }` (`executor: None`) or `executor.spawn { .. }` (D232): runs the block on a thread — a new
    /// one, or one of the executor (`std.thread::Serial`, `Pool`) — and yields a `Future[T]`. The call form
    /// `thread::spawn f(x)` is parsed into a block (`passes::parser::spawn`); `keyword` is the span of `spawn`.
    Spawn { executor: Option<Box<Expr>>, keyword: Span, body: Block },

    Return(Option<Box<Expr>>),
    Break { value: Option<Box<Expr>> },
    Continue,
    /// `oof::E;`, `oof::E!!;`, `oof e;`
    Oof { error: OofTarget, abort: bool },

    /// `(T a, b) => body` (`docs/language-reference/src/expr/lambdas.md`)
    Lambda { params: Vec<LambdaParam>, body: Box<Expr> },
    Typeof(Box<Expr>),
    Sizeof(Type),
}

/// A hole `$(e)` or `$name` of a template: the code `e` (a `std.meta::Code`) is spliced in at its place.
#[derive(Debug, Clone, PartialEq)]
pub struct TemplateHole {
    /// the whole hole, `$` included
    pub span: Span,
    pub expr: Expr,
}

/// The code of the template with the content `content` between its holes: one part more than holes
/// (`impl Fmt for `, ` { .. }`).
pub fn template_parts(content: Span, holes: &[TemplateHole]) -> impl Iterator<Item = Span> {
    let starts = std::iter::once(content.lo).chain(holes.iter().map(|h| h.span.hi));
    let ends = holes.iter().map(|h| h.span.lo).chain(std::iter::once(content.hi));
    starts.zip(ends).map(|(lo, hi)| Span::new(lo, hi))
}

/// A part of an f-string: text, or a hole with the expression and its format specification.
#[derive(Debug, Clone, PartialEq)]
pub enum FStrPart {
    Text(Vec<u8>),
    Hole { expr: Box<Expr>, spec: crate::utils::format_spec::FormatSpec },
}

/// One target of a `lock` block: `place as [mut | frame] binding`.
#[derive(Debug, Clone, PartialEq)]
pub struct LockTarget {
    pub place: Expr,
    pub mutable: bool,
    /// the word `frame` of `as frame binding`: the block only keeps the structure of the place, for inner locks
    /// (D-2026-12-17f)
    pub frame: Option<Span>,
    pub binding: Ident,
}

#[derive(Debug, Clone, PartialEq)]
pub enum OofTarget {
    /// `oof::E` — a variant
    Id(Path),
    /// `oof e` — rethrow an error value
    Value(Box<Expr>),
    /// `oof::V(args)` — a variant with a payload of the function's error type (D228)
    Construct { path: Path, args: Vec<Arg> },
}

/// The condition of `if` and `while`: an expression or a pattern condition `pat = expr`.
#[derive(Debug, Clone, PartialEq)]
pub enum Cond {
    Expr(Expr),
    Pattern { pat: Pat, expr: Expr },
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    pub id: NodeId,
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

// ------------------------------------------------------------------------------------------------
// PATTERNS
// ------------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Pat {
    pub id: NodeId,
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PatKind {
    /// `_`
    Wild,
    /// `x`, `mut x`; without `mut` also a variant (D116) or constant named alone, which the type checker tells apart
    Binding { is_mut: bool, name: Ident },
    /// `3`, `-3`, `'a'`, `true`
    Lit { negative: bool, lit: Lit },
    /// `1..=9`, `'a'..='z'`, `MIN..=i64::MAX`: the bounds are literals ([`PatKind::Lit`]) or constants ([`PatKind::Path`])
    Range { lo: Box<Pat>, hi: Box<Pat>, inclusive: bool },
    /// `none`
    None,
    /// `some(p)`
    Some(Box<Pat>),
    /// `E::V`, `IoErr::DENIED`, or a constant: `codes::DENIED`
    Path(Path),
    /// `E::V(p, q)`
    Variant { path: Path, fields: Vec<Pat> },
    /// `(p, q, ..)`: the elements of a tuple (D153)
    Tuple(Vec<Pat>),
    /// `p | q`
    Or(Vec<Pat>),
    /// `T name`, `T mut name`, `T _`: a type pattern, matching the values of the member `T` of an error union
    /// (D249); `binding` is a binding or `_`
    Typed { ty: Type, binding: Box<Pat> },
}
