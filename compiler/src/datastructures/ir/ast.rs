use serde::Serialize;
use std::sync::atomic::{AtomicUsize, Ordering};

// --------------------------------------------------------
// NODE IDS
// --------------------------------------------------------

static NEXT_NODE_ID: AtomicUsize = AtomicUsize::new(0);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct NodeId(pub usize);

impl NodeId {
    fn fresh() -> Self {
        NodeId(NEXT_NODE_ID.fetch_add(1, Ordering::Relaxed))
    }
}

// --------------------------------------------------------
// LOCATION
// --------------------------------------------------------

#[derive(Debug, Copy, Clone, Serialize)]
pub struct Location {
    pub lo: usize,
    pub hi: usize,
}

#[derive(Debug, Clone)]
pub struct Located<T> {
    pub location: Location,
    pub node: T,
    pub node_id: NodeId,
}

impl<T> Located<T> {
    pub fn new(lo: usize, hi: usize, node: T) -> Self {
        Located {
            node,
            location: Location { lo, hi },
            node_id: NodeId::fresh(),
        }
    }
}

impl<T> Located<Box<T>> {
    pub fn new_boxed(lo: usize, hi: usize, node: T) -> Self {
        Located::new(lo, hi, Box::new(node))
    }
}

// --------------------------------------------------------
// DATATYPE
// --------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PrimitiveDatatype {
    Void,
    Bool,
    Char,
    Int,
    Float,
}

#[derive(Debug, Clone)]
pub enum CompositeDatatype {
    Array {
        element_type: LocatedDatatype,
        size: usize,
    },
    Pointer{ base: LocatedDatatype, is_mut: bool },
    Reference{ base: LocatedDatatype, is_mut: bool },
    RawPointer{ base: LocatedDatatype, is_mut: bool },
    Vector{ base: LocatedDatatype, is_mut: bool },
    Slice{ base: LocatedDatatype, is_mut: bool },
    Option(LocatedDatatype),
}

#[derive(Debug, Clone)]
pub enum Datatype {
    Primitive(Located<PrimitiveDatatype>),
    Composite(Located<CompositeDatatype>),
    Custom(Located<String>),
}

pub type LocatedDatatype = Located<Box<Datatype>>;

// --------------------------------------------------------
// DEFINITIONS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct VariableDefinition {
    pub is_pub: bool,
    pub is_mut: bool,
    pub dtype: LocatedDatatype,
    pub name: Located<String>,
    pub value: Option<Located<Box<Expression>>>,
}

#[derive(Debug, Clone)]
pub struct FunctionDefinition {
    pub is_pub: bool,
    pub is_unsafe: bool,
    pub dtype: Located<Datatype>,
    pub name: Located<String>,
    pub parameters: Vec<Located<VariableDefinition>>,
    pub return_type: Located<Datatype>,
    pub body: Option<Located<Box<Expression>>>,
}

// --------------------------------------------------------
// MODULE
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct ModuleAst {
    pub items: Vec<Located<Item>>,
}

// --------------------------------------------------------
// ITEMS
// --------------------------------------------------------

#[derive(Debug, Copy, Clone)]
pub enum ProductTypeKind {
    Struct,
    Class,
}

#[derive(Debug, Clone)]
pub enum Item {
    Use {
        is_pub: Located<bool>,
        module_path: Vec<Located<String>>,
        symbol_path: Vec<Located<String>>,
        alias: Option<Located<String>>,
    },
    ProductType {
        kind: ProductTypeKind,
        is_pub: Located<bool>,
        name: Located<String>,
        fields: Vec<Located<VariableDefinition>>,
    },
    GlobalVariable(Located<VariableDefinition>),
    GlobalFunction(Located<FunctionDefinition>),
    Extern(Vec<Located<FunctionDefinition>>),
}

pub type LocatedItem = Located<Box<Item>>;

// --------------------------------------------------------
// EXPRESSIONS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Conditional {
    pub condition: LocatedExpression,
    pub expression: LocatedExpression,
}

#[derive(Debug, Clone)]
pub enum Literal {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    String(String),
}

#[derive(Debug, Clone)]
pub enum Expression {
    Literal(Literal),
    Identifier(String),
    Unsafe(LocatedExpression),
    List(Vec<LocatedExpression>),
    ListInitializer {
        init_elem: LocatedExpression,
        n_elements: usize,
    },
    Block(Vec<LocatedExpression>, bool),
    Unary {
        operator: LocatedOperator,
        operand: LocatedExpression,
    },
    Binary {
        left: LocatedExpression,
        operator: LocatedOperator,
        right: LocatedExpression,
    },
    // Let(VariableDefinition),
    LocalVariable(VariableDefinition),
    Conditional {
        conditional_branches: Vec<Located<Conditional>>,
        else_branch: Option<LocatedExpression>,
    },
    Loop {
        condition: LocatedExpression,
        body: LocatedExpression,
    },
    Return(Option<LocatedExpression>),
}

pub type LocatedExpression = Located<Box<Expression>>;

// --------------------------------------------------------
// OPERATORS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub enum Operator {
    NamespaceResolution,

    Call(Vec<LocatedExpression>),
    Subscript(LocatedExpression),
    MemberAccess(Located<String>),

    Deref,
    AddressOf,
    MutableBorrow,
    MutablePointerType,
    RawPointerType,
    OptionalType,
    UnaryMinus,
    LogicalNot,

    New,

    Multiply,
    Divide,

    Add,
    Subtract,

    GreaterThan,
    LessThan,
    GreaterThanOrEqual,
    LessThanOrEqual,

    Equal,
    NotEqual,

    LogicalAnd,
    LogicalOr,

    Assignment,
}

pub type LocatedOperator = Located<Operator>;
