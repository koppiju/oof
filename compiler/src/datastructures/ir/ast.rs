use std::path::PathBuf;

// --------------------------------------------------------
// LOCATION
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Location {
    pub lo: usize,
    pub hi: usize,
}

#[derive(Debug, Clone)]
pub struct Located<T> {
    pub location: Location,
    pub node: T,
}

// --------------------------------------------------------
// DATATYPE
// --------------------------------------------------------

#[derive(Debug, Clone)]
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
        element_type: Box<Located<Datatype>>,
        size: usize,
    },
    Pointer ( Located<Box<Datatype>> ),
    Reference ( Located<Box<Datatype>> ),
    RawPointer ( Located<Box<Datatype>> ),
    Vector ( Box<Located<Datatype>> ),
    Slice ( Box<Located<Datatype>> ),
    Option ( Box<Located<Datatype>> )
}

#[derive(Debug, Clone)]
pub enum Datatype {
    Primitive ( Located<PrimitiveDatatype> ),
    Composite ( Located<CompositeDatatype> ),
    Custom ( Located<String> ),
}

// --------------------------------------------------------
// DEFINITIONS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct VariableDefinition {
    is_pub: bool,
    dtype: Located<Datatype>,
    name: Located<String>,
    value: Option<Located<Box<Expression>>>,
}

#[derive(Debug, Clone)]
pub struct FunctionDefinition {
    is_pub: bool,
    is_unsafe: bool,
    dtype: Located<Datatype>,
    name: Located<String>,
    parameters: Vec<Located<VariableDefinition>>,
    return_type: Located<Datatype>,
    body: Located<Box<Expression>>,
}

// --------------------------------------------------------
// MODULE
// --------------------------------------------------------

pub struct Module {
    pub items: Vec<Located<Item>>,
    pub source_path: PathBuf
}

// --------------------------------------------------------
// ITEMS
// --------------------------------------------------------

#[derive(Debug, Clone)]
enum ProductTypeKind {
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
    GlobalVariable ( Located<VariableDefinition> ),
    GlobalFunction ( Located<FunctionDefinition> ),
    Extern ( Vec<Located<FunctionDefinition>> ),
}

pub type LocatedItem = Located<Box<Item>>;

// --------------------------------------------------------
// STATEMENTS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Conditional {
    pub condition: LocatedExpression,
    pub expression: LocatedExpression,
}

#[derive(Debug, Clone)]
pub enum Statement {
    LocalVariable ( VariableDefinition ),
    Conditional {
        conditional_branches: Vec<Located<Conditional>>,
        else_branch: Option<LocatedExpression>,
    },
    Loop {
        condition: LocatedExpression,
        body: LocatedExpression,
    },
    Return ( Option<LocatedExpression> ),
    Expression ( LocatedExpression ),
}

pub type LocatedStatement = Located<Box<Statement>>;

// --------------------------------------------------------
// EXPRESSIONS
// --------------------------------------------------------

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
    Literal ( Literal ),
    Identifier ( String ),
    Unsafe ( LocatedExpression ),
    List ( Vec<LocatedExpression> ),
    ListInitializer {
        init_elem: LocatedExpression,
        n_elements: usize,
    },
    Block ( Vec<LocatedStatement> ),
    Unary {
        operator: LocatedOperator,
        operand: LocatedExpression,
    },
    Binary {
        left: LocatedExpression, 
        operator: LocatedOperator, 
        right: LocatedExpression
    },
    Let ( VariableDefinition ),
}

pub type LocatedExpression = Located<Box<Expression>>;

impl LocatedExpression {
    pub fn new(lo: usize, hi: usize, node: Expression) -> Self {
        Located { node: Box::new(node), location: Location { lo, hi } }
    }
}

// --------------------------------------------------------
// OPERATORS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub enum Operator {
    NamespaceResolution,

    Call( Vec<LocatedExpression> ),
    Subscript( LocatedExpression ),
    MemberAccess,

    Deref,
    AddressOf,
    UnaryMinus,
    LogicalNot,

    New,

    Multiply,
    Divide,

    ADD,
    SUBTRACT,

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

impl LocatedOperator {
    pub fn new(lo: usize, hi: usize, operator: Operator) -> Self {
        Located { node: operator, location: Location { lo, hi } }
    }
}
