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

// --------------------------------------------------------
// STATEMENTS
// --------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Conditional {
    pub condition: Located<Expression>,
    pub expression: Located<Expression>,
}

#[derive(Debug, Clone)]
pub enum Statement {
    LocalVariable ( Located<VariableDefinition> ),
    Conditional {
        conditional_branches: Vec<Located<Conditional>>,
        else_branch: Option<Located<Expression>>,
    },
    Loop {
        condition: Located<Expression>,
        body: Located<Expression>,
    },
    Return ( Option<Located<Expression>> ),
    Expression ( Located<Expression> ),
}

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
pub enum Operator {
    NamespaceResolution,

    Call( Vec<Located<Expression>> ),
    Subscript( Located<Expression> ),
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

#[derive(Debug, Clone)]
pub enum Expression {
    Literal ( Located<Literal> ),
    Identifier ( Located<String> ),
    Unsafe ( Located<Box<Expression>> ),
    List ( Vec<Located<Box<Expression>>> ),
    Block ( Vec<Located<Box<Statement>>> ),
    Unary {
        operator: Located<Box<Operator>>,
        operand: Located<Box<Expression>>,
    },
    Binary {
        left: Located<Box<Expression>>, 
        operator: Located<Box<Operator>>, 
        right: Located<Box<Expression>>
    },
    Let ( Located<VariableDefinition> ),
}