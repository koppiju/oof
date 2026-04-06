use std::collections::HashMap;
use std::path::PathBuf;

use crate::utils::configuration::Configuration;
use crate::datastructures::ir::ast::{ ModuleAst, PrimitiveDatatype };
use crate::utils::diagnostics::Diagnostic;

// --------------------------------------------------------
// IDS
// --------------------------------------------------------

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct NodeId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct ModuleId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct ScopeId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct SymbolId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct TypeId(pub u32);

pub struct IdGenerator {
    next_node_id: u32,
    next_module_id: u32,
    next_scope_id: u32,
    next_symbol_id: u32,
    next_type_id: u32,
}

// --------------------------------------------------------
// SEMANTIC TYPES
// --------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Ty {
    Primitive(PrimitiveDatatype),
    Pointer(Box<Ty>),
    Reference(Box<Ty>),
    RawPointer(Box<Ty>),
    Vector(Box<Ty>),
    Slice(Box<Ty>),
    Option(Box<Ty>),
    Array(Box<Ty>, usize),
    ProductType(SymbolId),
    Error,
}

// --------------------------------------------------------
// CONTEXT
// --------------------------------------------------------

pub struct Context {
    pub config: Configuration,
    pub id_generator: IdGenerator,

    pub root_module: ModuleId,
    pub module_map: HashMap<PathBuf, ModuleId>,
    pub modules: Vec<ModuleData>,

    pub symbols: Vec<SymbolData>,
    pub scopes: Vec<ScopeData>,
    pub name_resolution_data: NameResolutionData,

    pub types: Vec<Ty>,
    pub type_ids: HashMap<Ty, TypeId>,
    pub type_of: HashMap<NodeId, TypeId>,
}

// --------------------------------------------------------
// DATA
// --------------------------------------------------------

pub struct ModuleData {
    pub source_path: PathBuf,
    pub root_scope: ScopeId,
    pub module_bindings: HashMap<String, ModuleId>,
    pub diagnostics: Vec<Diagnostic>,
    pub ast: Option<ModuleAst>,
}

// --------------------------------------------------------

pub enum ScopeKind { ModuleRoot, Function, Block }
pub struct ScopeData {
    pub owning_module: ModuleId,
    pub parent: Option<ScopeId>,
    pub kind: ScopeKind,
    pub symbol_bindings: HashMap<String, SymbolId>,
}

// --------------------------------------------------------

pub struct FunctionSignature {
    pub parameters: Vec<TypeId>,
    pub return_type: TypeId,
    pub is_unsafe: bool,
}

pub struct FieldData {
    pub name: String,
    pub dtype: TypeId,
    pub is_pub: bool,
}

pub enum ProductTypeKind { Struct, Class }
pub enum SymbolKind {
    Variable{ ty: TypeId, is_mut: bool, },
    Function( FunctionSignature ),
    ProductType{ kind: ProductTypeKind, fields: Vec<FieldData> }
}

pub enum SymbolOrigin {
    Ast(NodeId),
    Builtin,
    Synthesized,
}

pub struct SymbolData {
    pub name: String,
    pub owning_module: ModuleId,
    pub owning_scope: ScopeId,
    pub origin: SymbolOrigin,
    pub is_pub: bool,
    pub symbol_kind: SymbolKind,
}

// --------------------------------------------------------

pub enum Binding {
    Symbol(SymbolId),
    Module(ModuleId),
}

pub struct NameResolutionData {
    pub binding_of_use: HashMap<NodeId, Binding>,
    pub declared_symbol_of: HashMap<NodeId, SymbolId>,
    pub scope_of_node: HashMap<NodeId, ScopeId>,
}