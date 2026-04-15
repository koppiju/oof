use std::collections::HashMap;
use std::path::PathBuf;

use crate::datastructures::ir::ast::{ModuleAst, PrimitiveDatatype};
use crate::utils::configuration::Configuration;
use crate::utils::diagnostics::Diagnostic;

// --------------------------------------------------------
// IDS
// --------------------------------------------------------

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct NodeId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct ModuleId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct ScopeId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct SymbolId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct TypeId(pub usize);

#[derive(Debug)]
pub struct IdGenerator {
    next_node_id: usize,
    next_module_id: usize,
    next_scope_id: usize,
    next_symbol_id: usize,
    next_type_id: usize,
}

impl IdGenerator {
    pub fn new() -> Self {
        IdGenerator {
            next_node_id: 0,
            next_module_id: 0,
            next_scope_id: 0,
            next_symbol_id: 0,
            next_type_id: 0,
        }
    }

    pub fn next_node_id(&mut self) -> NodeId {
        let id = self.next_node_id;
        self.next_node_id += 1;
        NodeId(id)
    }

    pub fn next_module_id(&mut self) -> ModuleId {
        let id = self.next_module_id;
        self.next_module_id += 1;
        ModuleId(id)
    }

    pub fn next_scope_id(&mut self) -> ScopeId {
        let id = self.next_scope_id;
        self.next_scope_id += 1;
        ScopeId(id)
    }

    pub fn next_symbol_id(&mut self) -> SymbolId {
        let id = self.next_symbol_id;
        self.next_symbol_id += 1;
        SymbolId(id)
    }

    pub fn next_type_id(&mut self) -> TypeId {
        let id = self.next_type_id;
        self.next_type_id += 1;
        TypeId(id)
    }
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

#[derive(Debug)]
pub struct Context {
    pub configuration: Configuration,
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

impl Context {
    pub fn new(configuration: Configuration) -> Self {
        let mut id_generator = IdGenerator::new();
        let root_module_id = id_generator.next_module_id();
        let root_scope_id = id_generator.next_scope_id();

        let mut module_map = HashMap::new();
        module_map.insert(configuration.source_file.clone(), root_module_id);

        let root_module_data = ModuleData::new(configuration.source_file.clone(), root_scope_id);
        let root_scope_data = ScopeData::new(root_module_id, None, ScopeKind::ModuleRoot);

        Context {
            configuration,
            id_generator,
            root_module: root_module_id,
            module_map,
            modules: vec![root_module_data],
            symbols: Vec::new(),
            scopes: vec![root_scope_data],
            name_resolution_data: NameResolutionData::new(),
            types: Vec::new(),
            type_ids: HashMap::new(),
            type_of: HashMap::new(),
        }
    }
}
// --------------------------------------------------------
// DATA
// --------------------------------------------------------

// NOTE: this is a temporary placeholder until cdf is defined.
#[derive(Debug, Clone)]
pub struct ModuleCfg {}

#[derive(Debug, Clone)]
pub enum ModuleState {
    InResolution,
    Error,
    Parsed(ModuleAst),
    Resolved(ModuleAst, ModuleCfg),
}

#[derive(Debug, Clone)]
pub struct ModuleData {
    pub source_path: PathBuf,
    pub root_scope: ScopeId,
    pub module_bindings: HashMap<String, ModuleId>,
    pub diagnostics: Vec<Diagnostic>,
    pub state: ModuleState,
}

impl ModuleData {
    pub fn new(source_path: PathBuf, root_scope: ScopeId) -> Self {
        ModuleData {
            source_path,
            root_scope,
            module_bindings: HashMap::new(),
            diagnostics: Vec::new(),
            state: ModuleState::InResolution,
        }
    }
}

// --------------------------------------------------------

#[derive(Debug)]
pub enum ScopeKind {
    ModuleRoot,
    Function,
    Block,
}
#[derive(Debug)]
pub struct ScopeData {
    pub owning_module: ModuleId,
    pub parent: Option<ScopeId>,
    pub kind: ScopeKind,
    pub symbol_bindings: HashMap<String, SymbolId>,
}

impl ScopeData {
    pub fn new(owning_module: ModuleId, parent: Option<ScopeId>, kind: ScopeKind) -> Self {
        ScopeData {
            owning_module,
            parent,
            kind,
            symbol_bindings: HashMap::new(),
        }
    }
}

// --------------------------------------------------------

#[derive(Debug)]
pub struct FunctionSignature {
    pub parameters: Vec<TypeId>,
    pub return_type: TypeId,
    pub is_unsafe: bool,
}

impl FunctionSignature {
    pub fn new(parameters: Vec<TypeId>, return_type: TypeId, is_unsafe: bool) -> Self {
        FunctionSignature {
            parameters,
            return_type,
            is_unsafe,
        }
    }
}

#[derive(Debug)]
pub struct FieldData {
    pub name: String,
    pub dtype: TypeId,
    pub is_pub: bool,
}

impl FieldData {
    pub fn new(name: String, dtype: TypeId, is_pub: bool) -> Self {
        FieldData {
            name,
            dtype,
            is_pub,
        }
    }
}

#[derive(Debug)]
pub enum ProductTypeKind {
    Struct,
    Class,
}
#[derive(Debug)]
pub enum SymbolKind {
    Variable {
        ty: TypeId,
        is_mut: bool,
    },
    Function(FunctionSignature),
    ProductType {
        kind: ProductTypeKind,
        fields: Vec<FieldData>,
    },
}

#[derive(Debug)]
pub enum SymbolOrigin {
    Ast(NodeId),
    Builtin,
    Synthesized,
}

#[derive(Debug)]
pub struct SymbolData {
    pub name: String,
    pub owning_module: ModuleId,
    pub owning_scope: ScopeId,
    pub origin: SymbolOrigin,
    pub is_pub: bool,
    pub symbol_kind: SymbolKind,
}

impl SymbolData {
    pub fn new_variable(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        ty: TypeId,
        is_mut: bool,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKind::Variable { ty, is_mut },
        }
    }

    pub fn new_function(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        signature: FunctionSignature,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKind::Function(signature),
        }
    }

    pub fn new_product_type(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        kind: ProductTypeKind,
        fields: Vec<FieldData>,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKind::ProductType { kind, fields },
        }
    }
}

// --------------------------------------------------------

#[derive(Debug)]
pub enum Binding {
    Symbol(SymbolId),
    Module(ModuleId),
}

#[derive(Debug)]
pub struct NameResolutionData {
    pub binding_of_use: HashMap<NodeId, Binding>,
    pub declared_symbol_of: HashMap<NodeId, SymbolId>,
    pub scope_of_node: HashMap<NodeId, ScopeId>,
}

impl NameResolutionData {
    pub fn new() -> Self {
        NameResolutionData {
            binding_of_use: HashMap::new(),
            declared_symbol_of: HashMap::new(),
            scope_of_node: HashMap::new(),
        }
    }
}
