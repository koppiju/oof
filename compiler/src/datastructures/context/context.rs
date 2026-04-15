use std::collections::HashMap;
use std::path::PathBuf;

use crate::datastructures::ir::ast::{ModuleAst, NodeId, PrimitiveDatatype};
use crate::utils::configuration::Configuration;
use crate::utils::diagnostics::Diagnostic;

// --------------------------------------------------------
// IDS
// --------------------------------------------------------

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct ModuleId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct ScopeId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct SymbolId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct TypeId(pub usize);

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
    pub fn new(mut configuration: Configuration) -> Self {
        if let Ok(source_file) = std::fs::canonicalize(&configuration.source_file) {
            configuration.source_file = source_file;
        }

        let mut ctx = Context {
            configuration,
            root_module: ModuleId(0),
            module_map: HashMap::new(),
            modules: Vec::new(),
            symbols: Vec::new(),
            scopes: Vec::new(),
            name_resolution_data: NameResolutionData::new(),
            types: Vec::new(),
            type_ids: HashMap::new(),
            type_of: HashMap::new(),
        };

        ctx.root_module = ctx.alloc_module(ctx.configuration.source_file.clone());
        ctx
    }

    pub fn get_or_alloc_module(&mut self, source_path: PathBuf) -> ModuleId {
        if let Some(module_id) = self.module_map.get(&source_path) {
            *module_id
        } else {
            self.alloc_module(source_path)
        }
    }

    pub fn alloc_module(&mut self, source_path: PathBuf) -> ModuleId {
        let module_id = ModuleId(self.modules.len());
        let root_scope_id = self.alloc_scope(module_id, None, ScopeKind::ModuleRoot);

        self.module_map.insert(source_path.clone(), module_id);
        self.modules
            .push(ModuleData::new(source_path, root_scope_id));

        module_id
    }

    pub fn alloc_scope(
        &mut self,
        owning_module: ModuleId,
        parent: Option<ScopeId>,
        kind: ScopeKind,
    ) -> ScopeId {
        let scope_id = ScopeId(self.scopes.len());
        self.scopes
            .push(ScopeData::new(owning_module, parent, kind));
        scope_id
    }

    pub fn alloc_symbol(&mut self, symbol: SymbolData) -> SymbolId {
        let symbol_id = SymbolId(self.symbols.len());
        self.symbols.push(symbol);
        symbol_id
    }

    pub fn get_or_alloc_type(&mut self, ty: Ty) -> TypeId {
        if let Some(type_id) = self.type_ids.get(&ty) {
            return *type_id;
        }

        let type_id = TypeId(self.types.len());
        self.types.push(ty.clone());
        self.type_ids.insert(ty, type_id);
        type_id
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
    Erroneous,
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
pub enum SymbolKindUnresolved {
    Variable,
    Function,
    ProductType,
}

#[derive(Debug)]
pub enum SymbolKindState {
    Unresolved(SymbolKindUnresolved),
    Resolved(SymbolKind),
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
    pub symbol_kind: SymbolKindState,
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
            symbol_kind: SymbolKindState::Resolved(SymbolKind::Variable { ty, is_mut }),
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
            symbol_kind: SymbolKindState::Resolved(SymbolKind::Function(signature)),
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
            symbol_kind: SymbolKindState::Resolved(SymbolKind::ProductType { kind, fields }),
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
