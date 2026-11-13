use std::collections::HashMap;
use std::path::PathBuf;

use crate::datastructures::ir::legacy::ast::{
    LocatedExpression, Location, ModuleAst, NodeId, PrimitiveDatatype, ProductTypeKind,
};

use crate::datastructures::ir::legacy::oir::ModuleOir;
use crate::datastructures::ir::legacy::oir::place_tree::place::PlacePath;
use crate::utils::configuration::Configuration;
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind};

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
    Pointer{ base: Box<Ty>, is_mut: bool },
    Reference{ base: Box<Ty>, is_mut: bool },
    RawPointer{ base: Box<Ty>, is_mut: bool },
    Vector{ base: Box<Ty>, is_mut: bool },
    Slice{ base: Box<Ty>, is_mut: bool },
    Option(Box<Ty>),
    Array(Box<Ty>, usize),
    ProductType(SymbolId),
    Function(FunctionSignature),
    Error,
    EmptySet,
}

impl Ty {
    pub fn fmt(&self, ctx: &Context) -> String {
        match self {
            Ty::Primitive(PrimitiveDatatype::Void) => String::from("void"),
            Ty::Primitive(PrimitiveDatatype::Bool) => String::from("bool"),
            Ty::Primitive(PrimitiveDatatype::Char) => String::from("char"),
            Ty::Primitive(PrimitiveDatatype::Int) => String::from("int"),
            Ty::Primitive(PrimitiveDatatype::Float) => String::from("float"),
            Ty::Pointer{ base, is_mut} => format!("*{}{}", if *is_mut { "mut " } else { "" } ,base.fmt(ctx)),
            Ty::Reference{ base, is_mut} => format!("&{}{}", if *is_mut { "mut " } else { "" } ,base.fmt(ctx)),
            Ty::RawPointer{ base, is_mut} => format!("#{}{}", if *is_mut { "mut " } else { "" } ,base.fmt(ctx)),
            Ty::Vector{ base, is_mut} => format!("*{}[{}]", if *is_mut { "mut " } else { "" } ,base.fmt(ctx)),
            Ty::Slice{ base, is_mut} => format!("&{}[{}]", if *is_mut { "mut " } else { "" } ,base.fmt(ctx)),
            Ty::Option(t) => format!("?{}", t.fmt(ctx)),
            Ty::Array(t, size) => format!("[{}; {}]", t.fmt(ctx), size),
            Ty::ProductType(t) => ctx.symbols[t.0].name.clone(),
            Ty::Function(t) => {
                let ret_ty = format!("fn[{}", ctx.types[t.return_type.0].fmt(ctx));
                let mut fmt = format!("{} (", ret_ty);

                if t.parameters.len() > 0 {
                    for i in 0..t.parameters.len() - 1 {
                        let param_ty = ctx.types[t.parameters[i].0].fmt(ctx);
                        fmt = format!("{} {},", fmt, param_ty);
                    }

                    let param_ty = ctx.types[t.parameters[t.parameters.len() - 1].0].fmt(ctx);
                    fmt = format!("{} {} )]", fmt, param_ty);
                } else {
                    fmt = format!("{} )]", fmt);
                }

                return fmt;
            }
            Ty::Error => String::from("TypeError"),
            Ty::EmptySet => String::from("[]"),
        }
    }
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
    pub constructor_symbols: HashMap<SymbolId, SymbolId>,
    pub scope_map: HashMap<NodeId, ScopeId>,
    pub scopes: Vec<ScopeData>,
    pub name_resolution_data: NameResolutionData,

    pub types: Vec<Ty>,
    pub type_ids: HashMap<Ty, TypeId>,
    pub type_of: HashMap<NodeId, TypeId>,
    pub autoderef_operands: HashMap<NodeId, LocatedExpression>,

    pub place_path_of: HashMap<NodeId, PlacePath>,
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
            constructor_symbols: HashMap::new(),
            scope_map: HashMap::new(),
            scopes: Vec::new(),
            name_resolution_data: NameResolutionData::new(),
            types: Vec::new(),
            type_ids: HashMap::new(),
            type_of: HashMap::new(),
            autoderef_operands: HashMap::new(),
            place_path_of: HashMap::new(),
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

    pub fn declare_symbol(&mut self, symbol: SymbolData) -> Result<SymbolId, SymbolId> {
        let owning_scope = symbol.owning_scope;
        let name = symbol.name.clone();

        if let Some(existing_symbol) = self.scopes[owning_scope.0].symbol_bindings.get(&name) {
            return Err(*existing_symbol);
        }

        let symbol_id = SymbolId(self.symbols.len());
        if let SymbolOrigin::Ast(node_id) = &symbol.origin {
            self.name_resolution_data
                .declared_symbol_of
                .insert(*node_id, symbol_id);
        }

        self.scopes[owning_scope.0]
            .symbol_bindings
            .insert(name, symbol_id);
        
        self.symbols.push(symbol);

        Ok(symbol_id)
    }

    pub fn lookup_symbol_in_scope(&self, scope_id: ScopeId, name: &str) -> Option<SymbolId> {
        let symbol_id = self.scopes[scope_id.0].symbol_bindings.get(name).copied()?;

        match self.symbols[symbol_id.0].symbol_kind {
            SymbolKindState::Predeclared(PredeclaredSymbolKind::Alias) => None,
            _ => Some(symbol_id),
        }
    }

    pub fn lookup_symbol_visible_from_scope(
        &self,
        mut scope_id: ScopeId,
        name: &str,
    ) -> Option<SymbolId> {
        loop {
            if let Some(symbol_id) = self.lookup_symbol_in_scope(scope_id, name) {
                return Some(symbol_id);
            }

            scope_id = self.scopes[scope_id.0].parent?;
        }
    }
    
    pub fn is_initializer(&self, callee: &LocatedExpression) -> bool {
        let Some(Binding::Symbol(symbol_id)) =
            self.name_resolution_data.node_bindings.get(&callee.node_id)
        else {
            return false;
        };

        let symbol = &self.symbols[symbol_id.0];
        match &symbol.symbol_kind {
            SymbolKindState::Declared(SymbolKind::ProductType { .. }) => true,
            SymbolKindState::Declared(SymbolKind::Function(_)) => {
                matches!(symbol.name.as_str(), "bool" | "char" | "int" | "float")
            }
            _ => false,
        }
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

    pub fn get_type(&self, ty: Ty) -> Option<TypeId> {
        if let Some(type_id) = self.type_ids.get(&ty) {
            return Some(*type_id);
        }

        return None;
    }

    pub fn count_errors(&self) -> usize {
        let mut n_errors = 0;

        for m in &self.modules {
            for diagnostic in &m.diagnostics {
                if let DiagnosticKind::Error(_) = &diagnostic.kind {
                    n_errors += 1;
                }
            }
        }

        return n_errors;
    }

    pub fn collect_errors(&self) -> Vec<Diagnostic> {
        let mut diagnostics = vec![];

        for m in &self.modules {
            for diagnostic in &m.diagnostics {
                match &diagnostic.kind {
                    DiagnosticKind::Error(_) => {
                        diagnostics.push(diagnostic.clone());
                    }
                    _ => (),
                }
            }
        }

        diagnostics
    }

    pub fn collect_warnings_and_errors(&self) -> Vec<Diagnostic> {
        // currently no INFO, only warnings and errors.
        // therefore collect_diagnostics == collect_warnings_and_errors
        self.collect_diagnostics()
    }

    pub fn collect_diagnostics(&self) -> Vec<Diagnostic> {
        let mut diagnostics = vec![];

        for m in &self.modules {
            diagnostics.extend(m.diagnostics.clone());
        }

        diagnostics
    }
}
// --------------------------------------------------------
// DATA
// --------------------------------------------------------

#[derive(Debug)]
pub enum DeclareSymbolError {
    DuplicateSymbol { existing_symbol: SymbolId },
}

// NOTE: this is a temporary placeholder until cfg is defined.
#[derive(Debug, Clone)]
pub struct ModuleCfg {}

#[derive(Debug, Clone)]
pub enum ModuleState {
    InResolution,
    Erroneous,
    Parsed(ModuleAst),
    AstAndOir(ModuleAst, ModuleOir),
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
    Function(SymbolId),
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

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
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

#[derive(Debug, Clone)]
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

#[derive(Debug, Clone)]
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
    Alias(Binding),
}

#[derive(Debug, Clone)]
pub enum PredeclaredSymbolKind {
    Variable,
    Function,
    ProductType(ProductTypeKind),
    Alias,
}

#[derive(Debug, Clone)]
pub enum SymbolKindState {
    Predeclared(PredeclaredSymbolKind),
    Declared(SymbolKind),
}

#[derive(Debug, Clone)]
pub enum SymbolOrigin {
    Ast(NodeId),
    Builtin,
    Synthesized,
}

#[derive(Debug, Clone)]
pub struct SymbolData {
    pub name: String,
    pub owning_module: ModuleId,
    pub owning_scope: ScopeId,
    pub origin: SymbolOrigin,
    pub is_pub: bool,
    pub symbol_kind: SymbolKindState,
    pub location: Location,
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
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Declared(SymbolKind::Variable { ty, is_mut }),
            location,
        }
    }

    pub fn new_predeclaration_variable(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Predeclared(PredeclaredSymbolKind::Variable),
            location,
        }
    }

    pub fn new_function(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        signature: FunctionSignature,
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Declared(SymbolKind::Function(signature)),
            location,
        }
    }

    pub fn new_predeclaration_function(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Predeclared(PredeclaredSymbolKind::Function),
            location,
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
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Declared(SymbolKind::ProductType { kind, fields }),
            location,
        }
    }

    pub fn new_predeclaration_product_type(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        kind: ProductTypeKind,
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Predeclared(PredeclaredSymbolKind::ProductType(kind)),
            location,
        }
    }

    pub fn new_predeclared_alias(
        name: String,
        owning_module: ModuleId,
        owning_scope: ScopeId,
        origin: SymbolOrigin,
        is_pub: bool,
        location: Location,
    ) -> Self {
        SymbolData {
            name,
            owning_module,
            owning_scope,
            origin,
            is_pub,
            symbol_kind: SymbolKindState::Predeclared(PredeclaredSymbolKind::Alias),
            location,
        }
    }
}

// --------------------------------------------------------

#[derive(Debug, Clone)]
pub enum Binding {
    Symbol(SymbolId),
    Module(ModuleId),
}

#[derive(Debug)]
pub struct NameResolutionData {
    pub node_bindings: HashMap<NodeId, Binding>,
    pub declared_symbol_of: HashMap<NodeId, SymbolId>,
}

impl NameResolutionData {
    pub fn new() -> Self {
        NameResolutionData {
            node_bindings: HashMap::new(),
            declared_symbol_of: HashMap::new(),
        }
    }
}

// --------------------------------------------------------
