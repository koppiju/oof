use super::lookup_binding_segment;
use crate::datastructures::context::{
    Binding, Context, FunctionSignature, ModuleId, PredeclaredSymbolKind, SymbolId, SymbolKind, SymbolKindState, Ty,
};
use crate::datastructures::ir::legacy::ast::{CompositeDatatype, Datatype, FunctionDefinition, LocatedDatatype, Location, VariableDefinition};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind, WarningKind, ResolverError};
use crate::datastructures::ir::legacy::ast;
use crate::datastructures::ir::legacy::ast::{ Located, PrimitiveDatatype };
use crate::datastructures::context;
use crate::utils::out;


pub fn syntactic_type_to_semantic_type(
    dtype: &LocatedDatatype,
    ctx: &mut Context,
    current_module: ModuleId,
) -> Ty {
    let ty = match &*dtype.node {
        Datatype::Primitive(primitive) => Ty::Primitive(primitive.node.clone()),
        Datatype::Composite(composite) => match &composite.node {
            CompositeDatatype::Array { element_type, size } => {
                let ty = syntactic_type_to_semantic_type(
                    &element_type,
                    ctx,
                    current_module,
                );
                
                if *size == 0 {
                    let tys = ty.fmt(ctx);
                    let mod_path = ctx.modules[current_module.0].source_path.clone();
                    ctx.modules[current_module.0].diagnostics.push(Diagnostic {
                        msg: format!(
                            "zero sized array type '[{}; 0]' is equivalent to 'void'. use 'void' explicitly if that is the intended type",
                            tys,
                        ),
                        loc: dtype.location,
                        mod_path,
                        kind: DiagnosticKind::Warning(WarningKind::ZeroSizedArrayIsEquivalentToVoid),
                    });

                    Ty::Primitive(PrimitiveDatatype::Void)
                }
                else {
                    Ty::Array(Box::new(ty), *size)
                }
            },
            CompositeDatatype::Pointer{base, is_mut} => Ty::Pointer{
                base: Box::new(
                    syntactic_type_to_semantic_type(&base, ctx, current_module),
                ),
                is_mut: *is_mut
            },
            CompositeDatatype::Reference{base, is_mut} => Ty::Reference{
                base: Box::new(
                    syntactic_type_to_semantic_type(&base, ctx, current_module),
                ),
                is_mut: *is_mut
            },
            CompositeDatatype::RawPointer{base, is_mut} => Ty::RawPointer{
                base: Box::new(
                    syntactic_type_to_semantic_type(&base, ctx, current_module),
                ),
                is_mut: *is_mut
            },
            CompositeDatatype::Vector{base, is_mut} => Ty::Vector{
                base: Box::new(
                    syntactic_type_to_semantic_type(&base, ctx, current_module),
                ),
                is_mut: *is_mut
            },
            CompositeDatatype::Slice{base, is_mut} => Ty::Slice{
                base: Box::new(
                    syntactic_type_to_semantic_type(&base, ctx, current_module),
                ),
                is_mut: *is_mut
            },
            CompositeDatatype::Option(sub_type) => Ty::Option(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),
        },
        Datatype::Custom(identifier) => {
            match resolve_custom_type_symbol(
                &identifier.node,
                identifier.location,
                ctx,
                current_module,
            ) {
                Some(symbol_id) => Ty::ProductType(symbol_id),
                None => Ty::Error,
            }
        }
    };

    let ty_id = ctx.get_or_alloc_type(ty.clone());
    ctx.type_of.insert(dtype.node_id, ty_id);

    ty
}

fn resolve_custom_type_symbol(
    type_name: &str,
    location: Location,
    ctx: &mut Context,
    current_module: ModuleId,
) -> Option<SymbolId> {
    let mut segments = type_name.split("::");
    let first_segment = segments.next().expect("custom type names are never empty");

    let root_scope = ctx.modules[current_module.0].root_scope;
    let mut binding = if let Some(symbol_id) = ctx.lookup_symbol_in_scope(root_scope, first_segment)
    {
        Binding::Symbol(symbol_id)
    } else if let Some(module_id) = ctx.modules[current_module.0]
        .module_bindings
        .get(first_segment)
        .copied()
    {
        Binding::Module(module_id)
    } else {
        let mod_path = ctx.modules[current_module.0].source_path.clone();
        ctx.modules[current_module.0].diagnostics.push(Diagnostic {
            msg: format!("Use of undefined type '{}'", type_name),
            loc: location,
            mod_path,
            kind: DiagnosticKind::Error(ErrorKind::ResolverError(ResolverError::UndefinedType(
                type_name.to_string(),
            ))),
        });

        return None;
    };

    for segment in segments {
        match lookup_binding_segment(ctx, current_module, binding, segment, location) {
            Ok(next_binding) => binding = next_binding,
            Err(diagnostic) => {
                ctx.modules[current_module.0].diagnostics.push(diagnostic);
                return None;
            }
        }
    }

    canonical_product_type_symbol(binding, type_name, location, ctx, current_module)
}

fn canonical_product_type_symbol(
    mut binding: Binding,
    type_name: &str,
    location: Location,
    ctx: &mut Context,
    current_module: ModuleId,
) -> Option<SymbolId> {
    loop {
        let symbol_id = match binding {
            Binding::Symbol(symbol_id) => symbol_id,
            Binding::Module(_) => {
                let mod_path = ctx.modules[current_module.0].source_path.clone();
                ctx.modules[current_module.0].diagnostics.push(Diagnostic {
                    msg: format!("'{}' does not refer to a type", type_name),
                    loc: location,
                    mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                        ResolverError::SymbolIsNotAType(type_name.to_string()),
                    )),
                });
                return None;
            }
        };

        match &ctx.symbols[symbol_id.0].symbol_kind {
            SymbolKindState::Declared(SymbolKind::ProductType { .. })
            | SymbolKindState::Predeclared(PredeclaredSymbolKind::ProductType(_)) => {
                return Some(symbol_id);
            }
            SymbolKindState::Declared(SymbolKind::Alias(next_binding)) => {
                binding = next_binding.clone();
            }
            SymbolKindState::Declared(SymbolKind::Variable { .. })
            | SymbolKindState::Declared(SymbolKind::Function(_))
            | SymbolKindState::Predeclared(PredeclaredSymbolKind::Variable)
            | SymbolKindState::Predeclared(PredeclaredSymbolKind::Function)
            | SymbolKindState::Predeclared(PredeclaredSymbolKind::Alias) => {
                let mod_path = ctx.modules[current_module.0].source_path.clone();
                ctx.modules[current_module.0].diagnostics.push(Diagnostic {
                    msg: format!("'{}' does not refer to a type", type_name),
                    loc: location,
                    mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                        ResolverError::SymbolIsNotAType(type_name.to_string()),
                    )),
                });
                return None;
            }
        }
    }
}


/**
 * Adds 
 *  - int(int i) -> int
 *  - char(char c) -> char
 *  - bool(bool b) -> bool
 *  - float(float f) -> float
 */
pub fn add_constructors_for_primitive_types(ctx: &mut Context) {
    for (name, primitive) in [
        ("bool", PrimitiveDatatype::Bool),
        ("char", PrimitiveDatatype::Char),
        ("int", PrimitiveDatatype::Int),
        ("float", PrimitiveDatatype::Float),
    ] {
        add_primitive_identity_constructor(ctx, name, primitive);
    }
}

fn add_primitive_identity_constructor(
    ctx: &mut Context,
    name: &str,
    primitive: PrimitiveDatatype,
) {
    let semantic_type = ctx.get_type(Ty::Primitive(primitive.clone())).unwrap();
    for module_id in 0..ctx.modules.len() {
        let syntactic_type = Located::new(
            0,
            0,
            ast::Datatype::Primitive(Located::new(0, 0, primitive.clone())),
        );

        let parameter_type = Located::new_boxed(
            0,
            0,
            ast::Datatype::Primitive(Located::new(0, 0, primitive.clone())),
        );

        let function = ast::FunctionDefinition {
            is_pub: true,
            is_unsafe: false,
            dtype: syntactic_type.clone(),
            name: Located::new(0, 0, name.into()),
            parameters: vec![Located::new(0, 0, ast::VariableDefinition {
                is_pub: false,
                is_mut: false,
                dtype: parameter_type,
                name: Located::new(0, 0, "value".into()),
                value: None,
            })],
            return_type: syntactic_type,
            body: None,
        };

        let item = ast::Item::GlobalFunction(Located::new(0, 0, function));
        let module = &mut ctx.modules[module_id];
        let root_scope = module.root_scope;
        if let context::ModuleState::Parsed(ast) = &mut module.state {
            ast.items.push(Located::new(0, 0, item));
        } else {
            panic!("wrong state!");
        }

        let symbol = context::SymbolData {
            name: name.into(),
            owning_module: ModuleId(module_id),
            owning_scope: root_scope,
            origin: context::SymbolOrigin::Builtin,
            is_pub: true,
            symbol_kind: SymbolKindState::Declared(SymbolKind::Function(FunctionSignature::new(
                vec![semantic_type],
                semantic_type,
                false,
            ))),
            location: Location { lo: 0, hi: 0 },
        };

        ctx.declare_symbol(symbol).expect("symbol already exists!");
    }
}
