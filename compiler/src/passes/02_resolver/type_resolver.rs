use crate::datastructures::context::context::{Context, ModuleId, Ty};
use crate::datastructures::ir::ast::{CompositeDatatype, Datatype, LocatedDatatype};

pub fn syntactic_type_to_semantic_type(
    dtype: &LocatedDatatype,
    ctx: &Context,
    current_module: ModuleId,
) -> Ty {
    match &*dtype.node {
        Datatype::Primitive(primitive) => Ty::Primitive(primitive.node.clone()),
        Datatype::Composite(composite) => match &composite.node {
            CompositeDatatype::Array { element_type, size } => Ty::Array(
                Box::new(syntactic_type_to_semantic_type(
                    &element_type,
                    ctx,
                    current_module,
                )),
                *size,
            ),
            CompositeDatatype::Pointer(sub_type) => Ty::Pointer(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),

            CompositeDatatype::Reference(sub_type) => Ty::Reference(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),

            CompositeDatatype::RawPointer(sub_type) => Ty::RawPointer(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),

            CompositeDatatype::Vector(sub_type) => Ty::Vector(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),

            CompositeDatatype::Slice(sub_type) => Ty::Slice(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),

            CompositeDatatype::Option(sub_type) => Ty::Option(Box::new(
                syntactic_type_to_semantic_type(&sub_type, ctx, current_module),
            )),
        },
        Datatype::Custom(identifier) => {
            let scope_id = ctx.modules.get(current_module.0).unwrap().root_scope;
            let sym_id = ctx
                .lookup_symbol_in_scope(scope_id, &identifier.node)
                .unwrap();
            Ty::ProductType(sym_id)
        }
    }
}
