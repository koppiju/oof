use std::collections::HashMap;

use crate::datastructures::context::{
    Binding, Context, ScopeId, ScopeKind, SymbolId, SymbolKind, SymbolKindState, Ty, TypeId,
};
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::ast::VariableDefinition;
use crate::datastructures::ir::oir::oir::{
    ControlFlowPrimitive, LocatedOperation, Operation, OperationId,
};
use crate::datastructures::ir::oir::place_tree::loan::{Loan, LoanId};
use crate::datastructures::ir::oir::place_tree::place::{
    Index, Lifetime, NodeOrEos, Place, PlaceId, PlaceOverlap, PlacePath, PointInTime, Projection,
};
use crate::passes::resolver::VOID_TY_ID;

#[derive(Debug, Clone)]
pub struct PlaceTree {
    places: Vec<Place>,
    loans: Vec<Loan>,
    pub root: PlaceId,
    external_root: PlaceId,
    global_places: Vec<PlacePath>,
}

impl PlaceTree {
    #[cfg(test)]
    pub(crate) fn for_test(place_count: usize) -> PlaceTree {
        let lifetime = PlaceTreeBuilder::synthetic_lifetime(ScopeId(0));
        let mut places = Vec::new();

        for place_i in 0..place_count {
            places.push(Place {
                name: format!("place_{place_i}"),
                ty: TypeId(VOID_TY_ID),
                lifetime,
                available: false,
                children: Vec::new(),
                parent: None,
                is_mut: true,
            });
        }

        PlaceTree {
            places,
            loans: Vec::new(),
            root: PlaceId(0),
            external_root: PlaceId(0),
            global_places: Vec::new(),
        }
    }

    pub fn get(&self, id: PlaceId) -> Option<&Place> {
        self.places.get(id.0)
    }

    pub fn place(&self, id: PlaceId) -> &Place {
        self.get(id).expect("place-id must belong to this tree")
    }

    pub fn place_mut(&mut self, id: PlaceId) -> &mut Place {
        &mut self.places[id.0]
    }

    pub fn is_external(&self, mut place: PlaceId) -> bool {
        while let Some(parent) = self.place(place).parent {
            if parent == self.external_root {
                return true;
            }
            place = parent;
        }
        false
    }

    pub fn global_places(&self) -> &[PlacePath] {
        &self.global_places
    }

    pub fn loans(&self) -> &[Loan] {
        &self.loans
    }

    pub fn loan(
        &mut self,
        created_at: OperationId,
        origin: PlacePath,
        destination: PlacePath,
        lifetime: Lifetime,
        mutable: bool,
    ) -> LoanId {
        assert!(origin.base.0 < self.places.len());
        assert!(destination.base.0 < self.places.len());
        let id = LoanId(self.loans.len());
        self.loans.push(Loan {
            id,
            created_at,
            mutable,
            origin,
            destination,
            lifetime,
        });
        id
    }

    pub fn loan_created_at(&self, operation: OperationId) -> Option<&Loan> {
        for loan in &self.loans {
            if loan.created_at == operation {
                return Some(loan);
            }
        }

        None
    }

    pub fn loan_created_at_from(
        &self,
        operation: OperationId,
        origin: &PlacePath,
    ) -> Option<&Loan> {
        for loan in &self.loans {
            if loan.created_at == operation && loan.origin == *origin {
                return Some(loan);
            }
        }

        None
    }

    pub fn is_loaned(&self, path: &PlacePath) -> bool {
        for loan in &self.loans {
            if loan.origin == *path {
                return true;
            }
        }

        false
    }

    pub fn do_places_overlap(&self, left: &PlacePath, right: &PlacePath) -> PlaceOverlap {
        let left = self.make_canonical(left);
        let right = self.make_canonical(right);
        let common_len = left.len().min(right.len());

        for projection_i in 0..common_len {
            let left_projection = &left[projection_i];
            let right_projection = &right[projection_i];

            match (left_projection, right_projection) {
                // field overlap -> both fields have the same name
                (Projection::Field(left), Projection::Field(right)) if left == right => {}

                // constant index overlap -> both indices are the same
                (
                    Projection::Index(Index::Constant(left)),
                    Projection::Index(Index::Constant(right)),
                ) if left == right => {}

                // both indices are different constants -> no overlap
                // both indices are different contants, but at least one is a deref -> maybe overlap
                (Projection::Index(Index::Constant(_)), Projection::Index(Index::Constant(_))) => {
                    if Self::contains_deref(&left[projection_i..])
                        || Self::contains_deref(&right[projection_i..])
                    {
                        return PlaceOverlap::Maybe;
                    }

                    return PlaceOverlap::DefinitelyNot;
                }

                // both projections are derefs -> maybe overlap (handled after this match case)
                (Projection::Deref, Projection::Deref) => {}

                // both indices are dynamic -> maybe overlap
                (Projection::Index(_), Projection::Index(_)) => return PlaceOverlap::Maybe,

                // ..
                _ => {
                    if Self::contains_deref(&left[projection_i..])
                        || Self::contains_deref(&right[projection_i..])
                    {
                        return PlaceOverlap::Maybe;
                    }

                    return PlaceOverlap::DefinitelyNot;
                }
            }
        }

        if Self::contains_deref(&left[common_len..]) || Self::contains_deref(&right[common_len..]) {
            // dereferencing leaves the place represented by its prefix
            // (provenance would be required to decide aliasing)
            PlaceOverlap::Maybe
        } else {
            // a place always overlaps itself and each of its subplaces
            // (even when the remaining projection is dynamic)
            PlaceOverlap::Definitely
        }
    }

    fn make_canonical(&self, path: &PlacePath) -> Vec<Projection> {
        let mut base_path = Vec::new();
        let mut current = Some(path.base);

        while let Some(place_id) = current {
            let place = self.place(place_id);
            if let Ok(index) = place.name.parse::<usize>() {
                base_path.push(Projection::Index(Index::Constant(index)));
            } else {
                base_path.push(Projection::Field(place.name.clone()));
            }
            current = place.parent;
        }

        base_path.reverse();
        for projection in &path.projections {
            base_path.push(projection.clone());
        }

        base_path
    }

    fn contains_deref(projections: &[Projection]) -> bool {
        for projection in projections {
            if matches!(projection, Projection::Deref) {
                return true;
            }
        }

        false
    }
}

pub struct PlaceTreeBuilder {
    places: Vec<Place>,
    variable_places: HashMap<SymbolId, PlaceId>,
    pub root: PlaceId,
    external_root: PlaceId,
    global_places: Vec<PlacePath>,
    return_place: Option<PlacePath>,
    next_call_index: usize,
    next_operation_index: usize,
}

impl PlaceTreeBuilder {
    pub fn new(ctx: &mut Context, parent_scope: ScopeId) -> PlaceTreeBuilder {
        let mut ptb = PlaceTreeBuilder {
            places: Vec::new(),
            variable_places: HashMap::new(),
            root: PlaceId(0),
            external_root: PlaceId(0),
            global_places: Vec::new(),
            return_place: None,
            next_call_index: 0,
            next_operation_index: 0,
        };

        ptb.create_place(
            String::from("root"),
            TypeId(VOID_TY_ID),
            Lifetime {
                lo: PointInTime {
                    scope: ScopeId(0),
                    node: NodeOrEos::EndOfScope,
                },
                hi: PointInTime {
                    scope: ScopeId(0),
                    node: NodeOrEos::EndOfScope,
                },
            },
            true,
            None,
            ctx,
        );

        ptb.create_place(
            String::from("intern"),
            TypeId(VOID_TY_ID),
            Lifetime {
                lo: PointInTime {
                    scope: ScopeId(0),
                    node: NodeOrEos::EndOfScope,
                },
                hi: PointInTime {
                    scope: ScopeId(0),
                    node: NodeOrEos::EndOfScope,
                },
            },
            true,
            Some(PlaceId(0)),
            ctx,
        );

        ptb.external_root = ptb.create_place(
            String::from("extern"),
            TypeId(VOID_TY_ID),
            Lifetime {
                lo: PointInTime {
                    scope: ScopeId(0),
                    node: NodeOrEos::EndOfScope,
                },
                hi: PointInTime {
                    scope: ScopeId(0),
                    node: NodeOrEos::EndOfScope,
                },
            },
            true,
            Some(PlaceId(0)),
            ctx,
        );

        ptb.declare_globals(ctx);
        ptb
    }

    pub fn build(self) -> PlaceTree {
        PlaceTree {
            places: self.places,
            loans: Vec::new(),
            root: self.root,
            external_root: self.external_root,
            global_places: self.global_places,
        }
    }

    fn declare_globals(&mut self, ctx: &Context) {
        // globals are external to each function (aliases share their defining place)
        let mut module_places = HashMap::new();
        for (index, symbol) in ctx.symbols.iter().enumerate() {
            if !matches!(ctx.scopes[symbol.owning_scope.0].kind, ScopeKind::ModuleRoot) {
                continue;
            }

            let SymbolKindState::Declared(SymbolKind::Variable { ty, is_mut }) =
                symbol.symbol_kind
            else {
                continue;
            };

            let lifetime = Self::synthetic_lifetime(symbol.owning_scope);
            let module_place = *module_places.entry(symbol.owning_module).or_insert_with(|| {
                self.create_place(
                    format!("module_{}", symbol.owning_module.0),
                    TypeId(VOID_TY_ID),
                    lifetime,
                    false,
                    Some(self.external_root),
                    ctx,
                )
            });

            let base = self.create_place(
                symbol.name.clone(),
                ty,
                lifetime,
                is_mut,
                Some(module_place),
                ctx,
            );

            self.bind_symbol(SymbolId(index), base);
            self.global_places.push(PlacePath {
                base,
                projections: Vec::new(),
            });
        }

        for (index, symbol) in ctx.symbols.iter().enumerate() {
            let SymbolKindState::Declared(SymbolKind::Alias(Binding::Symbol(mut target))) =
                symbol.symbol_kind
            else {
                continue;
            };

            while let SymbolKindState::Declared(SymbolKind::Alias(Binding::Symbol(next))) =
                ctx.symbols[target.0].symbol_kind
            {
                target = next;
            }

            if let Some(place) = self.lookup_symbol(target) {
                self.bind_symbol(SymbolId(index), place);
            }
        }
    }

    pub fn operation(&mut self, source: NodeId, operation: Operation) -> ControlFlowPrimitive {
        let id = self.next_operation_id();
        ControlFlowPrimitive::Operation(LocatedOperation {
            id,
            source,
            operation,
            runtime_checks: Vec::new(),
        })
    }

    pub fn next_operation_id(&mut self) -> OperationId {
        let id = OperationId(self.next_operation_index);
        self.next_operation_index += 1;
        id
    }

    pub fn return_from(&mut self, source: NodeId, ctx: &Context) -> ControlFlowPrimitive {
        let reference = self
            .return_place
            .clone()
            .filter(|path| matches!(ctx.types[self.places[path.base.0].ty.0], Ty::Reference{..}));
        ControlFlowPrimitive::Return {
            id: self.next_operation_id(),
            source,
            reference,
            runtime_checks: Vec::new(),
        }
    }

    pub fn declare_variable(
        &mut self,
        v: &VariableDefinition,
        parent_scope: ScopeId,
        ctx: &Context,
    ) -> PlacePath {
        PlacePath {
            base: self.create_place(
                v.name.node.clone(),
                ctx.type_of[&v.dtype.node_id],
                Lifetime {
                    lo: PointInTime {
                        scope: parent_scope,
                        node: NodeOrEos::Node(v.dtype.node_id),
                    },
                    hi: PointInTime {
                        scope: parent_scope,
                        node: NodeOrEos::EndOfScope,
                    },
                },
                v.is_mut,
                Some(PlaceId(1)),
                ctx,
            ),
            projections: vec![],
        }
    }

    pub fn declare_return_place(
        &mut self,
        ty: TypeId,
        parent_scope: ScopeId,
        ctx: &Context,
    ) -> PlacePath {
        let place = PlacePath {
            base: self.create_place(
                "$return".to_owned(),
                ty,
                Self::synthetic_lifetime(parent_scope),
                true,
                Some(PlaceId(1)),
                ctx,
            ),
            projections: vec![],
        };

        self.return_place = Some(place.clone());
        place
    }

    pub fn return_place(&self) -> Option<(PlacePath, TypeId)> {
        self.return_place
            .as_ref()
            .map(|place| (place.clone(), self.places[place.base.0].ty))
    }

    pub fn declare_call_result(
        &mut self,
        ty: TypeId,
        parent_scope: ScopeId,
        ctx: &Context,
    ) -> PlacePath {
        let call_name = format!("$call_{}", self.next_call_index);
        self.next_call_index += 1;
        let call = self.create_place(
            call_name,
            TypeId(VOID_TY_ID),
            Self::synthetic_lifetime(parent_scope),
            true,
            Some(PlaceId(1)),
            ctx,
        );

        PlacePath {
            base: self.create_place(
                "return".to_owned(),
                ty,
                Self::synthetic_lifetime(parent_scope),
                true,
                Some(call),
                ctx,
            ),
            projections: vec![],
        }
    }

    pub fn declare_call_argument(
        &mut self,
        ty: TypeId,
        scope: ScopeId,
        source: NodeId,
        call: NodeId,
        ctx: &Context,
    ) -> PlacePath {
        let name = format!("$argument_{}", self.next_call_index);
        self.next_call_index += 1;
        PlacePath {
            base: self.create_place(
                name,
                ty,
                Lifetime {
                    lo: PointInTime {
                        scope,
                        node: NodeOrEos::Node(source),
                    },
                    hi: PointInTime {
                        scope,
                        node: NodeOrEos::Node(call),
                    },
                },
                true,
                Some(PlaceId(1)),
                ctx,
            ),
            projections: Vec::new(),
        }
    }

    fn synthetic_lifetime(scope: ScopeId) -> Lifetime {
        Lifetime {
            lo: PointInTime {
                scope,
                node: NodeOrEos::EndOfScope,
            },
            hi: PointInTime {
                scope,
                node: NodeOrEos::EndOfScope,
            },
        }
    }

    pub fn declare_parameter(
        &mut self,
        v: &VariableDefinition,
        parent_scope: ScopeId,
        ctx: &Context,
    ) -> (PlacePath, Option<PlacePath>) {
        let internal = PlacePath {
            base: self.create_place(
                v.name.node.clone(),
                ctx.type_of[&v.dtype.node_id],
                Lifetime {
                    lo: PointInTime {
                        scope: parent_scope,
                        node: NodeOrEos::Node(v.dtype.node_id),
                    },
                    hi: PointInTime {
                        scope: parent_scope,
                        node: NodeOrEos::EndOfScope,
                    },
                },
                v.is_mut,
                Some(PlaceId(1)),
                ctx,
            ),
            projections: vec![],
        };

        let external =
            if let Ty::Reference{ base, is_mut:_ } = &ctx.types[ctx.type_of[&v.dtype.node_id].0] {
                Some(PlacePath {
                    base: self.create_place(
                        format!("*{}", v.name.node),
                        ctx.get_type(*base.clone())
                            .expect("reference target type must be registered"),
                        Lifetime {
                            lo: PointInTime {
                                scope: parent_scope,
                                node: NodeOrEos::Node(v.dtype.node_id),
                            },
                            hi: PointInTime {
                                scope: parent_scope,
                                node: NodeOrEos::EndOfScope,
                            },
                        },
                        v.is_mut,
                        Some(self.external_root),
                        ctx,
                    ),
                    projections: vec![],
                })
            } else {
                None
            };

        (internal, external)
    }

    pub fn create_place(
        &mut self,
        name: String,
        ty: TypeId,
        lifetime: Lifetime,
        is_mut: bool,
        parent: Option<PlaceId>,
        ctx: &Context,
    ) -> PlaceId {
        let place_id = PlaceId(self.places.len());
        self.places.push(Place {
            name,
            ty,
            lifetime: lifetime.clone(),
            available: false,
            children: Vec::new(),
            parent,
            is_mut: is_mut,
        });

        self.populate_place(place_id, ctx, lifetime, is_mut);

        if !parent.is_none() {
            self.insert_place(parent.unwrap(), place_id);
        }

        place_id
    }

    fn insert_place(&mut self, as_child_of: PlaceId, place_id: PlaceId) -> PlaceId {
        assert!(as_child_of.0 < self.places.len());
        assert!(
            self.places[place_id.0].parent.is_none()
                || (self.places[place_id.0].parent.is_some()
                    && self.places[place_id.0].parent.unwrap() == as_child_of)
        );
        
        self.places[as_child_of.0].children.push(place_id);
        place_id
    }

    fn populate_place(
        &mut self,
        place_id: PlaceId,
        ctx: &Context,
        lifetime: Lifetime,
        is_mut: bool,
    ) {
        let place_ty = ctx.types[self.places[place_id.0].ty.0].clone();
        match place_ty {
            Ty::Array(sub_ty, size) => {
                let sub_ty_id = ctx.get_type(*sub_ty.clone()).unwrap();

                for i in 0..size {
                    let _ = self.create_place(
                        format!("{i}"),
                        sub_ty_id,
                        lifetime,
                        is_mut,
                        Some(place_id),
                        ctx,
                    );
                }
            }
            Ty::ProductType(sym_id) => {
                let SymbolKindState::Declared(SymbolKind::ProductType { kind: _, fields }) =
                    &ctx.symbols[sym_id.0].symbol_kind
                else {
                    panic!("must be a product type");
                };

                for field in fields {
                    self.create_place(
                        field.name.clone(),
                        field.dtype,
                        lifetime,
                        is_mut,
                        Some(place_id),
                        ctx,
                    );
                }
            }
            _ => {}
        }
    }

    pub fn bind_symbol(&mut self, symbol: SymbolId, place: PlaceId) {
        assert!(self.variable_places.insert(symbol, place).is_none());
    }

    pub fn lookup_symbol(&self, symbol: SymbolId) -> Option<PlaceId> {
        self.variable_places.get(&symbol).copied()
    }
}
