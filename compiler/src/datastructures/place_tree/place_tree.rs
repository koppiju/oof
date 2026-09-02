use crate::datastructures::context::context::{
    Context, ScopeId, SymbolKind, SymbolKindState, Ty, TypeId,
};
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::ast::VariableDefinition;
use crate::datastructures::ir::oir::{
    ControlFlowPrimitive, LocatedOperation, Operation, OperationId,
};
use crate::datastructures::place_tree::loan::{Loan, LoanId};
use crate::datastructures::place_tree::place::{
    Lifetime, NodeOrEos, Place, PlaceId, PlacePath, PointInTime,
};
use crate::passes::resolver::VOID_TY_ID;

#[derive(Debug, Clone)]
pub struct PlaceTree {
    places: Vec<Place>,
    loans: Vec<Loan>,
    pub root: PlaceId,
}

impl PlaceTree {
    pub fn get(&self, id: PlaceId) -> Option<&Place> {
        self.places.get(id.0)
    }

    pub fn place(&self, id: PlaceId) -> &Place {
        self.get(id).expect("place-id must belong to this tree")
    }

    pub fn place_mut(&mut self, id: PlaceId) -> &mut Place {
        &mut self.places[id.0]
    }

    pub fn loans(&self) -> &[Loan] {
        &self.loans
    }

    pub fn loan(
        &mut self,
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
            mutable,
            origin,
            destination,
            lifetime,
        });
        id
    }

    pub fn is_loaned(&self, path: &PlacePath) -> bool {
        for loan in &self.loans {
            if loan.origin == *path {
                return true;
            }
        }

        false
    }
}

pub struct PlaceTreeBuilder {
    places: Vec<Place>,
    pub root: PlaceId,
    return_place: Option<PlacePath>,
    next_call_index: usize,
    next_operation_index: usize,
}

impl PlaceTreeBuilder {
    pub fn new(ctx: &mut Context, parent_scope: ScopeId) -> PlaceTreeBuilder {
        let mut ptb = PlaceTreeBuilder {
            places: Vec::new(),
            root: PlaceId(0),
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

        ptb.create_place(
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

        ptb
    }

    pub fn build(self) -> PlaceTree {
        PlaceTree {
            places: self.places,
            loans: Vec::new(),
            root: self.root,
        }
    }

    pub fn operation(&mut self, source: NodeId, operation: Operation) -> ControlFlowPrimitive {
        let id = OperationId(self.next_operation_index);
        self.next_operation_index += 1;
        ControlFlowPrimitive::Operation(LocatedOperation {
            id,
            source,
            operation,
        })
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

    pub fn return_place(&self) -> Option<PlacePath> {
        self.return_place.clone()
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
            if let Ty::Reference(target_type) = &ctx.types[ctx.type_of[&v.dtype.node_id].0] {
                Some(PlacePath {
                    base: self.create_place(
                        format!("*{}", v.name.node),
                        ctx.get_type(*target_type.clone())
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
                        Some(PlaceId(2)),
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

    pub fn lookup(&self, s: &str) -> Option<PlaceId> {
        for place_id in 0..self.places.len() {
            if self.places[place_id].name == s {
                return Some(PlaceId(place_id));
            }
        }

        return None;
    }
}
