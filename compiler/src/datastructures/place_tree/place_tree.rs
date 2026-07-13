use crate::datastructures::place_tree::place::{ Place, PlaceId, Lifetime, PlaceState };
use crate::datastructures::context::context::{ TypeId, Context, Ty, SymbolKindState, SymbolKind};

struct PlaceTree {
    places: Vec<Place>,
    pub root: PlaceId
}

impl PlaceTree {
    pub fn place(&self, id: PlaceId) -> &Place {
        &self.places[id.0]
    }

    pub fn place_mut(&mut self, id: PlaceId) -> &mut Place {
        &mut self.places[id.0]
    }

    pub fn create_place(&mut self, name: String, ty: TypeId, lifetime: Lifetime, is_mut: bool, parent: Option<PlaceId>, ctx: &Context) -> PlaceId {
        assert!( if parent.is_none() { self.places.len() == 0 } else { true } );
        
        let place_id = PlaceId(self.places.len());
        self.places.push(Place{ 
            name,
            ty,
            lifetime: lifetime.clone(),
            state: PlaceState::Empty,
            children: Vec::new(),
            parent,
            is_mut: is_mut
        });

        self.populate_place(place_id, ctx, lifetime, is_mut);

        if !parent.is_none() {
            self.insert_place(parent.unwrap(), place_id);
        }

        place_id
    }

    fn insert_place(&mut self, as_child_of: PlaceId, place_id: PlaceId) -> PlaceId {
        assert!(as_child_of.0 < self.places.len());
        assert!(self.place(place_id).parent.is_none() || (self.place(place_id).parent.is_some() && self.place(place_id).parent.unwrap() == as_child_of));
        self.places[as_child_of.0].children.push(place_id);
        place_id
    }

    fn populate_place(&mut self, place_id: PlaceId, ctx: &Context, lifetime: Lifetime, is_mut: bool) {
        let place_ty = ctx.types[self.place(place_id).ty.0].clone();
        match place_ty {
            Ty::Array( sub_ty, size) => {
                let sub_ty_id = ctx.get_type(*sub_ty.clone()).unwrap();

                for i in 0..size {
                    let _ = self.create_place(format!("{i}"), sub_ty_id, lifetime, is_mut, Some(place_id), ctx);
                }
            }
            Ty::ProductType(sym_id) => {
                let SymbolKindState::Declared(SymbolKind::ProductType { kind: _, fields }) = &ctx.symbols[sym_id.0].symbol_kind else {
                    panic!("must be a product type");
                };

                for field in fields {
                    self.create_place(field.name.clone(), field.dtype, lifetime, is_mut, Some(place_id), ctx);
                }
            }
            _ => {}
        }
    }    
}