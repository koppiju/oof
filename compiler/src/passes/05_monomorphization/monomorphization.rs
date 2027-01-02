//! Monomorphization (pass 5): replaces the generic items of the program by one concrete copy per instance
//! (`docs/language-reference/src/types/generics.md`), so that the later passes (MIR construction, hybrid borrow checking, the
//! report and code generation) see concrete items only and analyse every instance separately.
//!
//! **Input:** the loaded program and the output of the type checker ([`Typed`]), whose generic items, traits and
//! impls are in [`Typed::generic`]. HIR bodies may mention generic types with type arguments (`Pair[u32, bool]`),
//! calls of generic functions with type arguments, and calls of trait members (`Ord::cmp` with `Self = i32`).
//!
//! **Output:** a [`Typed`] without generic items: every instance of a generic struct or enum is a new struct or enum
//! (with new definitions for its fields and variants), every instance of a generic function is a new function with
//! a copy of the generic body in which all types are substituted; every call names a concrete function. The new
//! definitions are added to [`Program::defs`]. Their names show the type arguments: `Pair[u32, bool]`, `max[i32]`,
//! `Stack[i32]::push`, `Point::lt` (a provided trait function for `Self = Point`); the instrumentation report
//! identifies the checks of an instance by this name (`docs/language-reference/src/hbc/report.md`).
//!
//! **Algorithm:** a worklist starting from the concrete function bodies and global initializers. Rewriting a body
//! ([`rewrite`]) substitutes the type arguments of its instance, replaces generic struct and enum types by their
//! instances (created on first use, [`instances`]) and every call by its concrete callee: the instance of a generic
//! function, or for a trait member the implementing function selected by the `Self` type ([`resolve`]). Types
//! created by `ext` (D150) select their own impls and are then replaced by their representations, so that the later
//! passes never see them ([`value_types`]). Functions
//! the language implements (`clone` of owners, arrays and structs declared `@impl(Clone)`, `eq` and `cmp` of
//! primitive types) get synthesized bodies ([`glue`]). A repetition `[x; n]` of a move type becomes `n - 1` clones
//! and the value itself ([`repeat`]). Instances are created only for what is reachable from concrete code,
//! and the concrete functions and globals of the library only if the program reaches them ([`reach`]). The conversions
//! of function pointers for C code are checked in the concrete bodies ([`foreign_links`]).
//!
//! Instantiation must terminate: a generic function that calls itself with ever larger type arguments
//! (`f[T]` calling `f[*T]`) is reported once the nesting of type arguments exceeds [`MAX_TYPE_DEPTH`];
//! so is one that calls itself with ever new values of const parameters ([`const_args`]).

mod check_instances;
mod const_args;
mod derive_glue;
mod fn_adapters;
mod fmt_glue;
mod foreign_links;
mod glue;
mod inherited;
mod instances;
mod reach;
mod repeat;
mod resolve;
mod rewrite;
mod sequence_glue;
mod trait_world;
#[cfg(test)]
mod tests;
mod value_sets;
mod value_types;

use std::collections::{HashMap, HashSet, VecDeque};

use crate::datastructures::ir::hir;
use crate::datastructures::library::LibraryFns;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::foreign_links::Summaries;
use crate::datastructures::types::generics::GenericItems;
use crate::datastructures::types::goals::Goals;
use crate::datastructures::types::implements::{ImplIndex, ImplInstance};
use crate::datastructures::types::sigs::{EnumSig, StructSig, Typed};
use crate::datastructures::types::ty::{EnumSetTy, TupleTy, TyId};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;

pub use self::check_instances::check_instances;

/// An instance: the generic item and its arguments.
type Instance = (DefId, Vec<TyId>);

/// The maximal nesting depth of the type arguments of an instance.
pub const MAX_TYPE_DEPTH: usize = 40;

/// [`implements::index_gaps`](crate::datastructures::types::implements::index_gaps) for the types of the concrete program.
#[cfg(test)]
pub fn index_gaps(program: &mut Program, typed: Typed, hidden: Option<crate::datastructures::types::implements::Headers>) -> (Vec<(TyId, usize)>, usize) {
    let mut m = Mono::new(program, typed);
    m.rewrite_concrete_items();
    m.drain();
    let types = 0..m.typed.types.len() as u32;
    crate::datastructures::types::implements::index_gaps(&mut m, types, hidden)
}

/// Instantiates the generic items of the program (see the module documentation); `library` selects the concrete
/// library functions that are kept. Errors (runaway instantiation) are returned as diagnostics.
pub fn run(program: &mut Program, typed: Typed, library: LibraryFns) -> (Typed, Vec<Diag>) {
    let mut m = Mono::new(program, typed);
    if library == LibraryFns::Reached {
        m.defer_library_items();
    }
    m.rewrite_concrete_items();
    m.drain_reachable();
    m.drop_unreached();
    m.finish()
}

/// A body to create and rewrite: the instance `def` of the generic function `generic` with type arguments `args`.
struct Job {
    def: DefId,
    generic: DefId,
    args: Vec<TyId>,
}

struct Mono<'a> {
    program: &'a mut Program,
    typed: Typed,
    generic: GenericItems,
    /// the signatures of the generic structs and enums (removed from `typed`)
    generic_structs: HashMap<DefId, StructSig>,
    generic_enums: HashMap<DefId, EnumSig>,
    /// `(generic struct or enum, type arguments)` → instance
    adt_instances: HashMap<(DefId, Vec<TyId>), DefId>,
    /// instance → `(generic struct or enum, type arguments)`
    adt_origin: HashMap<DefId, (DefId, Vec<TyId>)>,
    /// a tuple type with concrete element types → the struct that represents it
    tuple_structs: HashMap<TupleTy, DefId>,
    /// the struct of a tuple type → its element types
    tuple_origin: HashMap<DefId, TupleTy>,
    /// the atoms and the other members of an enum set type that holds values → its wrapper enum (D228, D249,
    /// [`value_sets`])
    set_wrappers: HashMap<EnumSetTy, DefId>,
    /// a wrapper enum → its set
    wrapper_sets: HashMap<DefId, EnumSetTy>,
    /// the wrapper enum of a union enum → that of the set of its members ([`value_types`])
    value_wrappers: HashMap<DefId, DefId>,
    /// a wrapper enum → the types of its members, in the order of its variants (an enum type for an atom)
    wrapper_members: HashMap<DefId, Vec<TyId>>,
    /// a struct or enum that is not generic → the types of its parts as written, if one of them has an `ext` type in it
    /// ([`value_types`])
    ext_parts: HashMap<DefId, Vec<TyId>>,
    /// `(generic function, type arguments)` → instance (functions synthesized for intrinsic impls included)
    fn_instances: HashMap<(DefId, Vec<TyId>), DefId>,
    /// `(function, error type)` → the adapter that calls the function and fails with that type ([`fn_adapters`])
    fn_adapters: HashMap<(DefId, TyId), DefId>,
    /// an adapter → the function it calls
    adapted_fns: HashMap<DefId, DefId>,
    queue: VecDeque<Job>,
    /// the concrete library functions not reached yet, with their bodies (not rewritten yet, see [`reach`])
    deferred: HashMap<DefId, hir::Body>,
    /// the library globals not reached yet, with their types and initializers (not rewritten yet)
    deferred_statics: HashMap<DefId, (TyId, hir::Body)>,
    /// for check instances ([`check_instances`]): the instances whose bodies are built; the other instances get
    /// signatures only, and trait members called on type parameters stay abstract
    check_only: Option<HashSet<DefId>>,
    /// `(trait, type arguments of a member: Self, then those of the trait)` → the impl that serves them with its type
    /// arguments, or `None` for the language's own ([`resolve`])
    chosen_impls: HashMap<(DefId, Vec<TyId>), Option<ImplInstance>>,
    /// the impls by trait and type
    impl_index: ImplIndex,
    /// which types lead C code to links, as far as it was asked ([`foreign_links`])
    foreign_links: Summaries,
    /// which types implement which traits, as far as it was asked ([`trait_world`])
    trait_goals: Goals,
    /// the instance being created or rewritten, for diagnostics
    current: Option<Instance>,
    /// where the call is that a function is being chosen for ([`resolve`])
    call_site: Option<(ModuleId, Span)>,
    /// an instance → the one that needed it first, for diagnostics (none for what concrete code needs)
    origins: HashMap<Instance, Instance>,
    /// the instances that cannot be created because of their const arguments (reported)
    rejected: HashSet<Instance>,
    /// the same for those met only in the types of concrete code so far, with the errors: another instance may still
    /// show where the arguments come from
    unexplained: Vec<(Instance, Vec<Diag>)>,
    diags: Vec<Diag>,
}

impl<'a> Mono<'a> {
    fn new(program: &'a mut Program, mut typed: Typed) -> Mono<'a> {
        let generic = std::mem::take(&mut typed.generic);
        let mut impl_index = ImplIndex::default();
        impl_index.update(&typed.types, &generic.impls);
        let is_generic = |d: &DefId| generic.generics.contains_key(d);
        let generic_structs = typed.structs.extract_if(|d, _| is_generic(d)).collect();
        let generic_enums = typed.enums.extract_if(|d, _| is_generic(d)).collect();
        Mono {
            program,
            typed,
            generic,
            generic_structs,
            generic_enums,
            adt_instances: HashMap::new(),
            set_wrappers: HashMap::new(),
            wrapper_sets: HashMap::new(),
            value_wrappers: HashMap::new(),
            ext_parts: HashMap::new(),
            wrapper_members: HashMap::new(),
            adt_origin: HashMap::new(),
            tuple_structs: HashMap::new(),
            tuple_origin: HashMap::new(),
            fn_instances: HashMap::new(),
            fn_adapters: HashMap::new(),
            adapted_fns: HashMap::new(),
            queue: VecDeque::new(),
            deferred: HashMap::new(),
            deferred_statics: HashMap::new(),
            check_only: None,
            chosen_impls: HashMap::new(),
            impl_index,
            foreign_links: Summaries::default(),
            trait_goals: Goals::lasting(),
            current: None,
            call_site: None,
            origins: HashMap::new(),
            rejected: HashSet::new(),
            unexplained: Vec::new(),
            diags: Vec::new(),
        }
    }

    /// Rewrites the signatures and bodies of the concrete items: they may mention instances of generic types and
    /// call generic functions.
    fn rewrite_concrete_items(&mut self) {
        // in the order of the definitions: instances get their ids (and their types theirs) on first use, and the
        // generated code names them by these ids, so it is the same in every build
        let mut structs: Vec<DefId> = self.typed.structs.keys().copied().collect();
        structs.sort();
        for d in structs {
            let mut sig = self.typed.structs[&d].clone();
            self.record_ext_parts(d, sig.member_types());
            for f in &mut sig.fields {
                f.ty = self.concrete(f.ty, &[]);
            }
            self.typed.structs.insert(d, sig);
        }
        let mut enums: Vec<DefId> = self.typed.enums.keys().copied().collect();
        enums.sort();
        for d in enums {
            let mut sig = self.typed.enums[&d].clone();
            self.record_ext_parts(d, sig.member_types());
            for v in &mut sig.variants {
                for f in &mut v.fields {
                    *f = self.concrete(*f, &[]);
                }
            }
            self.typed.enums.insert(d, sig);
        }
        let mut fns: Vec<DefId> = self.typed.fns.keys().copied().filter(|d| !self.deferred.contains_key(d)).collect();
        fns.sort();
        for d in fns {
            self.rewrite_concrete_sig(d);
        }
        let mut defs: Vec<DefId> = self.typed.bodies.keys().copied().collect();
        defs.sort();
        for d in defs {
            let mut body = self.typed.bodies.remove(&d).expect("body");
            self.rewrite_body(&mut body, &[]);
            self.typed.bodies.insert(d, body);
        }
        let mut conds = std::mem::take(&mut self.typed.static_conds);
        for c in conds.values_mut() {
            self.concrete_cond(&mut c.expr, &[]);
        }
        self.typed.static_conds = conds;
        let mut statics: Vec<DefId> = self.typed.statics.keys().copied().collect();
        statics.sort();
        for d in statics {
            let (ty, mut body) = self.typed.statics.remove(&d).expect("static");
            let ty = self.concrete(ty, &[]);
            self.rewrite_body(&mut body, &[]);
            self.typed.statics.insert(d, (ty, body));
        }
        let mut unknown = std::mem::take(&mut self.typed.unknown_statics);
        for ty in unknown.values_mut() {
            *ty = self.concrete(*ty, &[]);
        }
        self.typed.unknown_statics = unknown;
    }

    /// Rewrites the signature of the concrete function `def`: it may mention instances of generic types.
    fn rewrite_concrete_sig(&mut self, def: DefId) {
        let sig = self.typed.fns[&def].clone();
        let sig = self.concrete_sig(&sig, &[]);
        self.typed.fns.insert(def, sig);
    }

    /// Creates and rewrites the bodies of the instances, including those requested meanwhile.
    fn drain(&mut self) {
        while let Some(job) = self.queue.pop_front() {
            if self.check_only.as_ref().is_some_and(|only| !only.contains(&job.def)) {
                continue;
            }
            let Some(generic_body) = self.generic.bodies.get(&job.generic) else { continue };
            let mut body = generic_body.clone();
            body.owner = job.def;
            let outer = self.current.replace((job.generic, job.args.clone()));
            self.rewrite_body(&mut body, &job.args);
            self.current = outer;
            self.typed.bodies.insert(job.def, body);
        }
    }

    fn finish(mut self) -> (Typed, Vec<Diag>) {
        self.report_unexplained();
        let GenericItems { generics, fns, traits, .. } = self.generic;
        let adts = self.adt_origin.into_iter();
        let instances = adts.chain(self.fn_instances.into_iter().map(|(origin, inst)| (inst, origin)));
        for (inst, (generic, args)) in instances {
            self.typed.generic_of.insert(inst, generic);
            if let Some(g) = generics.get(&generic) {
                let named = g.params.iter().map(|p| p.name.clone()).zip(args);
                self.typed.type_arguments.insert(inst, named.collect());
            }
        }
        let members: HashSet<DefId> = traits.into_values().flat_map(|t| t.members).collect();
        let generic_fn = |f: &DefId| generics.contains_key(f) && !members.contains(f);
        self.typed.generic_fns = fns.into_iter().filter(|(f, _)| generic_fn(f)).collect();
        (self.typed, self.diags)
    }
}
