//! Whether a type leads to a link that breaks the rule ([`Reach`]), decided once per definition.
//!
//! Every struct, enum and `ext` type gets one summary for each way in which C code can reach it. The summary is made
//! from the declaration, with its type parameters, and says what the arguments must not be ([`Need`]). So a program
//! with many foreign functions looks at each type once, and a type whose instances never end (`struct Nest[T](T v,
//! ?*Nest[[T]] next)`) has as few summaries as any other. The summaries of types that lead to each other are found
//! together, with a list of open work instead of recursion: a chain of types may be long.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use super::{ForeignTypes, Reach, parts};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// Type parameters, by index.
type Params = BTreeSet<u32>;

/// When a scope leads to a link that breaks the rule.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Need {
    /// always
    Link,
    /// if the argument for the parameter does, reached in this way
    Param(u32, Reach),
    /// if the arguments for all of these parameters are nothing but links
    OnlyLinks(Params),
}

/// The declaration of a struct, enum or `ext` type reached in one way, or a type that was asked for.
#[derive(Default)]
struct Scope {
    needs: Vec<Need>,
    /// the scopes with an instance of this one, and its arguments there
    users: Vec<(usize, Rc<[TyId]>)>,
}

/// Work that is left to do.
enum Open {
    Visit { scope: usize, ty: TyId, reach: Reach },
    Add { scope: usize, need: Need },
}

/// The summaries found so far.
#[derive(Default)]
pub struct Summaries {
    scopes: Vec<Scope>,
    declarations: HashMap<(DefId, Reach), usize>,
    asked: HashMap<(TyId, Reach), usize>,
    seen: HashSet<(usize, TyId, Reach)>,
    only_links: HashMap<DefId, Option<Params>>,
}

impl Summaries {
    /// Whether a value of the type `ty`, reached with `reach`, leads to a link that breaks the rule.
    pub(super) fn leads_to_link<W: ForeignTypes>(&mut self, world: &mut W, ty: TyId, reach: Reach) -> bool {
        let scope = match self.asked.get(&(ty, reach)) {
            Some(scope) => *scope,
            None => {
                let scope = self.new_scope();
                self.asked.insert((ty, reach), scope);
                self.complete(world, vec![Open::Visit { scope, ty, reach }]);
                scope
            }
        };
        self.scopes[scope].needs.contains(&Need::Link)
    }

    fn new_scope(&mut self) -> usize {
        self.scopes.push(Scope::default());
        self.scopes.len() - 1
    }

    fn complete<W: ForeignTypes>(&mut self, world: &mut W, mut open: Vec<Open>) {
        while let Some(work) = open.pop() {
            match work {
                Open::Visit { scope, ty, reach } => {
                    let ty = world.resolved(ty);
                    if self.seen.insert((scope, ty, reach)) {
                        self.visit(world, scope, ty, reach, &mut open);
                    }
                }
                Open::Add { scope, need } => {
                    if self.scopes[scope].needs.contains(&need) {
                        continue;
                    }
                    self.scopes[scope].needs.push(need.clone());
                    for i in 0..self.scopes[scope].users.len() {
                        let (user, args) = self.scopes[scope].users[i].clone();
                        open.extend(self.need_of_user(world, &need, user, &args));
                    }
                }
            }
        }
    }

    /// Looks at the type `ty` in the declaration `scope`.
    fn visit<W: ForeignTypes>(&mut self, world: &mut W, scope: usize, ty: TyId, reach: Reach, open: &mut Vec<Open>) {
        let kind = world.kind_of(ty);
        let inner = parts(world, &kind, reach);
        match kind {
            TyKind::Param { index, .. } => open.push(Open::Add { scope, need: Need::Param(index, reach) }),
            TyKind::Link { .. } | TyKind::Slice { .. } if reach.forbids_links() => {
                open.push(Open::Add { scope, need: Need::Link })
            }
            TyKind::Struct { def, args } | TyKind::Enum { def, args } if inner.is_empty() => {
                if reach.forbids_links() {
                    let need = self.only_links(world, ty).map(need_of_only_links);
                    open.extend(need.map(|need| Open::Add { scope, need }));
                }
                self.enter(world, scope, def, args, reach.members(), open);
            }
            TyKind::Ext { def, args } => self.enter(world, scope, def, args, reach, open),
            _ => open.extend(inner.into_iter().map(|(ty, reach)| Open::Visit { scope, ty, reach })),
        }
    }

    /// Notes that `scope` has the instance of `def` with the arguments `args`, whose members are reached with `reach`.
    fn enter<W: ForeignTypes>(
        &mut self,
        world: &mut W,
        scope: usize,
        def: DefId,
        args: Vec<TyId>,
        reach: Reach,
        open: &mut Vec<Open>,
    ) {
        let declaration = match self.declarations.get(&(def, reach)) {
            Some(declaration) => *declaration,
            None => {
                let new = self.new_scope();
                self.declarations.insert((def, reach), new);
                let members = world.declared_members(def).into_iter();
                open.extend(members.map(|ty| Open::Visit { scope: new, ty, reach }));
                new
            }
        };
        let args: Rc<[TyId]> = args.into();
        self.scopes[declaration].users.push((scope, args.clone()));
        for i in 0..self.scopes[declaration].needs.len() {
            let need = self.scopes[declaration].needs[i].clone();
            open.extend(self.need_of_user(world, &need, scope, &args));
        }
    }

    /// What the need of a declaration means for the scope `user`, which has an instance of it with the arguments
    /// `args`.
    fn need_of_user<W: ForeignTypes>(
        &mut self,
        world: &mut W,
        need: &Need,
        user: usize,
        args: &[TyId],
    ) -> Option<Open> {
        match need {
            Need::Link => Some(Open::Add { scope: user, need: Need::Link }),
            Need::Param(index, reach) => {
                args.get(*index as usize).map(|ty| Open::Visit { scope: user, ty: *ty, reach: *reach })
            }
            Need::OnlyLinks(params) => {
                let only = self.only_links_of_args(world, params, args)?;
                Some(Open::Add { scope: user, need: need_of_only_links(only) })
            }
        }
    }

    fn only_links_of_args<W: ForeignTypes>(&mut self, world: &mut W, params: &Params, args: &[TyId]) -> Option<Params> {
        let mut all = Params::new();
        for index in params {
            all.extend(self.only_links(world, *args.get(*index as usize)?)?);
        }
        Some(all)
    }

    /// Whether the values of `ty` are links and nothing else, also as the fields of a struct: `None` if not, else the
    /// type parameters whose arguments must be such types, too.
    pub(super) fn only_links<W: ForeignTypes>(&mut self, world: &mut W, ty: TyId) -> Option<Params> {
        let mut defs = Vec::new();
        defs_in_place(world, ty, &mut defs);
        defs.into_iter().for_each(|def| self.find_only_links(world, def));
        self.known_only_links(world, ty)
    }

    /// [`Self::only_links`] for a type whose definitions are all known.
    fn known_only_links<W: ForeignTypes>(&mut self, world: &mut W, ty: TyId) -> Option<Params> {
        let ty = world.resolved(ty);
        match world.kind_of(ty) {
            TyKind::Link { .. } | TyKind::Slice { .. } => Some(Params::new()),
            TyKind::Param { index, .. } => Some(Params::from([index])),
            TyKind::Array { elem: inner, .. } | TyKind::Optional(inner) | TyKind::Sync { inner, .. } => {
                self.known_only_links(world, inner)
            }
            TyKind::Tuple(elems) => self.all_only_links(world, &elems),
            TyKind::Struct { def, args } | TyKind::Ext { def, args } => {
                let params = self.only_links.get(&def).cloned().flatten()?;
                let args: Option<Vec<TyId>> = params.iter().map(|i| args.get(*i as usize).copied()).collect();
                self.all_only_links(world, &args?)
            }
            _ => None,
        }
    }

    fn all_only_links<W: ForeignTypes>(&mut self, world: &mut W, types: &[TyId]) -> Option<Params> {
        let mut all = Params::new();
        for ty in types {
            all.extend(self.known_only_links(world, *ty)?);
        }
        Some(all)
    }

    /// Finds out whether the struct or `ext` type `def` is made of links only, after those stored in its fields.
    fn find_only_links<W: ForeignTypes>(&mut self, world: &mut W, def: DefId) {
        if self.only_links.contains_key(&def) {
            return;
        }
        // (a type that contains itself is an error; it has no answer of its own)
        self.only_links.insert(def, None);
        let mut open = vec![def];
        while let Some(&def) = open.last() {
            let members = world.declared_members(def);
            let mut inner = Vec::new();
            members.iter().for_each(|m| defs_in_place(world, *m, &mut inner));
            if let Some(unknown) = inner.into_iter().find(|d| !self.only_links.contains_key(d)) {
                self.only_links.insert(unknown, None);
                open.push(unknown);
                continue;
            }
            let only = if members.is_empty() { None } else { self.all_only_links(world, &members) };
            self.only_links.insert(def, only);
            open.pop();
        }
    }
}

fn need_of_only_links(params: Params) -> Need {
    if params.is_empty() { Need::Link } else { Need::OnlyLinks(params) }
}

/// The structs and `ext` types whose values are stored in one of the type `ty`, except in their fields.
fn defs_in_place<W: ForeignTypes>(world: &mut W, ty: TyId, defs: &mut Vec<DefId>) {
    let ty = world.resolved(ty);
    match world.kind_of(ty) {
        TyKind::Array { elem: inner, .. } | TyKind::Optional(inner) | TyKind::Sync { inner, .. } => {
            defs_in_place(world, inner, defs)
        }
        TyKind::Tuple(elems) => elems.into_iter().for_each(|e| defs_in_place(world, e, defs)),
        TyKind::Struct { def, args } | TyKind::Ext { def, args } => {
            defs.push(def);
            args.into_iter().for_each(|a| defs_in_place(world, a, defs));
        }
        _ => {}
    }
}
