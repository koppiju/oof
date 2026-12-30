//! Links that foreign code could store or pass on
//! (`docs/language-reference/src/items/extern.md#links-behind-raw-pointers`). The program counts the links to an
//! object where oof code makes, copies and overwrites them. C code does none of this: a link that it writes is not
//! counted, the one it overwrites stays counted, and a function that it calls gives up a link that nobody counted. So
//! no type may lead C code to a place where it could store a link, and no function type that crosses the border has a
//! link among its parameters and results ([`Reach`] is the rule).
//!
//! The type checker applies it to the declarations of foreign and exported functions. Monomorphization applies it to
//! the conversions that read function pointers as other data, or the other way round: they are the way of a function to
//! C code and back, and generic code has one per instance.
//!
//! [`summaries`] decides whether a type leads to a link. It looks at every definition once, however many declarations
//! use it. Only for an error is the way to the link searched ([`find_link`]) and described ([`messages`]).

mod messages;
mod summaries;

use std::collections::HashSet;

use super::def::DefId;
use super::implements::TraitWorld;
use super::ty::{FloatTy, TyId, TyKind};
use crate::utils::diag::Label;

pub use self::summaries::Summaries;

/// How a pass reads and shows the types that C code gets.
pub trait ForeignTypes: TraitWorld {
    fn type_of(&mut self, kind: TyKind) -> TyId;
    /// The field or variant that each of [`TraitWorld::members`] belongs to.
    fn member_defs(&mut self, ty: TyId) -> Vec<DefId>;
    /// The types of the fields of the struct `def`, of the payloads of the enum `def`, or what the `ext` type `def`
    /// stands for, with the type parameters of `def`.
    fn declared_members(&self, def: DefId) -> Vec<TyId>;
    /// What is known from earlier questions.
    fn summaries(&mut self) -> &mut Summaries;
    fn show(&mut self, ty: TyId) -> String;
    fn name_of(&self, def: DefId) -> String;
    /// A label at the declaration of `def`.
    fn declared_at(&self, def: DefId, msg: String) -> Label;
}

/// Which way a value of a declared type goes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    /// The program gives it to C code.
    ToC,
    /// The program gets it from C code.
    FromC,
}

/// What C code can do with a value.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Access {
    /// read it, and follow the pointers in it
    Read,
    /// overwrite it as well
    Write,
    /// pass it to a function of the program, or return it from one of its own
    Pass,
}

/// How C code reaches a value of a type. The rule: it must not reach a link or slice that it can write or pass on.
///
/// - C code can write what lies behind a writable pointer, link, slice or owner, however deep it lies: arrays, tuples,
///   growable arrays, optionals, results, `ext` types and owners are stored like C structs.
/// - It does not write the links in the fields of a struct or enum, also in arrays, owners and growable arrays there. C
///   code may be there to write the other fields, so this is an obligation of the program (`unsafe.md`, "What foreign
///   code writes"). A struct with nothing but links has no other fields, so its links count. The pointers in a struct
///   are followed like all others.
/// - It passes on the parameters and the result of a function type, with all their parts that are stored in place.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Reach {
    access: Access,
    /// whether links are searched here: everywhere in a declaration, only inside function types in a conversion
    searched: bool,
}

impl Reach {
    fn with(self, access: Access) -> Reach {
        Reach { access, ..self }
    }

    /// What lies behind a pointer or link.
    fn behind(self, writable: bool) -> Reach {
        self.with(if writable { Access::Write } else { Access::Read })
    }

    /// The elements of an owner or growable array, which moves without them.
    fn owned(self, writable: bool) -> Reach {
        self.behind(writable || self.access == Access::Write)
    }

    /// The members of a struct or enum, unless they are nothing but links.
    fn members(self) -> Reach {
        if self.access == Access::Write { self.with(Access::Read) } else { self }
    }

    /// Whether a link here breaks the rule.
    fn forbids_links(self) -> bool {
        self.searched && self.access != Access::Read
    }
}

/// The types that values of the kind `kind` hold or lead to, and how C code reaches them. Structs, enums and `ext`
/// types have none here, as each user treats their members in its own way.
fn parts<W: ForeignTypes>(world: &mut W, kind: &TyKind, reach: Reach) -> Vec<(TyId, Reach)> {
    match kind {
        TyKind::Raw { mutable, own, target } => vec![(*target, reach.behind(*mutable || *own))],
        TyKind::Link { mutable, target } | TyKind::Slice { mutable, elem: target } => {
            vec![(*target, reach.behind(*mutable))]
        }
        TyKind::Owner { mutable, target } => vec![(*target, reach.owned(*mutable))],
        TyKind::Buffer(elem) => vec![(*elem, reach.owned(false))],
        TyKind::Sync { writable: true, inner } => vec![(*inner, reach.with(Access::Write))],
        TyKind::Fn(f) => {
            let passed = Reach { access: Access::Pass, searched: true };
            f.params.iter().copied().chain([f.ret]).chain(f.error_ty).map(|t| (t, passed)).collect()
        }
        TyKind::EnumSet(set) => {
            let enums: Vec<TyId> = set.atoms.iter().map(|a| world.enum_ty(*a)).collect();
            set.values.iter().copied().chain(enums).map(|t| (t, reach)).collect()
        }
        TyKind::Enum { def, args } if Some(*def) == world.lang().result => args.iter().map(|t| (*t, reach)).collect(),
        TyKind::Struct { .. } | TyKind::Enum { .. } | TyKind::Ext { .. } => Vec::new(),
        other => other.components().into_iter().map(|t| (t, reach)).collect(),
    }
}

/// `kind` with the types `new` in place of its [`parts`].
fn with_parts(kind: TyKind, new: Vec<TyId>) -> TyKind {
    let mut new = new.into_iter();
    let mut next = || new.next().expect("one type for each part");
    match kind {
        TyKind::Raw { mutable, own, .. } => TyKind::Raw { mutable, own, target: next() },
        TyKind::Link { mutable, .. } => TyKind::Link { mutable, target: next() },
        TyKind::Slice { mutable, .. } => TyKind::Slice { mutable, elem: next() },
        TyKind::Owner { mutable, .. } => TyKind::Owner { mutable, target: next() },
        TyKind::Buffer(_) => TyKind::Buffer(next()),
        TyKind::Sync { writable, .. } => TyKind::Sync { writable, inner: next() },
        TyKind::Array { len, .. } => TyKind::Array { elem: next(), len },
        TyKind::Optional(_) => TyKind::Optional(next()),
        TyKind::Future(_) => TyKind::Future(next()),
        TyKind::Tuple(elems) => TyKind::Tuple(elems.with_elems(elems.iter().map(|_| next()).collect())),
        TyKind::Result { .. } => TyKind::Result { ok: next(), err: next() },
        TyKind::Enum { def, args } => TyKind::Enum { def, args: args.iter().map(|_| next()).collect() },
        TyKind::EnumSet(mut set) => {
            set.values.iter_mut().for_each(|v| *v = next());
            TyKind::EnumSet(set)
        }
        TyKind::Fn(mut f) => {
            f.params.iter_mut().chain([&mut f.ret]).chain(&mut f.error_ty).for_each(|t| *t = next());
            TyKind::Fn(f)
        }
        other => other,
    }
}

/// A link that breaks the rule.
pub struct ForeignLink {
    /// the type of its place as written: a link, an optional link, a slice, or an `ext` type of one
    place: TyId,
    link: LinkKind,
    /// whether C code passes the link on, rather than storing one
    passed: bool,
    /// what leads to the place, from the inside out
    through: Vec<Step>,
    /// the declared type with raw pointers in place of the links
    instead: TyId,
}

#[derive(Clone, Copy)]
enum LinkKind {
    Link { mutable: bool, optional: bool, target: TyId },
    Slice { elem: TyId },
}

/// A step from a type to one of its parts that an error shows.
#[derive(Clone, Copy)]
enum Step {
    /// to a field or variant, whose type is that without links
    Member { def: DefId, instead: TyId },
    /// from a function type to the parameter or result `part`, which is `instead` without links
    Function { ty: TyId, part: TyId, instead: TyId },
    /// from an `ext` type to what it stands for
    Ext { ty: TyId, def: DefId, repr: TyId },
}

/// The first link that breaks the rule for a value of the type `ty` in a declaration.
///
/// An owning raw pointer that C code gets hands the memory over: the program does not see what C code writes there.
pub fn link_for_c<W: ForeignTypes>(world: &mut W, ty: TyId, direction: Direction) -> Option<ForeignLink> {
    let reach = Reach { access: Access::Read, searched: true };
    if let (TyKind::Raw { own: true, target, .. }, Direction::ToC) = (world.kind_of(ty), direction) {
        let mut link = leads_to_link(world, target, reach).then(|| find_link(world, target, reach)).flatten()?;
        link.instead = world.type_of(TyKind::Raw { mutable: true, own: true, target: link.instead });
        return Some(link);
    }
    leads_to_link(world, ty, reach).then(|| find_link(world, ty, reach)).flatten()
}

/// The same for the function pointers that a conversion from `from` to `to` lets the program exchange with C code.
/// Raw pointers are the only values that cross the border and lead to function pointers. So a program that gives C
/// code a function reads the function pointer as other data (`h as #Handler as #usize`), and one that gets a function
/// does the opposite. A conversion from or to a pointer to bytes (`#u8`) is allowed, since a program allocates and
/// frees a table of handlers this way. So is one to `usize`, which compares addresses.
pub fn function_link_for_c<W: ForeignTypes>(world: &mut W, from: TyId, to: TyId) -> Option<ForeignLink> {
    let (TyKind::Raw { target: a, .. }, TyKind::Raw { target: b, .. }) = (world.kind_of(from), world.kind_of(to))
    else {
        return None;
    };
    if is_smaller_than_address(world, a) || is_smaller_than_address(world, b) {
        return None;
    }
    let reach = Reach { access: Access::Read, searched: false };
    match (leads_to_link(world, from, reach), leads_to_link(world, to, reach)) {
        (true, false) => find_link(world, from, reach),
        (false, true) => find_link(world, to, reach),
        (true, true) if !share_place(world, a, b) => find_link(world, from, reach),
        // the program changes the view of its own function pointers, or there are none
        _ => None,
    }
}

/// Whether a pointer to one of the types `a` and `b` that is read as a pointer to the other one finds every function
/// pointer where it was: they are the same type or arrays of it, or one is what the other begins with.
fn share_place<W: ForeignTypes>(world: &mut W, a: TyId, b: TyId) -> bool {
    element(world, a) == element(world, b) || begins_with(world, a, b) || begins_with(world, b, a)
}

/// The type of the elements of `ty` if it is an array, also of arrays, or [`unwrapped`] `ty`.
fn element<W: ForeignTypes>(world: &mut W, ty: TyId) -> TyId {
    let mut ty = unwrapped(world, ty);
    while let TyKind::Array { elem, .. } = world.kind_of(ty) {
        ty = unwrapped(world, elem);
    }
    ty
}

/// Whether the values of `whole` begin with a value of `part`.
fn begins_with<W: ForeignTypes>(world: &mut W, whole: TyId, part: TyId) -> bool {
    let (part, mut first) = (unwrapped(world, part), unwrapped(world, whole));
    while first != part {
        let inner = match world.kind_of(first) {
            TyKind::Array { elem, .. } => Some(elem),
            TyKind::Tuple(elems) => elems.first().copied(),
            TyKind::Struct { .. } => world.members(first).first().copied(),
            _ => None,
        };
        match inner {
            Some(inner) => first = unwrapped(world, inner),
            None => return false,
        }
    }
    true
}

/// `ty` without the `ext` types and the structs with one field around it, which are stored like what is in them.
fn unwrapped<W: ForeignTypes>(world: &mut W, ty: TyId) -> TyId {
    let mut ty = represented(world, ty);
    while let (TyKind::Struct { .. }, &[field]) = (world.kind_of(ty), &world.members(ty)[..]) {
        ty = represented(world, field);
    }
    ty
}

/// Whether the values of `ty` are numbers that cannot hold an address, such as bytes.
fn is_smaller_than_address<W: ForeignTypes>(world: &mut W, ty: TyId) -> bool {
    let ty = represented(world, ty);
    match world.kind_of(ty) {
        TyKind::Int(it) => it.bits() < 64,
        TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Float(FloatTy::F32) => true,
        _ => false,
    }
}

fn leads_to_link<W: ForeignTypes>(world: &mut W, ty: TyId, reach: Reach) -> bool {
    let mut summaries = std::mem::take(world.summaries());
    let leads = summaries.leads_to_link(world, ty, reach);
    *world.summaries() = summaries;
    leads
}

/// Whether the values of `ty` are links and nothing else ([`Summaries::only_links`]).
fn is_only_links<W: ForeignTypes>(world: &mut W, ty: TyId) -> bool {
    let mut summaries = std::mem::take(world.summaries());
    let only = summaries.only_links(world, ty);
    *world.summaries() = summaries;
    only.is_some_and(|params| params.is_empty())
}

/// `ty`, or what it is made of if it is an `ext` type.
fn represented<W: ForeignTypes>(world: &mut W, ty: TyId) -> TyId {
    let mut ty = world.resolved(ty);
    while let Some(repr) = world.ext_repr(ty) {
        ty = world.resolved(repr);
    }
    ty
}

/// The link or slice that `ty` is, also as an optional one or an `ext` type.
fn link_at<W: ForeignTypes>(world: &mut W, ty: TyId) -> Option<LinkKind> {
    let value = represented(world, ty);
    let (link, optional) = match world.kind_of(value) {
        TyKind::Optional(inner) => (represented(world, inner), true),
        _ => (value, false),
    };
    match world.kind_of(link) {
        TyKind::Link { mutable, target } => Some(LinkKind::Link { mutable, optional, target }),
        TyKind::Slice { elem, .. } => Some(LinkKind::Slice { elem }),
        _ => None,
    }
}

/// A type met on the way to a link.
struct Visit {
    ty: TyId,
    reach: Reach,
    /// the visit that led here, and the step from there that an error shows
    from: Option<(usize, Option<Step>)>,
}

/// The nearest link that breaks the rule, starting from `ty`. There is one ([`leads_to_link`]), so the search ends
/// also if the instances of a generic type never do.
fn find_link<W: ForeignTypes>(world: &mut W, ty: TyId, reach: Reach) -> Option<ForeignLink> {
    let instead = without_links(world, ty, reach);
    let mut visits = vec![Visit { ty, reach, from: None }];
    let mut seen = HashSet::from([(ty, reach)]);
    let mut next = 0;
    while let Some(&Visit { ty, reach, .. }) = visits.get(next) {
        let ty = world.resolved(ty);
        if let (true, Some(link)) = (reach.forbids_links(), link_at(world, ty)) {
            let mut through = Vec::new();
            if let TyKind::Ext { def, .. } = world.kind_of(ty) {
                through.push(Step::Ext { ty, def, repr: represented(world, ty) });
            }
            let mut from = visits[next].from;
            while let Some((visit, step)) = from {
                through.extend(step);
                from = visits[visit].from;
            }
            return Some(ForeignLink { place: ty, link, passed: reach.access == Access::Pass, through, instead });
        }
        for (part, reach, step) in steps(world, ty, reach) {
            if seen.insert((part, reach)) {
                visits.push(Visit { ty: part, reach, from: Some((next, step)) });
            }
        }
        next += 1;
    }
    None
}

/// The types that `ty` leads to, with the steps to them.
fn steps<W: ForeignTypes>(world: &mut W, ty: TyId, reach: Reach) -> Vec<(TyId, Reach, Option<Step>)> {
    let kind = world.kind_of(ty);
    let parts = parts(world, &kind, reach);
    match kind {
        TyKind::Struct { .. } | TyKind::Enum { .. } if parts.is_empty() => {
            let only_links = reach.forbids_links() && is_only_links(world, ty);
            let reach = if only_links { reach } else { reach.members() };
            let (defs, members) = (world.member_defs(ty), world.members(ty));
            let member = |(def, member)| {
                let instead = without_links(world, member, reach);
                (member, reach, Some(Step::Member { def, instead }))
            };
            defs.into_iter().zip(members).map(member).collect()
        }
        TyKind::Ext { def, .. } => {
            let repr = world.ext_repr(ty);
            repr.map(|repr| (repr, reach, Some(Step::Ext { ty, def, repr }))).into_iter().collect()
        }
        TyKind::Fn(_) => {
            let step = |(part, reach)| {
                let instead = without_links(world, part, reach);
                (part, reach, Some(Step::Function { ty, part, instead }))
            };
            parts.into_iter().map(step).collect()
        }
        _ => parts.into_iter().map(|(part, reach)| (part, reach, None)).collect(),
    }
}

/// The type `ty` with a raw pointer in place of every link that breaks the rule. The members of structs and enums stay
/// as they are, and so do slices: no single raw pointer takes the place of a slice.
fn without_links<W: ForeignTypes>(world: &mut W, ty: TyId, reach: Reach) -> TyId {
    let ty = world.resolved(ty);
    if let (true, Some(LinkKind::Link { mutable, target, .. })) = (reach.forbids_links(), link_at(world, ty)) {
        let target = without_links(world, target, reach.behind(mutable));
        return world.type_of(TyKind::Raw { mutable, own: false, target });
    }
    let value = represented(world, ty);
    let kind = world.kind_of(value);
    let old = parts(world, &kind, reach);
    let new: Vec<TyId> = old.iter().map(|(part, reach)| without_links(world, *part, *reach)).collect();
    if old.iter().zip(&new).all(|((old, _), new)| world.resolved(*old) == *new) {
        return ty;
    }
    world.type_of(with_parts(kind, new))
}
