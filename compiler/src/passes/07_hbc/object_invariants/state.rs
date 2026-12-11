//! The symbolic state of one window of the invariant check ([`super::window`]): the objects the path has named, what
//! is known about their fields at the start of the window and now, and the values of the locals.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::{Candidate, Candidates, Fact, FieldIs, FieldRef, IxFact, Rel, View};
use crate::datastructures::ir::mir::Local;
use crate::datastructures::types::def::DefId;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::local_map::{LocalMap, LocalSet};

/// A part of a state that the copies of the state share until one of them writes it (copy on write): a state is
/// copied before every statement, and a statement changes few of its parts.
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Shared<T>(Rc<T>);

impl<T> Shared<T> {
    pub(super) fn new(value: T) -> Shared<T> {
        Shared(Rc::new(value))
    }

    /// Whether the two are one part, shared: neither was written since one was copied from the other.
    pub(super) fn shares(&self, other: &Shared<T>) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

/// (The writes of sets and maps that most often change nothing leave a shared part shared then.)
impl<T: Ord + Clone> Shared<BTreeSet<T>> {
    pub(super) fn insert(&mut self, value: T) -> bool {
        !self.0.contains(&value) && Rc::make_mut(&mut self.0).insert(value)
    }

    pub(super) fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        for value in values {
            self.insert(value);
        }
    }
}

impl<T: Clone + PartialEq> Shared<LocalMap<T>> {
    pub(super) fn insert(&mut self, l: Local, value: T) {
        if self.0.get(&l) != Some(&value) {
            Rc::make_mut(&mut self.0).insert(l, value);
        }
    }

    pub(super) fn remove(&mut self, l: &Local) -> Option<T> {
        self.0.contains_key(l).then(|| Rc::make_mut(&mut self.0).remove(l)).flatten()
    }
}

impl Shared<LocalSet> {
    pub(super) fn insert(&mut self, l: Local) -> bool {
        !self.0.contains(&l) && Rc::make_mut(&mut self.0).insert(l)
    }

    pub(super) fn remove(&mut self, l: &Local) -> bool {
        self.0.contains(l) && Rc::make_mut(&mut self.0).remove(l)
    }
}

impl<K: Ord + Clone, T: Clone + PartialEq> Shared<BTreeMap<K, T>> {
    pub(super) fn insert(&mut self, key: K, value: T) -> Option<T> {
        match self.0.get(&key) {
            Some(old) if *old == value => Some(value),
            _ => Rc::make_mut(&mut self.0).insert(key, value),
        }
    }

    pub(super) fn remove(&mut self, key: &K) -> Option<T> {
        self.0.contains_key(key).then(|| Rc::make_mut(&mut self.0).remove(key)).flatten()
    }
}

impl<T> std::ops::Deref for Shared<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> std::ops::DerefMut for Shared<T> {
    /// Copies the part first if another state shares it.
    fn deref_mut(&mut self) -> &mut T {
        Rc::make_mut(&mut self.0)
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Shared<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl<T> From<T> for Shared<T> {
    fn from(value: T) -> Shared<T> {
        Shared::new(value)
    }
}

impl<'a, T> IntoIterator for &'a Shared<T>
where
    &'a T: IntoIterator,
{
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        (**self).into_iter()
    }
}

impl<'a, T: Clone> IntoIterator for &'a mut Shared<T>
where
    &'a mut T: IntoIterator,
{
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        (&mut **self).into_iter()
    }
}

impl<T, A> FromIterator<A> for Shared<T>
where
    T: FromIterator<A>,
{
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Shared<T> {
        Shared::new(iter.into_iter().collect())
    }
}

/// An object named by the path (index into [`State::objs`]).
pub(super) type Sym = usize;

/// A symbolic value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum V {
    /// anything
    Unknown,
    /// the optional is `none`
    None,
    /// not `none`; what it holds is not followed
    Some,
    /// a link or owner of the object (also as the payload of an optional)
    Ptr(Sym),
    /// the struct value that is the object
    Agg(Sym),
    /// a link to storage that holds no struct: a variable, or a field of an object
    At(Slot),
    /// a growable array of owners (index into [`State::bufs`]): the value moves like the array does
    Buf(usize),
    /// a link to an element, or a slice of the elements, of the array
    Elem(usize),

    Bool(bool),
    /// a scalar the path has named ([`Nums`]): the value of a scalar field or variable, which the path may know to
    /// be equal to or different from other named scalars
    Num(u32),
    /// an optional scalar that is not `none`, with its payload (the position a search returns)
    SomeNum(u32),
    /// the value of an index field (index into [`State::ixs`]): it stays with its holder
    Ix(usize),
    /// a link to a bucket of the index (or to the array of a flat index), or a read-only slice of all of it
    Bucket(usize, Bkt),
}

impl V {
    /// Whether the value is known not to be `none`.
    pub(super) fn is_some(self) -> bool {
        matches!(self, V::Some | V::Ptr(_) | V::Agg(_) | V::At(_) | V::Buf(_) | V::Elem(_) | V::Ix(_) | V::Bucket(..) | V::SomeNum(_))
    }
}

/// A bucket of an index ([`Ix`]): the scalar that is its position in the array of buckets, or `None` for the one
/// array of a flat index.
pub(super) type Bkt = Option<u32>;

/// What the path knows about the index field of a named object ([`super::index`]): the elements it has read, the
/// links stored and taken out in this window, and facts about keys. The elements it had at the start of the window
/// satisfy the invariants of the field that are assumed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Ix {
    /// the index field ([`super::index::Indexes::fields`])
    pub field: usize,
    pub holder: Sym,
    /// the elements at the start of the window may still be there: the holder existed at the start (a new holder,
    /// or one whose buckets were all emptied, has the stored links only)
    pub from_start: bool,
    /// `(bucket, position, object)`: elements the path has read, as long as their bucket keeps its order
    pub reads: Vec<(Bkt, u32, Sym)>,
    /// the links stored in this window
    pub added: Vec<IxAdd>,
    /// `(bucket, object)`: the links taken out in this window
    pub removed: Vec<(Bkt, Sym)>,
    /// the buckets replaced by empty arrays in this window (a flat index: `None`, the whole array)
    pub emptied: Vec<Bkt>,
    /// every bucket at a position below this scalar is empty (a loop that empties the buckets in order)
    pub emptied_below: Option<u32>,
    /// `(key field, key, bucket)`: no element of the bucket (`None`: of the whole index) links to an object whose
    /// key field holds `key`
    pub absent: Vec<(u32, u32, Bkt)>,
    /// `(bucket, counter, key field, key)`: no element of the bucket at a position below `counter` links to an
    /// object whose key field holds `key` (a search loop)
    pub scanned: Vec<(Bkt, u32, u32, u32)>,
    /// `(bucket, length)`: the number of elements of a bucket, while it is unchanged
    pub lens: Vec<(Bkt, u32)>,
    /// (nested) the number of buckets, which never changes
    pub outer: Option<u32>,
    /// the index was written in a way the state does not follow
    pub tainted: bool,
    /// objects that a link of the index pointed to at the start of the window (known from an
    /// [`super::Candidate::ElemMirror`] partner): such an object is in the index now unless a link to it was taken out
    pub held_at_start: Vec<Sym>,
}

/// A link stored into an index in the current window ([`Ix::added`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct IxAdd {
    pub bucket: Bkt,
    pub obj: Sym,
    /// the placement functions of the field ([`super::Candidate::ElemPlaced`]) that put the key of `obj` into this
    /// bucket
    pub placed: Vec<DefId>,
    /// the key fields ([`super::Candidate::ElemDistinct`]) whose value in `obj` no other element of the bucket had
    /// when the link was stored
    pub fresh: Vec<u32>,
}

impl Ix {
    /// The index of a holder: `from_start` if it existed at the start of the window.
    pub(super) fn new(field: usize, holder: Sym, from_start: bool) -> Ix {
        Ix {
            field,
            holder,
            from_start,
            reads: Vec::new(),
            added: Vec::new(),
            removed: Vec::new(),
            emptied: Vec::new(),
            emptied_below: None,
            absent: Vec::new(),
            scanned: Vec::new(),
            lens: Vec::new(),
            outer: None,
            tainted: false,
            held_at_start: Vec::new(),
        }
    }
}

/// Where an object comes from, which decides what it may be equal to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// built or allocated in this window: different from every object that existed at its start
    New,
    /// existed at the start of the window (the target of a parameter, a local, the target of an untouched field)
    Old,
    /// found in storage the state does not model: it existed at the start, or is a new object that escaped there
    Any,
}

#[derive(Debug, Clone)]
pub(super) struct Obj {
    /// its struct type
    pub ty: TyId,
    pub kind: Kind,
    /// a link or owner of it (or the value itself) was stored where the state does not follow it
    pub escaped: bool,
    /// destroyed in this window
    pub dead: bool,
    /// the local whose frame storage holds it, for objects first named as a local
    pub home: Option<Local>,
    /// how the source names it, if it does
    pub name: Option<String>,
    /// at the start of the window an owner in a variable of this function held it: no object owned it
    pub rooted: bool,
    /// an owner of it was moved in this window (out of a field, an element or a variable): what held it at the
    /// start may no longer hold it
    pub moved: bool,
    /// it was passed to this window: the value of a parameter at the entry, or the result of the call the window
    /// starts behind. A `Detached` invariant does not speak about it at that sync point ([`Pending::assume_transit`])
    pub transit: bool,
    /// For a link class with an `OwnedOrFree` invariant, if known: the named objects whose link of that class may
    /// have pointed to this object at the start of the window — no other object's did. Known of objects that no
    /// object held at the start (a call result, a variable that held an owner over a call), from the facts the
    /// window starts with ([`Carried::LinkedFrom`])
    pub linked_from: BTreeMap<FieldRef, Vec<Sym>>,
    /// field values at the start of the window, as far as known (shared with the copies of the object, which
    /// seldom differ in it: [`StartPart::matches`])
    pub init: Shared<BTreeMap<u32, V>>,
    /// field values written in this window
    pub cur: BTreeMap<u32, V>,
}

/// A growable array of owners of struct objects (`[*mut T]`), as far as the path knows its elements. An array that
/// is the value of a field of an object makes that object the owner of its elements; an array in a variable does
/// not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Buf {
    /// the struct of the objects the elements own
    pub ty: TyId,
    /// the field whose value the array was at the start of the window, if it was one
    pub start_of: Option<(Sym, u32)>,
    /// every element is in `now` (a new array, or one that was seen to be empty)
    pub all_known: bool,
    /// the named objects that are elements now
    pub now: Vec<Sym>,
    /// the named objects that were elements at the start of the window
    pub start: Vec<Sym>,
    /// an owner the state does not know was stored as an element in this window
    pub tainted: bool,
    /// `(position, object)`: the elements read at known positions, as long as the array keeps its order
    pub reads: Vec<(u32, Sym)>,
    /// the number of elements, while the path knows it
    pub len: Option<u32>,
    /// `(counter, key field, key)`: no element at a position below `counter` owns an object whose key field holds
    /// `key` (a search loop), as long as the array keeps its order
    pub scanned: Vec<(u32, u32, u32)>,
    /// `(object, key fields)`: the objects stored in this window, with the key fields whose value no element had
    /// when it was stored ([`super::Candidate::ArrDistinct`])
    pub fresh: Vec<(Sym, Vec<u32>)>,
}

impl Buf {
    /// An array of owners of `ty` objects of which nothing is known yet (or, `all_known`, which is empty).
    pub(super) fn new(ty: TyId, start_of: Option<(Sym, u32)>, all_known: bool) -> Buf {
        Buf {
            ty,
            start_of,
            all_known,
            now: Vec::new(),
            start: Vec::new(),
            tainted: false,
            reads: Vec::new(),
            len: None,
            scanned: Vec::new(),
            fresh: Vec::new(),
        }
    }

    /// The order of the elements changed (or an element was stored at a position the path does not know): what
    /// depends on positions and on the length is forgotten.
    pub(super) fn reordered(&mut self) {
        self.reads.clear();
        self.scanned.clear();
        self.len = None;
    }
}

/// The scalars a path has named ([`V::Num`]) and what it knows of them: which are equal (one class), which differ,
/// which are constants. Two scalars the path knows nothing about may or may not be equal.
///
/// Copy on write: a state is copied before every statement, and few statements name a scalar or learn about one,
/// so the copies share what they know until one of them learns more.
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Nums(Rc<Scalars>);

impl std::fmt::Debug for Nums {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl Nums {
    /// A scalar nothing is known about.
    pub(super) fn fresh(&mut self) -> u32 {
        Rc::make_mut(&mut self.0).fresh()
    }

    /// The scalar with the given value.
    pub(super) fn constant(&mut self, value: u128) -> u32 {
        match self.0.named_constant(value) {
            Some(n) => n,
            None => Rc::make_mut(&mut self.0).constant(value),
        }
    }

    /// Whether the scalar is known to have the value.
    pub(super) fn is(&self, n: u32, value: u128) -> bool {
        self.0.is(n, value)
    }

    /// Whether the two scalars are equal, if the path knows.
    pub(super) fn equal(&self, a: u32, b: u32) -> Option<bool> {
        self.0.equal(a, b)
    }

    /// Records that the two scalars are equal. `false` if they are known to differ.
    pub(super) fn equate(&mut self, a: u32, b: u32) -> bool {
        match self.0.equal(a, b) {
            Some(known) => known,
            None => Rc::make_mut(&mut self.0).equate(a, b),
        }
    }

    /// The scalar that is the term `op(args)`: the one named before for equal arguments, or a new one.
    pub(super) fn term(&mut self, op: Op, args: Vec<u32>) -> u32 {
        match self.0.find(op, &args) {
            Some(r) => r,
            None => Rc::make_mut(&mut self.0).term(op, args),
        }
    }

    /// The scalar of the term `op(args)`, if the path has named it.
    pub(super) fn find(&self, op: Op, args: &[u32]) -> Option<u32> {
        self.0.find(op, args)
    }

    /// The scalar `c - 1`, if the path has named `c` as `succ` of one.
    pub(super) fn pred(&self, c: u32) -> Option<u32> {
        self.0.pred(c)
    }

    /// Whether `a < b`, if the path knows.
    pub(super) fn below(&self, a: u32, b: u32) -> Option<bool> {
        self.0.below(a, b)
    }

    /// Records whether `a < b`. `false` if the path knows otherwise.
    pub(super) fn order(&mut self, a: u32, b: u32, below: bool) -> bool {
        match self.0.below(a, b) {
            Some(known) => known == below,
            None => Rc::make_mut(&mut self.0).order(a, b, below),
        }
    }

    /// Records that the two scalars differ. `false` if they are known to be equal.
    pub(super) fn separate(&mut self, a: u32, b: u32) -> bool {
        match self.0.equal(a, b) {
            Some(known) => !known,
            None => Rc::make_mut(&mut self.0).separate(a, b),
        }
    }
}

/// What [`Nums`] knows.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Scalars {
    /// the class of each scalar: a scalar that is its own parent stands for its class
    parent: Vec<u32>,
    /// pairs of classes that are known to differ
    differ: BTreeSet<(u32, u32)>,
    /// the classes with a known value
    constant: BTreeMap<u32, u128>,
    /// `(operation, arguments, result)`: scalars that are terms of other scalars. Terms of equal arguments are
    /// equal ([`Scalars::close`])
    terms: Vec<(Op, Vec<u32>, u32)>,
    /// pairs of classes `(a, b)` with `a < b`
    less: BTreeSet<(u32, u32)>,
    /// pairs of classes `(a, b)` with `a >= b`
    not_less: BTreeSet<(u32, u32)>,
}

/// An operation whose result the path names as a term of its arguments ([`Nums::term`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Op {
    /// `a + 1`
    Succ,
    /// the result of a stable function ([`super::index::Indexes::stable`]); an object argument is the scalar
    /// [`State::ident`] stands for
    Call(DefId),
}

impl Scalars {
    fn fresh(&mut self) -> u32 {
        self.parent.push(self.parent.len() as u32);
        self.parent.len() as u32 - 1
    }

    /// The scalar named before with the given value.
    fn named_constant(&self, value: u128) -> Option<u32> {
        self.constant.iter().find(|(_, v)| **v == value).map(|(n, _)| *n)
    }

    fn constant(&mut self, value: u128) -> u32 {
        if let Some(n) = self.named_constant(value) {
            return n;
        }
        let n = self.fresh();
        self.constant.insert(n, value);
        n
    }

    fn is(&self, n: u32, value: u128) -> bool {
        self.constant.get(&self.class(n)) == Some(&value)
    }

    fn class(&self, mut n: u32) -> u32 {
        while self.parent[n as usize] != n {
            n = self.parent[n as usize];
        }
        n
    }

    fn equal(&self, a: u32, b: u32) -> Option<bool> {
        let (a, b) = (self.class(a), self.class(b));
        if a == b {
            return Some(true);
        }
        let apart = self.differ.iter().any(|(x, y)| {
            let (x, y) = (self.class(*x), self.class(*y));
            (x, y) == (a, b) || (x, y) == (b, a)
        });
        let constants = matches!((self.constant.get(&a), self.constant.get(&b)), (Some(x), Some(y)) if x != y);
        (apart || constants).then_some(false)
    }

    fn equate(&mut self, a: u32, b: u32) -> bool {
        match self.equal(a, b) {
            Some(known) => known,
            None => {
                let (a, b) = (self.class(a), self.class(b));
                self.parent[b as usize] = a;
                if let Some(value) = self.constant.remove(&b) {
                    self.constant.insert(a, value);
                }
                self.close()
            }
        }
    }

    /// Makes terms of equal arguments equal (congruence), and checks the order facts. `false` if that contradicts
    /// what is known.
    fn close(&mut self) -> bool {
        loop {
            let mut merge = None;
            'find: for (i, (op, args, r)) in self.terms.iter().enumerate() {
                for (op2, args2, r2) in &self.terms[..i] {
                    let same = op == op2 && args.len() == args2.len() && args.iter().zip(args2).all(|(x, y)| self.class(*x) == self.class(*y));
                    if same && self.class(*r) != self.class(*r2) {
                        merge = Some((*r, *r2));
                        break 'find;
                    }
                }
            }
            match merge {
                Some((a, b)) => match self.equal(a, b) {
                    Some(false) => return false,
                    _ => {
                        let (a, b) = (self.class(a), self.class(b));
                        self.parent[b as usize] = a;
                        if let Some(value) = self.constant.remove(&b) {
                            self.constant.insert(a, value);
                        }
                    }
                },
                None => break,
            }
        }
        // (a scalar is not below itself)
        let less: Vec<(u32, u32)> = self.less.iter().copied().collect();
        !less.iter().any(|(a, b)| self.class(*a) == self.class(*b) || self.not_less.iter().any(|(x, y)| self.class(*x) == self.class(*a) && self.class(*y) == self.class(*b)))
    }

    fn term(&mut self, op: Op, args: Vec<u32>) -> u32 {
        if let Some(r) = self.find(op, &args) {
            return r;
        }
        let r = self.fresh();
        if op == Op::Succ
            && let Some(value) = args.first().and_then(|a| self.constant.get(&self.class(*a)).copied())
        {
            self.constant.insert(r, value + 1);
        }
        self.terms.push((op, args, r));
        r
    }

    fn find(&self, op: Op, args: &[u32]) -> Option<u32> {
        let same = |a: &[u32]| a.len() == args.len() && a.iter().zip(args).all(|(x, y)| self.class(*x) == self.class(*y));
        self.terms.iter().find(|(o, a, _)| *o == op && same(a)).map(|(_, _, r)| *r)
    }

    fn pred(&self, c: u32) -> Option<u32> {
        let c = self.class(c);
        self.terms.iter().find(|(o, a, r)| *o == Op::Succ && self.class(*r) == c && a.len() == 1).map(|(_, a, _)| a[0])
    }

    fn below(&self, a: u32, b: u32) -> Option<bool> {
        let (a, b) = (self.class(a), self.class(b));
        let has = |set: &BTreeSet<(u32, u32)>| set.iter().any(|(x, y)| self.class(*x) == a && self.class(*y) == b);
        if has(&self.less) {
            return Some(true);
        }
        if has(&self.not_less) || a == b {
            return Some(false);
        }
        match (self.constant.get(&a), self.constant.get(&b)) {
            (Some(x), Some(y)) => Some(x < y),
            _ => None,
        }
    }

    fn order(&mut self, a: u32, b: u32, below: bool) -> bool {
        match self.below(a, b) {
            Some(known) => known == below,
            None => {
                let pair = (self.class(a), self.class(b));
                if below { self.less.insert(pair) } else { self.not_less.insert(pair) };
                true
            }
        }
    }

    fn separate(&mut self, a: u32, b: u32) -> bool {
        match self.equal(a, b) {
            Some(known) => !known,
            None => {
                self.differ.insert((self.class(a), self.class(b)));
                true
            }
        }
    }
}

/// What a window knows at its start beyond the invariants and the facts of the function ([`super::Fact`]): what the
/// path has established before the call the window starts behind, about objects that the locals named here denote
/// before and after it, and which the call cannot have changed ([`super::writes`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Carried {
    /// the field of the object the local denotes holds `none`
    FieldNone(Local, u32),
    /// `(obj, link, key, other)`: the pointer field `link` of the object the local `obj` denotes points to an object
    /// whose scalar field `key` differs from the value of the scalar local `other`
    KeyDiffers(Local, u32, u32, Local),
    /// `(obj, key, other)`: the scalar field `key` of the object the local `obj` points to equals the value of the
    /// scalar local `other`
    KeyIs(Local, u32, Local),
    /// no object holds the object the (owner) local points to, and the only objects whose link of the class may
    /// point to it are those the given locals denote
    LinkedFrom(Local, FieldRef, Vec<Local>),
    /// a fact about an index ([`IxFact::Absent`]) that the call cannot have changed
    Ix(IxFact),
    /// the two (link) locals point to the same object: the copy of a callee that is executed through names it
    /// again in its own parameter
    Same(Local, Local),
    /// `(obj, field, target)`: the pointer field of the object `obj` denotes points to the object the local `target`
    /// points to (the tail of a list is the entry a variable holds)
    FieldPtr(Local, u32, Local),
}

/// Storage the state models.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Slot {
    Local(Local),
    Field(Sym, u32),
}

/// What a window assumes at its start ([`State::pending`]), until the first statement of the window records it in
/// the state (`Exec::assume`).
#[derive(Debug, Clone, Default)]
pub(super) struct Pending {
    /// the facts about locals: the object the one points to is owned by the object the other denotes
    pub assume: Vec<Rel>,
    /// `(local, field)`: the object the local points to has `none` in the field
    pub assume_none: Vec<(Local, u32)>,
    /// The locals whose value is passed to this window — the parameters at the entry of the function, the result
    /// of the call the window starts behind — and may be an object with a `Detached` candidate: such an object is
    /// named at the start of the window and marked ([`Obj::transit`]).
    pub assume_transit: Vec<Local>,
    /// the facts about fields
    pub assume_fields: Vec<FieldIs>,
    /// the view through which the loop head the window starts at is seen
    pub assume_view: Option<View>,
    /// the facts the path has carried into this window
    pub assume_carried: Vec<Carried>,
    /// the facts about indexes
    pub assume_ix: Vec<IxFact>,
}

impl Pending {
    /// Whether nothing is left to record.
    pub(super) fn is_empty(&self) -> bool {
        self.assume.is_empty()
            && self.assume_none.is_empty()
            && self.assume_transit.is_empty()
            && self.assume_fields.is_empty()
            && self.assume_view.is_none()
            && self.assume_carried.is_empty()
            && self.assume_ix.is_empty()
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct State {
    /// (shared with the states the path was copied from until written: [`State::obj_mut`])
    pub objs: Shared<Vec<Rc<Obj>>>,
    /// the values of the locals; a local without an entry holds what it held at the start of the window
    pub locals: Shared<LocalMap<V>>,
    /// the parts that few statements write, shared as one ([`Rare`]): a state is copied before every statement
    pub rare: Shared<Rare>,
    /// the objects found in unmodelled storage by the statement being executed, in the order of their use (a
    /// statement is executed again after a case split)
    pub scratch: Vec<Sym>,
    /// the writes of the window to fields of structs, in the order of their execution, with the statement: for
    /// the report of a candidate the window does not re-establish. (A new object counts as a write to all fields
    /// of its struct: field `u32::MAX`.)
    pub writes: Shared<Vec<(FieldRef, Span)>>,
    /// the objects that are passed on at the sync point the window ends at (moved arguments of a call, the
    /// returned value): a `Detached` invariant does not speak about them there
    pub transit_out: Vec<Sym>,
    /// the view (as a fact) a window on the path to this point started with: what fails from here on may fail
    /// because that view is wrong. Kept from window to window.
    pub viewed: Option<Fact>,
    /// the locals that hold a value: assigned (or a parameter) and not moved out of, given up or dead since. Kept
    /// from window to window.
    pub holding: Shared<LocalSet>,
    /// the growable arrays of owners the path has named ([`V::Buf`])
    pub bufs: Shared<Vec<Shared<Buf>>>,
    /// the statement (block, index) before which the window was ended because it runs a destructor: it is not ended
    /// again when the statement is executed again after a case split
    pub synced_at: Option<(usize, usize)>,
    /// what the path knows of the scalars it has named
    pub nums: Nums,
    /// the scalars the statement being executed has named, with their slots (a statement is executed again after a
    /// case split, from the state before it)
    pub fresh_scalars: Vec<(Slot, u32)>,
    /// the index fields of named objects the path follows ([`V::Ix`])
    pub ixs: Shared<Vec<Shared<Ix>>>,
    /// the start part of a state that was found feasible, for states that copied it (most statements leave the
    /// start part as it is: [`StartPart`])
    pub feasible_start: Option<Rc<StartPart>>,
    /// the keyed part of a state that the candidates about keys found possible, for states that copied it
    /// ([`KeyedPart`])
    pub feasible_keyed: Option<Rc<KeyedPart>>,
    /// the block the path came from when it arrived at the block it is in (a quiet loop head tells its entry from a
    /// way round by it, [`super::through::Through::quiet_loops`])
    pub came_from: Option<usize>,
    /// a statement of the window has run: what is assumed now is no longer known of the start of the window
    pub started: bool,
}

/// The parts of a [`State`] that few statements write. They are shared as one part, so that copying a state, which
/// happens before every statement, copies one pointer for all of them; a write copies the group (pointers only) and
/// then the part written.
#[derive(Debug, Clone, Default)]
pub(super) struct Rare {
    /// ownership at the start of the window on ways no owner field of which was written since
    pub within: Shared<Vec<Within>>,
    /// ownership at the start of the window (every fact that was ever in `within`)
    pub within_start: Shared<Vec<Within>>,
    /// `(x, f)`: an owner field below `x` was written, so the target of the link in `x.f` (unwritten) may no longer
    /// be owned by `x`
    pub moved_below: Shared<BTreeSet<(Sym, u32)>>,
    /// candidates that a statement of the window has broken for objects the path cannot name
    pub violated: Shared<Vec<Candidate>>,
    /// slots a link to which was stored where the state does not follow it ([`State::lose`])
    pub lost: Shared<BTreeSet<Slot>>,
    /// what is assumed at the start of the window and not recorded yet
    pub pending: Shared<Pending>,
    /// The *cells* of the window, by the type of what they hold: storage without a struct that a link of unknown
    /// origin points to and that is neither a field of a struct nor a variable of this function (a variable of a
    /// caller, an element, a payload). Cell `k` is modelled as a variable behind the locals of the body
    /// ([`State::cell`]); an owner it held at the start of the window was owned by no object through a field.
    pub cells: Shared<Vec<TyId>>,
    /// the locals a link to which may exist that the state does not see: nothing is known about their values. At the
    /// start of a window these are the `exposed` locals and those a live holder links to (`linker`); a link that
    /// is created in the window adds its local.
    pub linked: Shared<BTreeSet<Local>>,
    /// holder → variable: the holder held a link to the variable when the window started, and holds it still if
    /// it was not written since
    pub linker: Shared<BTreeMap<Local, Local>>,
    /// the variables a link to which went where the state does not follow it for good: into an object, a cell, a
    /// call, or storage that is lost. Kept from window to window.
    pub exposed: Shared<BTreeSet<Local>>,
    /// The values stored in this window as elements of arrays the state does not know (through a link or a slice
    /// of unknown origin), with the struct type their owner type points to: the array may be a field of an object,
    /// which then owns the stored object.
    pub blind: Shared<Vec<(TyId, V)>>,
    /// the structs an object of which may have left its holder in this window without the state knowing which
    /// object it is: an owner (or an array of owners) that is not followed was moved out of storage that is no
    /// variable of the function
    pub unseen_free: Shared<BTreeSet<TyId>>,
    /// `(q, p)`: the object `p` was held by `q` at the start of the window — in an owner field, or as a struct in a
    /// field — and that field was written or moved out of since: `p`, with what it owns, may no longer be owned by
    /// the objects that owned `q`. An `OwnedOrFree` invariant asks at the end of the window where `p` is
    pub cuts: Shared<Vec<(Sym, Sym)>>,
    /// the scalar that stands for a named object as an argument of a term ([`Op::Call`])
    pub idents: Shared<BTreeMap<Sym, u32>>,
}

/// What the feasibility of a state depends on (`Window::feasible_start`): the objects — their types, whether a variable
/// held them, their fields at the start of the window —, the arrays of owners that were fields at the start, and
/// the ownership facts of the start.
#[derive(Debug)]
pub(super) struct StartPart {
    objs: Shared<Vec<Rc<Obj>>>,
    bufs: Vec<BufStart>,
    within_start: Shared<Vec<Within>>,
}

/// The start of an array of owners ([`Buf::start_of`], [`Buf::start`]).
#[derive(Debug)]
struct BufStart {
    start_of: Option<(Sym, u32)>,
    start: Vec<Sym>,
}

impl StartPart {
    pub(super) fn of(st: &State) -> StartPart {
        let bufs = st.bufs.iter().map(|b| BufStart { start_of: b.start_of, start: b.start.clone() }).collect();
        StartPart { objs: st.objs.clone(), bufs, within_start: st.rare.within_start.clone() }
    }

    /// Whether `st` has this start part. (An object this part shares with `st` is the same: every write to an
    /// object copies it while another state shares it, [`State::obj_mut`].)
    pub(super) fn matches(&self, st: &State) -> bool {
        let same_obj = |(a, b): (&Rc<Obj>, &Rc<Obj>)| {
            Rc::ptr_eq(a, b) || a.ty == b.ty && a.rooted == b.rooted && a.init == b.init
        };
        let same_buf = |(a, b): (&BufStart, &Shared<Buf>)| a.start_of == b.start_of && a.start == b.start;
        self.objs.len() == st.objs.len()
            && self.objs.iter().zip(&st.objs).all(same_obj)
            && self.bufs.len() == st.bufs.len()
            && self.bufs.iter().zip(&st.bufs).all(same_buf)
            && self.within_start == st.rare.within_start
    }
}

/// What the candidates about keys look at to tell whether a state is possible (`Window::feasible_keyed`): the
/// objects, the arrays of owners, the indexes and the scalars. The parts are shared with the state they are taken
/// of, so a state has this part exactly while it has written none of them.
#[derive(Debug)]
pub(super) struct KeyedPart {
    objs: Shared<Vec<Rc<Obj>>>,
    bufs: Shared<Vec<Shared<Buf>>>,
    ixs: Shared<Vec<Shared<Ix>>>,
    nums: Nums,
}

impl KeyedPart {
    pub(super) fn of(st: &State) -> KeyedPart {
        KeyedPart { objs: st.objs.clone(), bufs: st.bufs.clone(), ixs: st.ixs.clone(), nums: st.nums.clone() }
    }

    /// Whether `st` still shares every part.
    pub(super) fn matches(&self, st: &State) -> bool {
        self.objs.shares(&st.objs) && self.bufs.shares(&st.bufs) && self.ixs.shares(&st.ixs) && Rc::ptr_eq(&self.nums.0, &st.nums.0)
    }
}

impl State {
    /// The state a window starts in: nothing is known but which locals hold a value.
    pub(super) fn start(holding: LocalSet, linked: BTreeSet<Local>) -> State {
        let lost = linked.iter().map(|l| Slot::Local(*l)).collect();
        let rare = Rare { linked: linked.into(), lost, ..Rare::default() };
        State { holding: holding.into(), rare: rare.into(), ..State::default() }
    }

    /// The state the next window starts in (of a body with `locals` locals). A variable a link was taken of is
    /// lost in it only while such a link may exist: one that was exposed, or that a holder which still holds a
    /// value links to. (Every link to a variable is created by a statement of the function and is a value of the
    /// state from then on, until it is exposed or its holder is overwritten or dies.)
    pub(super) fn next_window(&self, locals: usize) -> State {
        let real = |l: &Local| (l.0 as usize) < locals;
        let target = |v: &V| match v {
            V::At(Slot::Local(l)) if real(l) => Some(*l),
            _ => None,
        };
        let mut exposed: BTreeSet<Local> = self.rare.exposed.iter().copied().filter(real).collect();
        // links in objects and cells are followed no further
        let stored = self.objs.iter().filter(|o| !o.dead).flat_map(|o| o.init.values().chain(o.cur.values()));
        let in_cells = self.locals.iter().filter(|(l, _)| !real(l)).map(|(_, v)| v);
        exposed.extend(stored.chain(in_cells).filter_map(target));
        let mut linker = BTreeMap::new();
        for h in self.holding.iter().filter(real) {
            let links = match self.locals.get(&h) {
                Some(v) => target(v),
                None => self.rare.linker.get(&h).copied(),
            };
            if let Some(l) = links {
                linker.insert(h, l);
            }
        }
        // a link in a holder that is exposed itself may be copied without the state seeing it
        while let Some(l) = linker.iter().find(|(h, l)| exposed.contains(h) && !exposed.contains(l)).map(|(_, l)| *l) {
            exposed.insert(l);
        }
        let linked = exposed.iter().copied().chain(linker.values().copied()).collect();
        let mut next = State { viewed: self.viewed, ..State::start((*self.holding).clone(), linked) };
        let rare = &mut *next.rare;
        (rare.linker, rare.exposed) = (linker.into(), exposed.into());
        next
    }

    /// The slot of cell `k` in a body with `locals` locals.
    pub(super) fn cell(locals: usize, k: usize) -> Slot {
        Slot::Local(Local((locals + k) as u32))
    }

    /// A new cell for storage of type `ty`.
    pub(super) fn add_cell(&mut self, locals: usize, ty: TyId) -> Slot {
        self.rare.cells.push(ty);
        State::cell(locals, self.rare.cells.len() - 1)
    }

    /// A write the state does not follow may have written any cell: nothing is known about them any more.
    pub(super) fn lose_cells(&mut self, locals: usize) {
        for k in 0..self.rare.cells.len() {
            self.lose(State::cell(locals, k));
        }
    }

    pub(super) fn add(&mut self, ty: TyId, kind: Kind) -> Sym {
        let obj = Obj {
            ty,
            kind,
            escaped: false,
            dead: false,
            home: None,
            name: None,
            rooted: false,
            moved: false,
            transit: false,
            linked_from: BTreeMap::new(),
            init: Shared::default(),
            cur: BTreeMap::new(),
        };
        self.objs.push(Rc::new(obj));
        self.objs.len() - 1
    }

    /// A write the state does not follow may have written any scalar field: the scalars the path has named are no
    /// longer the values of the fields.
    pub(super) fn forget_scalars(&mut self) {
        for obj in &mut self.objs {
            let named: Vec<u32> = obj.init.iter().chain(&obj.cur).filter(|(_, v)| matches!(v, V::Num(_))).map(|(i, _)| *i).collect();
            if !named.is_empty() {
                let obj = Rc::make_mut(obj);
                for i in named {
                    obj.cur.insert(i, V::Unknown);
                }
            }
        }
    }

    /// A link to the slot is stored where the state does not follow it: from now on the slot may be written
    /// without the state seeing it, so nothing is known about its value.
    pub(super) fn lose(&mut self, slot: Slot) {
        self.set(slot, V::Unknown);
        self.rare.lost.insert(slot);
        if let Slot::Local(l) = slot {
            self.rare.exposed.insert(l);
        }
    }

    /// The value in the slot, if anything is known about it.
    pub(super) fn get(&self, slot: Slot) -> Option<V> {
        if self.rare.lost.contains(&slot) {
            return Some(V::Unknown);
        }
        match slot {
            Slot::Local(l) => self.locals.get(&l).copied(),
            Slot::Field(o, i) => self.val(o, i),
        }
    }

    /// The value of a field now: what was written, else what it held at the start.
    pub(super) fn val(&self, o: Sym, i: u32) -> Option<V> {
        let obj = &self.objs[o];
        obj.cur.get(&i).or_else(|| obj.init.get(&i)).copied()
    }

    /// Whether the value in the slot was there at the start of the window (it was not written since).
    pub(super) fn is_unwritten(&self, slot: Slot) -> bool {
        match slot {
            Slot::Local(l) => !self.locals.contains_key(&l),
            Slot::Field(o, i) => !self.objs[o].cur.contains_key(&i),
        }
    }

    /// Writes the slot.
    pub(super) fn set(&mut self, slot: Slot, v: V) {
        let lost = self.rare.lost.contains(&slot);
        // (a link that is stored in lost storage is no longer followed)
        if lost && let V::At(Slot::Local(l)) = v {
            self.rare.exposed.insert(l);
        }
        let v = if lost { V::Unknown } else { v };
        match slot {
            Slot::Local(l) => {
                self.locals.insert(l, v);
            }
            Slot::Field(o, i) => {
                self.obj_mut(o).cur.insert(i, v);
            }
        }
    }

    /// Records what the path has learned about the value in the slot (no write). Returns whether the state is still
    /// possible: a value at the start of the window must agree with the invariants that held then.
    pub(super) fn refine(&mut self, inv: &Candidates, slot: Slot, v: V) -> bool {
        if self.rare.lost.contains(&slot) {
            return true;
        }
        match slot {
            Slot::Local(l) => {
                self.locals.insert(l, v);
                true
            }
            Slot::Field(o, i) if self.objs[o].cur.contains_key(&i) => {
                self.obj_mut(o).cur.insert(i, v);
                true
            }
            Slot::Field(o, i) => self.set_init(inv, o, i, v),
        }
    }

    /// Records the value a field held at the start of the window and what the invariants then say about other
    /// fields. Returns whether this is consistent with what is known.
    fn set_init(&mut self, inv: &Candidates, o: Sym, i: u32, v: V) -> bool {
        match (self.objs[o].init.get(&i).copied(), v) {
            (Some(old), _) if old == v => return true,
            (Some(V::None), _) => return !v.is_some(),
            (Some(old), V::None) if old.is_some() => return false,
            (Some(V::Ptr(p)), V::Ptr(q)) => return p == q,
            (Some(V::Ptr(_)), _) => return true,
            (Some(V::Num(a)), V::Num(b)) => return self.nums.equate(a, b),
            _ => {}
        }
        if matches!(v, V::Unknown | V::Bool(_)) {
            return true;
        }
        self.obj_mut(o).init.insert(i, v);
        let field = FieldRef { strukt: self.objs[o].ty, field: i };
        for c in inv.about(field) {
            let ok = match *c {
                Candidate::NoneTogether { when, then, .. } if when == i && v == V::None => {
                    self.set_init(inv, o, then, V::None)
                }
                Candidate::NoneTogether { when, then, .. } if then == i && v.is_some() => {
                    self.set_init(inv, o, when, V::Some)
                }
                Candidate::End { holder, target } if holder == field => match v {
                    V::Ptr(p) => self.set_init(inv, p, target.field, V::None),
                    _ => true,
                },
                // the object's field was not `none`: nobody's holder field pointed to it
                Candidate::End { holder, target } if target == field && v.is_some() => !self.holds_at_start(holder, o),
                Candidate::Unique(f) if f == field => match v {
                    V::Ptr(p) => !(0..self.objs.len()).any(|y| y != o && self.started_with(y, f, p)),
                    _ => true,
                },
                Candidate::Mirror { back, forward } if back == field => match v {
                    V::Ptr(p) => self.set_init(inv, p, forward.field, V::Ptr(o)),
                    _ => true,
                },
                // the forward field does not point to an object whose back field points here
                Candidate::Mirror { back, forward } if forward == field => {
                    let target = match v {
                        V::Ptr(m) => Some(m),
                        _ => None,
                    };
                    !(0..self.objs.len()).any(|m| Some(m) != target && self.started_with(m, back, o))
                }
                Candidate::Owned(f) if f == field => {
                    if let V::Ptr(p) = v {
                        let fact = Within { below: p, above: o, holder: o };
                        self.rare.within.push(fact);
                        self.rare.within_start.push(fact);
                    }
                    true
                }
                _ => true,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// Whether the object `y` is of the struct of `f` and its field `f` held a pointer to `p` at the start.
    pub(super) fn started_with(&self, y: Sym, f: FieldRef, p: Sym) -> bool {
        self.objs[y].ty == f.strukt && self.objs[y].init.get(&f.field) == Some(&V::Ptr(p))
    }

    /// Whether a named object's field `f` held a pointer to `p` at the start of the window.
    pub(super) fn holds_at_start(&self, f: FieldRef, p: Sym) -> bool {
        (0..self.objs.len()).any(|y| self.started_with(y, f, p))
    }

    /// The named objects of type `ty` that an object found now may be: `from_start` for the value of storage that
    /// was not written in this window (it existed at the start), else anything that existed at the start or escaped.
    pub(super) fn may_be(&self, ty: TyId, from_start: bool) -> Vec<Sym> {
        let fits = |o: &Obj| match o.kind {
            Kind::Old | Kind::Any => true,
            Kind::New => !from_start && o.escaped,
        };
        (0..self.objs.len()).filter(|&s| self.objs[s].ty == ty && !self.objs[s].dead && fits(&self.objs[s])).collect()
    }
}

/// Which owner fields count when the state is asked what owns an object.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum When {
    /// as the heap is now
    Now,
    /// as it was at the start of the window
    Start,
    /// fields that hold what they held at the start
    Unwritten,
}

/// A fact about ownership at the start of the window, from an `Owned` invariant: `below` was owned, through owner
/// fields, by `above`, which is the `holder` of the invariant's link or an object the holder owned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Within {
    pub below: Sym,
    pub above: Sym,
    pub holder: Sym,
}

/// Ownership through owner fields. `owner(ty, i)`: whether field `i` of the struct type `ty` holds an owner.
impl State {
    /// The object that owns `p`, as far as the state knows: the one with an owner field (or an inline struct
    /// field) holding it.
    pub(super) fn parent(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym, when: When) -> Option<Sym> {
        (0..self.objs.len()).find(|&q| {
            let obj = &self.objs[q];
            let holds = |(i, v): (&u32, &V)| match *v {
                V::Ptr(c) => c == p && owner(obj.ty, *i),
                V::Agg(c) => c == p,
                // an element of an array in a field
                V::Buf(k) => {
                    let buf = &self.bufs[k];
                    match when {
                        When::Now => buf.now.contains(&p),
                        When::Start => buf.start_of == Some((q, *i)) && buf.start.contains(&p),
                        When::Unwritten => {
                            buf.start_of == Some((q, *i)) && buf.start.contains(&p) && buf.now.contains(&p)
                        }
                    }
                }
                _ => false,
            };
            let unwritten = |(i, _): &(&u32, &V)| !obj.cur.contains_key(i);
            q != p
                && match when {
                    When::Start => obj.init.iter().any(holds),
                    When::Unwritten => obj.init.iter().filter(unwritten).any(holds),
                    When::Now => obj.init.iter().filter(unwritten).any(holds) || obj.cur.iter().any(holds),
                }
        })
    }

    /// The structs the state names: of its live objects, of the owners it stored as elements of unknown arrays, of
    /// the objects that may have left their holders unseen, and of the objects its arrays of owners hold.
    pub(super) fn named_structs(&self) -> impl Iterator<Item = TyId> + '_ {
        let live = self.objs.iter().filter(|o| !o.dead).map(|o| o.ty);
        let blind = self.rare.blind.iter().map(|(t, _)| *t);
        live.chain(blind).chain(self.rare.unseen_free.iter().copied()).chain(self.bufs.iter().map(|b| b.ty))
    }

    /// The object `o`, to be written: copied first if another state shares it (every statement is executed on a
    /// copy of the state before it).
    pub(super) fn obj_mut(&mut self, o: Sym) -> &mut Obj {
        Rc::make_mut(&mut self.objs[o])
    }

    /// The scalar that stands for the object as an argument of a term.
    pub(super) fn ident(&mut self, o: Sym) -> u32 {
        if let Some(n) = self.rare.idents.get(&o) {
            return *n;
        }
        let n = self.nums.fresh();
        self.rare.idents.insert(o, n);
        n
    }

    /// The index of field `field` (an index field, [`super::index`]) of the object, if the path follows it.
    pub(super) fn ix_of(&self, holder: Sym, field: usize) -> Option<usize> {
        (0..self.ixs.len()).find(|k| self.ixs[*k].holder == holder && self.ixs[*k].field == field)
    }

    /// A new array value.
    pub(super) fn add_buf(&mut self, buf: Buf) -> usize {
        self.bufs.push(buf.into());
        self.bufs.len() - 1
    }

    /// An owner of the object was moved: it is an element of no array any more, and what held it at the start may
    /// no longer hold it.
    pub(super) fn moved(&mut self, o: Sym) {
        self.obj_mut(o).moved = true;
        for buf in &mut self.bufs {
            buf.now.retain(|e| *e != o);
            buf.reads.retain(|(_, e)| *e != o);
        }
    }

    /// `p` and the objects that owned it at the start of the window, as far as known: by owner fields and by the
    /// facts of `within_start`.
    pub(super) fn above_at_start(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym) -> Vec<Sym> {
        let mut out = vec![p];
        let mut next = 0;
        while let Some(&c) = out.get(next) {
            next += 1;
            let parents = self.parent(owner, c, When::Start).into_iter();
            let by_fact = self.rare.within_start.iter().filter(|w| w.below == c).map(|w| w.above);
            for a in parents.chain(by_fact).collect::<Vec<_>>() {
                if !out.contains(&a) {
                    out.push(a);
                }
            }
        }
        out
    }

    /// `p` and every object that owned it at the start of the window, if the state knows them all: the chain of
    /// owner fields from `p` up ends at an object that a variable held (nothing owned that one).
    pub(super) fn owners_up_to_variable(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym) -> Option<Vec<Sym>> {
        let mut chain = vec![p];
        let mut top = p;
        while !self.objs[top].rooted {
            top = self.parent(owner, top, When::Start).filter(|q| !chain.contains(q))?;
            chain.push(top);
        }
        Some(chain)
    }

    /// Whether `p` is owned by `x` now (strictly below it), as far as the state knows: the owner fields, and the
    /// ways of the start that were not cut ([`State::within`]), lead from `p` up to `x`.
    pub(super) fn owned_by(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym, x: Sym) -> bool {
        let mut seen = vec![p];
        let mut next = 0;
        while let Some(&c) = seen.get(next) {
            next += 1;
            let parents = self.parent(owner, c, When::Now).into_iter();
            let by_fact = self.rare.within.iter().filter(|w| w.below == c).map(|w| w.above);
            for a in parents.chain(by_fact).collect::<Vec<_>>() {
                if a == x {
                    return true;
                }
                if !seen.contains(&a) {
                    seen.push(a);
                }
            }
        }
        false
    }

    /// Makes the facts of [`State::within`] as precise as the known fields allow. `relevant(ty, below)`: the owner
    /// fields of the struct type `ty` through which it may own an object of struct type `below`.
    ///
    /// - *Up*: the object whose (unwritten) owner field holds `below` lies on the way, so it is within `above` too.
    /// - *Down*: if `above` can own `below` through one field only and that field (unwritten) holds another object,
    ///   `below` is within that object.
    pub(super) fn sharpen(
        &mut self,
        owner: &dyn Fn(TyId, u32) -> bool,
        relevant: &dyn Fn(TyId, TyId) -> std::rc::Rc<Vec<u32>>,
    ) {
        let mut i = 0;
        while let Some(&w) = self.rare.within.get(i) {
            i += 1;
            let mut derived = Vec::new();
            if let Some(q) = self.parent(owner, w.below, When::Unwritten)
                && q != w.above
            {
                derived.push(Within { below: q, ..w });
            }
            let fields = relevant(self.objs[w.above].ty, self.objs[w.below].ty);
            if let [f] = fields[..]
                && !self.objs[w.above].cur.contains_key(&f)
                && let Some(V::Ptr(c)) = self.objs[w.above].init.get(&f).copied()
                && c != w.below
            {
                derived.push(Within { above: c, ..w });
            }
            for d in derived {
                if !self.rare.within.contains(&d) {
                    self.rare.within.push(d);
                    if !self.rare.within_start.contains(&d) {
                        self.rare.within_start.push(d);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Nums;

    #[test]
    fn scalars_are_equal_or_different_only_where_the_path_knows() {
        let mut nums = Nums::default();
        let (a, b, c) = (nums.fresh(), nums.fresh(), nums.fresh());
        assert_eq!((nums.equal(a, a), nums.equal(a, b)), (Some(true), None));
        assert!(nums.separate(a, b) && nums.equate(b, c));
        // `c` is `b` now, which differs from `a`
        assert_eq!((nums.equal(a, c), nums.equal(c, b)), (Some(false), Some(true)));
        assert!(!nums.equate(a, c) && !nums.separate(b, c));
    }

    #[test]
    fn constants_with_different_values_differ() {
        let mut nums = Nums::default();
        let (one, two, x) = (nums.constant(1), nums.constant(2), nums.fresh());
        assert_eq!((nums.constant(1), nums.equal(one, two)), (one, Some(false)));
        assert!(nums.equate(x, one));
        assert_eq!(nums.equal(x, two), Some(false));
        // (the class keeps its value whichever of its scalars stands for it)
        let y = nums.fresh();
        assert!(nums.equate(y, two));
        assert_eq!(nums.equal(y, x), Some(false));
    }
}
