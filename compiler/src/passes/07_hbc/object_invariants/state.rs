//! The symbolic state of one window of the invariant check ([`super::window`]): the objects the path has named, what
//! is known about their fields at the start of the window and now, and the values of the locals.

mod open;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub(super) use self::open::{Content, Open, is_plain};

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
///
/// Two of them leave something open: [`V::Unknown`] (or no value at all) says nothing, and [`V::Some`] says only
/// that the optional is not `none`. A rule that reads a value must keep to that: an open value contradicts nothing it
/// does not exclude (a path is impossible only if two values that are known disagree, or `none` meets a value that
/// is not `none`), and it proves nothing about the target (whoever asks where a link points, or where it does not,
/// needs [`V::None`] or [`V::Ptr`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum V {
    /// anything ([`open`])
    Unknown(Open),
    /// the optional is `none`
    None,
    /// not `none`; what it holds is not followed
    Some(Open),
    /// a link or owner of the object (also as the payload of an optional)
    Ptr(Sym),
    /// the struct value that is the object
    Agg(Sym),
    /// a link to storage that holds no struct: a variable, or a field of an object (an index field too: a link to
    /// the array of a flat index)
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
    /// a link to a bucket of a nested index, or a read-only slice of a bucket (of a flat index: of its array): it
    /// points into the array, which moves with the holder's value
    Bucket(usize, Bkt),
    /// a bag (index into [`State::bags`]): a growable array of links in a variable ([`super::bags`])
    Bag(usize),
}

impl V {
    /// Whether the value is, or contains, a pointer the state follows.
    fn is_followed_pointer(self) -> bool {
        matches!(self, V::Ptr(_) | V::Agg(_) | V::At(_) | V::Buf(_) | V::Elem(_) | V::Ix(_) | V::Bucket(..) | V::Bag(_))
    }

    /// Whether the value may be, or contain, a pointer.
    fn may_point(self) -> bool {
        self.is_followed_pointer() || self.is_open()
    }

    /// Whether the value is known not to be `none`.
    pub(super) fn is_some(self) -> bool {
        matches!(self, V::Some(_) | V::Ptr(_) | V::Agg(_) | V::At(_) | V::Buf(_) | V::Elem(_) | V::Ix(_) | V::Bucket(..) | V::SomeNum(_) | V::Bag(_))
    }

    /// Whether the value may be a pointer to the object: it is one, or its target is open.
    pub(super) fn may_point_to(self, o: Sym) -> bool {
        self.is_open() || self == V::Ptr(o)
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
    /// Whether the path knows a link of the index that points to `o` and was not taken out.
    pub(super) fn links_to(&self, o: Sym) -> bool {
        let stored = self.added.iter().filter(|a| a.obj == o).count() + usize::from(self.held_at_start.contains(&o));
        let taken = self.removed.iter().filter(|(_, e)| *e == o).count();
        self.reads.iter().any(|(.., e)| *e == o) || stored > taken
    }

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
    /// destroyed in this window, or storage without a value (`vacant`)
    pub dead: bool,
    /// storage that its whole value was moved out of ([`State::vacate`]) and no place of which was named since: it
    /// is no object of the heap (`dead`) until a value is stored there or a place in it is named
    /// ([`State::occupy`])
    pub vacant: bool,
    /// the local whose frame storage holds it, for objects first named as a local that held them at the start of
    /// the window, and for new objects stored in a local: either way nothing owned the object at the start (the
    /// destruction proof relies on that for a root without a start parent, see `window::unowned`)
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
    /// the array was new, or was seen to be empty, in this window ([`Buf::complete`])
    from_empty: bool,
    /// the named objects that are elements now
    pub now: Vec<Sym>,
    /// the named objects that were elements at the start of the window
    pub start: Vec<Sym>,
    /// an owner the state does not know was stored as an element in this window
    tainted: bool,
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
    /// An array of owners of `ty` objects of which nothing is known yet (or, `empty`, which has no elements).
    pub(super) fn new(ty: TyId, start_of: Option<(Sym, u32)>, empty: bool) -> Buf {
        Buf {
            ty,
            start_of,
            from_empty: empty,
            now: Vec::new(),
            start: Vec::new(),
            tainted: false,
            reads: Vec::new(),
            len: None,
            scanned: Vec::new(),
            fresh: Vec::new(),
        }
    }

    /// Whether every element is in `now`.
    pub(super) fn complete(&self) -> bool {
        self.from_empty && !self.tainted
    }

    /// Whether every element that was stored in this window is in `now`.
    pub(super) fn stored_are_named(&self) -> bool {
        !self.tainted
    }

    /// The array was seen to be empty.
    pub(super) fn seen_empty(&mut self) {
        self.from_empty = true;
    }

    /// The elements were changed under a name the state does not follow: nothing is known of them any more.
    pub(super) fn lose(&mut self) {
        self.reordered();
        self.tainted = true;
    }

    /// The order of the elements changed (or an element was stored at a position the path does not know): what
    /// depends on positions and on the length is forgotten.
    pub(super) fn reordered(&mut self) {
        self.permuted();
        self.len = None;
    }

    /// Two elements changed places (`swap`): the array holds the same elements, and as many; what depends on
    /// positions is forgotten.
    pub(super) fn permuted(&mut self) {
        self.reads.clear();
        self.scanned.clear();
    }
}

/// A bag ([`super::bags`]) as far as the path knows it. Its positions below `kept` that `stored` does not name hold
/// the elements it had at the start of the window, which then stored their positions (if the `BackIndex` invariant
/// of the bag type holds); every other position below `len` is named in `stored`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Bag {
    /// the bag type
    pub ty: TyId,
    /// the struct the links point to
    pub target: TyId,
    /// the array existed at the start of the window (a new one had no elements)
    pub from_start: bool,
    /// the number of elements now (a scalar of [`Nums`])
    pub len: u32,
    /// the positions below this scalar that `stored` does not name hold the elements of the start, unchanged
    pub kept: u32,
    /// `(position, element)`: the positions written in this window, all below `len`; `None` for one whose element
    /// was moved out to be replaced
    pub stored: Vec<(u32, Option<Sym>)>,
    /// `(position, object)`: the elements of the start read at positions below `kept`
    pub reads: Vec<(u32, Sym)>,
    /// the objects that were elements at the start and were taken out of it (popped, or moved out of a position)
    pub removed: Vec<Sym>,
    /// the bag was destroyed
    pub dead: bool,
    /// an operation the state does not follow precisely: nothing is known of the elements
    pub tainted: bool,
}

impl Bag {
    /// A bag of links to `target` objects with `len` elements: those of the start of the window (`from_start`), or
    /// none (a new bag, `len` is zero).
    pub(super) fn new(ty: TyId, target: TyId, from_start: bool, len: u32) -> Bag {
        Bag { ty, target, from_start, len, kept: len, stored: Vec::new(), reads: Vec::new(), removed: Vec::new(), dead: false, tainted: false }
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

    /// Whether `n` is the number of a scalar.
    pub(super) fn names(&self, n: u32) -> bool {
        self.0.names(n)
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

    /// The value of the scalar, if it is known.
    pub(super) fn value(&self, n: u32) -> Option<u128> {
        self.0.constant.get(&self.0.class(n)).copied()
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
    /// the classes with a known value. A negative value of a signed type is kept in two's complement (`-1` is
    /// `u128::MAX`), as constants are in the MIR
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
    fn names(&self, n: u32) -> bool {
        (n as usize) < self.parent.len()
    }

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
        // (the successor of a constant is known unless the sum leaves `u128`, as `-1 + 1` does in two's complement:
        // its value is then not named, which is always sound)
        if op == Op::Succ
            && let Some(value) = args.first().and_then(|a| self.constant.get(&self.class(*a)).copied())
            && let Some(next) = value.checked_add(1)
        {
            self.constant.insert(r, next);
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
    /// the objects that are passed on at the sync point the window ends at (held by moved arguments of a call, or by the
    /// returned value; the target of a link is not): a `Detached` invariant does not speak about them there, and no
    /// object holds them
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
    /// the bags the path has named ([`V::Bag`])
    pub bags: Shared<Vec<Shared<Bag>>>,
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
    /// A statement of the window may have stored an owner somewhere else than in a pointer variable of the function
    /// (`Window::stores_owner`), or a `swap` may have exchanged owners between two holders (`Exec::swap`). Until
    /// then no object owns anything it did not own at the start of the window: what an object owns changes only
    /// where an owner is stored. The proof of an ownership check rests on that ([`super::window`],
    /// `Exec::closes_no_cycle`).
    pub owner_stored: bool,
    /// the statement that is executed (for [`Rare::let_go`] and [`Rare::in_cell`])
    pub at: Span,
    /// The number of the window on the path to this point: the numbers of objects and scalars mean something else in
    /// each.
    pub window: u32,
}

/// An array whose contents the state follows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Contents {
    Array(usize),
    Bag(usize),
    Index(usize),
}

/// A write to storage that a cell ([`Rare::cells`]) may stand for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum CellWrite {
    /// to storage of this type (`None`: of any type) that the state does not follow: it may also be an element of an
    /// array that the state follows as the value of a cell
    Unfollowed(Option<TyId>),
    /// to storage of this type that is an element of an array the state follows, or a part of a value it follows as a
    /// whole: no other array is written
    Inside(TyId),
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
    /// The first statement on the path that let go of a pointer: that put one where the state has no name for it, or
    /// a link to a place the state follows ([`State::let_go`]). The body is given up then, so this is never set in a
    /// state that is executed further.
    pub let_go: Option<Span>,
    /// The first statement of the window that stored a pointer in a cell. The cell has a name, but other names may
    /// lead to the same storage: the body is given up at the next case split of the window that asks what a place
    /// holds (`Exec::names_complete`).
    pub in_cell: Option<Span>,
    /// what is assumed at the start of the window and not recorded yet
    pub pending: Shared<Pending>,
    /// The *cells* of the window, by the type of what they hold: storage without a struct that a link of unknown
    /// origin points to and that is neither a field of a struct nor a variable of this function (a variable of a
    /// caller, an element, a payload). Cell `k` is modelled as a variable behind the locals of the body
    /// ([`State::cell`]); an owner it held at the start of the window was owned by no object through a field.
    pub cells: Shared<Vec<TyId>>,
    /// The writes of the window that may have written a cell the state cannot tell. A cell named only afterwards that
    /// one of them may have written does not hold what it held at the start of the window either
    /// ([`Window::lose_cells`](super::window::Window::lose_cells)).
    pub cells_lost: Shared<BTreeSet<CellWrite>>,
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
    /// The types of the values with owners in them that were moved in this window, other than into a variable of the
    /// function, and that the state does not name: an object in such a value may have another owner than at the start,
    /// without being marked ([`Obj::moved`]).
    /// `None`: a value of unknown type
    pub moved_unnamed: Shared<BTreeSet<Option<TyId>>>,
    /// `(q, p)`: the object `p` was held by `q` at the start of the window — in an owner field, or as a struct in a
    /// field — and that field was written or moved out of since: `p`, with what it owns, may no longer be owned by
    /// the objects that owned `q`. An `OwnedOrFree` invariant asks at the end of the window where `p` is
    pub cuts: Shared<Vec<(Sym, Sym)>>,
    /// What the storage of a slot still points to after its value was moved out ([`State::leave`]): a move does not
    /// clear the storage, and a place that runs through the slot may be evaluated again before the slot is written
    /// (`P = x` moves the old value out of `P` first; if `P` runs through itself, as `a.prev?!.prev` does with
    /// `a.prev == a`, the store reads it again).
    pub left: Shared<BTreeMap<Slot, V>>,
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
        let mut next = State { viewed: self.viewed, window: self.window + 1, ..State::start((*self.holding).clone(), linked) };
        let rare = &mut *next.rare;
        (rare.linker, rare.exposed) = (linker.into(), exposed.into());
        rare.let_go = self.rare.let_go;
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

    pub(super) fn add(&mut self, ty: TyId, kind: Kind) -> Sym {
        let obj = Obj {
            ty,
            kind,
            escaped: false,
            dead: false,
            vacant: false,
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
                    obj.cur.insert(i, open::NUMBER);
                }
            }
        }
    }

    /// The slot may be written without the state seeing it from now on (a link to it is stored where the state does not
    /// follow it, or it may be storage that was written under another name): nothing is known about its value. What it
    /// held may be read from there: it escapes ([`State::escape`], whose result this has too).
    pub(super) fn lose(&mut self, slot: Slot) -> bool {
        let news = self.mark_lost(slot);
        if news {
            self.let_go();
        }
        news
    }

    /// Marks the slot as lost, and what it holds as escaped. Whether that was news.
    fn mark_lost(&mut self, slot: Slot) -> bool {
        if let Slot::Local(l) = slot {
            self.rare.exposed.insert(l);
        }
        if self.rare.lost.contains(&slot) {
            return false;
        }
        self.forget(slot);
        self.rare.lost.insert(slot);
        true
    }

    /// The value goes where the state does not follow it, and may be read from there: what it points to, and what it
    /// holds, may be found under names the state does not know ([`State::may_be`]). Whether that was news.
    pub(super) fn escape(&mut self, v: V) -> bool {
        let news = self.mark_escaped(v);
        // (what was stored in a cell before has its mark already)
        if news || self.rare.in_cell.is_some() && v.is_followed_pointer() {
            self.let_go();
        }
        news
    }

    /// The path has let go of a pointer. What the state says about places from here on rests on knowing every name the
    /// pointer has, so the body is given up (`Window::run`), instead of asking at each later use which of the names
    /// may matter.
    fn let_go(&mut self) {
        if self.rare.let_go.is_none() {
            self.rare.let_go = Some(self.at);
        }
    }

    /// `v` is stored in a cell. The cell may be storage the program also names in a way the state does not follow (a
    /// global, an element, a payload), so what is stored in it can be read there.
    pub(super) fn put_in_cell(&mut self, v: V) {
        self.mark_escaped(v);
        if v.may_point() && self.rare.in_cell.is_none() {
            self.rare.in_cell = Some(self.at);
        }
    }

    /// Marks what `v` points to, and what it holds, as escaped. Whether that was news.
    fn mark_escaped(&mut self, v: V) -> bool {
        match v {
            V::Ptr(o) | V::Agg(o) => self.escape_all(vec![o]),
            V::At(slot) => self.mark_lost(slot),
            V::Buf(k) | V::Elem(k) => self.escape_all(self.bufs[k].now.clone()),
            V::Bag(k) => self.escape_all(self.bags[k].stored.iter().filter_map(|(_, e)| *e).collect()),
            V::Ix(x) | V::Bucket(x, _) => self.untrack_ix(x),
            // (what a value the state does not know may hold escaped when the state let go of it)
            V::Unknown(_) | V::Some(_) | V::None | V::Bool(_) | V::Num(_) | V::SomeNum(_) => false,
        }
    }

    /// The objects that `v` points to or holds itself: what a statement that reads `v` gets to at once.
    pub(super) fn behind(&self, v: V) -> Vec<Sym> {
        match v {
            V::Ptr(o) | V::Agg(o) | V::At(Slot::Field(o, _)) => vec![o],
            V::At(slot) => self.get(slot).map_or_else(Vec::new, |v| self.behind(v)),
            V::Buf(k) | V::Elem(k) => self.bufs[k].now.clone(),
            V::Bag(k) => self.bags[k].stored.iter().filter_map(|(_, e)| *e).collect(),
            V::Ix(x) | V::Bucket(x, _) => self.ixs[x].added.iter().map(|a| a.obj).collect(),
            V::Unknown(_) | V::Some(_) | V::None | V::Bool(_) | V::Num(_) | V::SomeNum(_) => Vec::new(),
        }
    }

    /// `v`, a value the state cannot name, is stored as an element: what is in the array is not known completely from
    /// here on, and the element may be any object that escaped. The one way to store such a value.
    pub(super) fn store_unnamed(&mut self, into: Contents, v: V) {
        match into {
            // (what was read at a position stays there, but the length is not followed)
            Contents::Array(k) => (self.bufs[k].tainted, self.bufs[k].len) = (true, None),
            Contents::Bag(k) => self.bags[k].tainted = true,
            Contents::Index(x) => self.ixs[x].tainted = true,
        }
        self.mark_escaped(v);
        self.let_go();
    }

    fn escape_all(&mut self, objects: Vec<Sym>) -> bool {
        let mut news = false;
        for o in objects {
            if !self.objs[o].escaped {
                self.obj_mut(o).escaped = true;
                news = true;
            }
        }
        news
    }

    /// The links stored into index `x` in this window leave the storage the state follows (the index value is moved
    /// or reached where it is not followed): the objects they point to may be reached from there, as escaped objects
    /// are ([`State::may_be`]). Whether that was news.
    fn untrack_ix(&mut self, x: usize) -> bool {
        self.escape_all(self.ixs[x].added.iter().map(|a| a.obj).collect())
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
        let v = if self.rare.lost.contains(&slot) { self.unnamed(Content::of(v)) } else { v };
        if self.rare.left.contains_key(&slot) {
            self.rare.left.remove(&slot);
        }
        match slot {
            Slot::Local(l) => {
                self.locals.insert(l, v);
            }
            Slot::Field(o, i) => {
                self.obj_mut(o).cur.insert(i, v);
            }
        }
    }

    /// The value `v` was moved out of the slot, whose storage still points to what `v` points to ([`Rare::left`]).
    pub(super) fn leave(&mut self, slot: Slot, v: V) {
        if matches!(v, V::Ptr(_) | V::At(_)) && !self.rare.lost.contains(&slot) {
            self.rare.left.insert(slot, v);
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
        if matches!(v, V::Unknown(_) | V::Bool(_)) {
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
                    self.set_init(inv, o, when, V::SOME_AT_START)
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
                Candidate::Mirror { back, forward } if forward == field => self.mirrors_back(inv, o, i, back),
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

    /// The forward half of [`Candidate::Mirror`], once a value is known for the forward field `i` of `o`: the field
    /// points to the object whose field `back` points to `o`. A field that is not `none` and whose target is not
    /// known yet ([`V::Some`]) points to that object, so the path learns its target. Returns whether what is known
    /// is consistent.
    fn mirrors_back(&mut self, inv: &Candidates, o: Sym, i: u32, back: FieldRef) -> bool {
        let linking: Vec<Sym> = (0..self.objs.len()).filter(|m| self.started_with(*m, back, o)).collect();
        match (linking[..].split_first(), self.objs[o].init.get(&i)) {
            (None, _) => true,
            (Some((_, [_, ..])), _) | (_, Some(V::None)) => false,
            (Some((m, [])), Some(V::Ptr(p))) => m == p,
            (Some((&m, [])), _) => self.set_init(inv, o, i, V::Ptr(m)),
        }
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
    ///
    /// A new object that did not escape is not among them: the state knows every place that points to it. That holds
    /// as long as storing a link to it into storage the state does not follow place by place marks it as escaped
    /// ([`State::escape`]), and so does reading a place the state follows under a name it does not
    /// ([`Window::lose_held`](super::window::Window::lose_held)); or that storage names what was stored into it: the elements of an array of owners
    /// ([`Buf::now`]) and of a bag ([`Bag::stored`]), which other names may reach as well (a link to an element), so that
    /// they are among the objects; and the links stored into an index ([`Ix::added`]), which `Exec::read_elem` adds.
    ///
    /// A pointer of unknown origin denotes *storage*. So the storage that a value was moved out of
    /// ([`State::vacate`]) is among the objects although it holds no value: a link to it lives on while the value
    /// is replaced. The moved value stays among them too: it is stored somewhere, and the state does not always
    /// know that nothing points there (a store may lie in a later window than the move that emptied its
    /// destination).
    pub(super) fn may_be(&self, ty: TyId, from_start: bool) -> Vec<Sym> {
        let fits = |s: Sym| match self.objs[s].kind {
            Kind::Old | Kind::Any => true,
            Kind::New => !from_start && (self.objs[s].escaped || self.is_element(s)),
        };
        let storage = |o: &Obj| o.vacant || !o.dead;
        (0..self.objs.len()).filter(|&s| self.objs[s].ty == ty && storage(&self.objs[s]) && fits(s)).collect()
    }

    /// Whether the object is known to be an element of an array of owners, or the target of one of a bag.
    fn is_element(&self, o: Sym) -> bool {
        let in_bag = |b: &Shared<Bag>| b.stored.iter().any(|(_, e)| *e == Some(o));
        self.bufs.iter().any(|b| b.now.contains(&o)) || self.bags.iter().any(in_bag)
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

    /// The slots whose value points to the storage of `o`: a pointer to it, or a link to one of its fields. (The
    /// slot that holds the struct itself is the storage; whoever moves or stores the struct sets that slot.)
    fn referring(&self, o: Sym) -> (Vec<Local>, Vec<(Sym, u32)>) {
        let refers = |v: &V| matches!(*v, V::Ptr(x) | V::At(Slot::Field(x, _)) if x == o);
        let locals = self.locals.iter().filter(|(_, v)| refers(v)).map(|(l, _)| l).collect();
        let mut fields = Vec::new();
        for (q, obj) in self.objs.iter().enumerate() {
            let named = obj.init.keys().chain(obj.cur.keys()).copied().collect::<BTreeSet<u32>>();
            fields.extend(named.into_iter().filter(|i| self.val(q, *i).is_some_and(|v| refers(&v))).map(|i| (q, i)));
        }
        (locals, fields)
    }

    /// The fields of objects that point to the storage of `o` ([`State::referring`]): redirecting them writes them.
    pub(super) fn fields_referring(&self, o: Sym) -> Vec<(Sym, u32)> {
        self.referring(o).1
    }

    /// The structs stored inline in the fields of `o` that the state names, with their fields: their storage is
    /// a part of the storage of `o`.
    pub(super) fn parts(&self, o: Sym) -> Vec<(u32, Sym)> {
        let obj = &self.objs[o];
        let named = obj.init.keys().chain(obj.cur.keys()).copied().collect::<BTreeSet<u32>>();
        let part = |i: u32| match self.val(o, i) {
            Some(V::Agg(part)) => Some((i, part)),
            _ => None,
        };
        named.into_iter().filter_map(part).collect()
    }

    /// The slots that hold the struct value `o`: their storage is its storage. (A local, or the field of the object
    /// it is stored inline in.)
    pub(super) fn holders(&self, o: Sym) -> (Vec<Local>, Vec<(Sym, u32)>) {
        let locals = self.locals.iter().filter(|(_, v)| **v == V::Agg(o)).map(|(l, _)| l).collect();
        let fields = (0..self.objs.len()).flat_map(|q| self.parts(q).into_iter().filter(|(_, part)| *part == o).map(move |(i, _)| (q, i)));
        (locals, fields.collect())
    }

    /// The fields that hold the struct value `o` ([`State::holders`]).
    pub(super) fn fields_holding(&self, o: Sym) -> Vec<(Sym, u32)> {
        self.holders(o).1
    }

    /// The slots that held the struct value `from` hold the emptied storage `to` it left ([`State::vacate`]).
    pub(super) fn rehome(&mut self, from: Sym, to: Sym) {
        let (locals, fields) = self.holders(from);
        for l in locals {
            self.locals.insert(l, V::Agg(to));
        }
        for (q, i) in fields {
            self.obj_mut(q).cur.insert(i, V::Agg(to));
        }
    }

    /// Whether something other than the slot that holds the struct value `o` may point to its storage or into a
    /// struct stored inline in it: a pointer or an index the state names, or one it does not see (the storage
    /// existed at the start of the window, or a pointer to it went where the state does not follow it).
    pub(super) fn referable(&self, o: Sym) -> bool {
        self.pointed_to(o) || self.parts(o).into_iter().any(|(_, part)| self.referable(part))
    }

    /// [`State::referable`] for the storage of `o` without the structs stored inline in it.
    fn pointed_to(&self, o: Sym) -> bool {
        let obj = &self.objs[o];
        let pointer = |v: &V| matches!(*v, V::Ptr(x) | V::At(Slot::Field(x, _)) if x == o);
        obj.kind != Kind::New
            || obj.escaped
            || self.rare.lost.iter().any(|slot| matches!(slot, Slot::Field(x, _) if *x == o))
            || self.locals.values().any(pointer)
            || self.objs.iter().any(|q| q.init.values().chain(q.cur.values()).any(pointer))
            || self.ixs.iter().any(|ix| ix.links_to(o))
            || self.bags.iter().any(|bag| bag.stored.iter().any(|(_, e)| *e == Some(o)))
    }

    /// Everything that points to the storage of `from` ([`State::referring`]) points to that of `to` from now on:
    /// the slots, the links to its fields that were lost, the arrays of owners and the owners stored blindly. (An
    /// array that held the owner and an index that held a link are followed no further.) Pointers into the structs
    /// stored inline in `from` are not touched: the caller pairs those up ([`State::parts`]).
    pub(super) fn redirect(&mut self, from: Sym, to: Sym) {
        let moved = |v: V| match v {
            V::Ptr(x) if x == from => V::Ptr(to),
            V::At(Slot::Field(x, i)) if x == from => V::At(Slot::Field(to, i)),
            other => other,
        };
        let (locals, fields) = self.referring(from);
        for l in locals {
            let v = moved(*self.locals.get(&l).expect("a local that refers to the storage has a value"));
            self.locals.insert(l, v);
        }
        for (q, i) in fields {
            let v = moved(self.val(q, i).expect("a field that refers to the storage has a value"));
            self.obj_mut(q).cur.insert(i, v);
        }
        let lost: Vec<Slot> = self.rare.lost.iter().copied().filter(|s| matches!(s, Slot::Field(x, _) if *x == from)).collect();
        for slot in lost {
            let Slot::Field(_, i) = slot else { unreachable!() };
            self.rare.lost.insert(Slot::Field(to, i));
        }
        if !self.rare.left.is_empty() {
            let left = self.rare.left.iter().map(|(s, v)| match moved(V::At(*s)) {
                V::At(s) => (s, moved(*v)),
                _ => unreachable!("a slot is redirected to a slot"),
            });
            self.rare.left = left.collect::<BTreeMap<Slot, V>>().into();
        }
        if self.rare.blind.iter().any(|(_, v)| moved(*v) != *v) {
            let blind: Vec<(TyId, V)> = self.rare.blind.iter().map(|(t, v)| (*t, moved(*v))).collect();
            self.rare.blind = blind.into();
        }
        for k in 0..self.bufs.len() {
            if self.bufs[k].now.contains(&from) || self.bufs[k].reads.iter().any(|(_, e)| *e == from) {
                let buf = &mut *self.bufs[k];
                buf.now.iter_mut().chain(buf.reads.iter_mut().map(|(_, e)| e)).filter(|e| **e == from).for_each(|e| *e = to);
                buf.fresh.retain(|(e, _)| *e != from);
                buf.tainted = true;
            }
        }
        for k in 0..self.ixs.len() {
            if self.ixs[k].links_to(from) {
                self.ixs[k].tainted = true;
            }
        }
    }

    /// The whole struct value of `o` is moved out of its storage (`x = move *p`, or a move out of a variable or a
    /// field that pointers may refer to). A symbol names storage together with the value in it, and here the two
    /// part: the value keeps the symbol `o`, with its fields and with everything the state knows about what it
    /// owns and links to, and lives on where it is moved. The storage it leaves gets the symbol returned here, and
    /// everything that pointed to the storage points to that one now ([`State::redirect`]). (The caller cuts the
    /// ownership facts of the fields that are redirected first, [`State::fields_referring`], vacates the structs
    /// stored inline in `o` the same way — their storage stays behind as a part of this one —, and puts the
    /// emptied storage in the slot that held the value: [`State::rehome`].)
    ///
    /// The emptied storage has what the storage had and the value does not take along: where it comes from, what
    /// may link to it, the variable whose frame it is. It holds no value — every field is moved out —, so it is
    /// `vacant` (and counts as `dead`) until a value or a field is stored there again ([`State::occupy`]); a
    /// destruction group frees it as a shell.
    pub(super) fn vacate(&mut self, o: Sym, fields: u32) -> Sym {
        let value = &self.objs[o];
        let storage = Obj {
            dead: true,
            vacant: true,
            init: Shared::default(),
            cur: (0..fields).map(|i| (i, open::EMPTIED)).collect(),
            ..(**value).clone()
        };
        self.objs.push(Rc::new(storage));
        let shell = self.objs.len() - 1;
        self.redirect(o, shell);
        // (after the redirection: a field may have pointed to the storage it lies in)
        for i in 0..fields {
            if let Some(v) = self.val(o, i) {
                self.leave(Slot::Field(shell, i), v);
            }
        }
        shell
    }

    /// The storage `o` is used again — a value or a field is stored there, or a place in it is named —: if it was
    /// vacant it holds a value again. (Storage that is filled field by field has unknown values in its other
    /// fields.)
    pub(super) fn occupy(&mut self, o: Sym) {
        if self.objs[o].vacant {
            let obj = self.obj_mut(o);
            (obj.vacant, obj.dead) = (false, false);
        }
    }

    /// The struct value `value` is stored in the slot that holds `old` (a value that is overwritten, or storage that
    /// was emptied: [`State::vacate`]): what pointed to the storage of `old` points to `value` now, which keeps
    /// its symbol, and so for the structs stored inline in both. If something the state does not see may point to
    /// that storage, it may point to `value` from now on: `value` is no longer known to be new, nor to be linked
    /// by known objects only.
    ///
    /// `false` if a pointer could not be followed: it points into an inline struct of `old` that `value` has no
    /// symbol for.
    #[must_use]
    pub(super) fn adopt(&mut self, old: Sym, value: Sym) -> bool {
        let mut followed = true;
        if self.referable(old) {
            let storage = Rc::clone(&self.objs[old]);
            let unseen = storage.kind != Kind::New || storage.escaped;
            let obj = self.obj_mut(value);
            if unseen && obj.kind == Kind::New {
                obj.kind = Kind::Any;
            }
            obj.escaped |= storage.escaped;
            obj.linked_from.retain(|class, _| !unseen || storage.linked_from.contains_key(class));
            for (class, linking) in &mut obj.linked_from {
                let more = storage.linked_from.get(class).into_iter().flatten();
                linking.extend(more.filter(|y| !linking.contains(y)).copied().collect::<Vec<Sym>>());
            }
            self.redirect(old, value);
            let stored: BTreeMap<u32, Sym> = self.parts(value).into_iter().collect();
            let held: BTreeMap<u32, Sym> = self.parts(old).into_iter().collect();
            for (i, part) in &held {
                followed &= match stored.get(i) {
                    Some(new) if new != part => self.adopt(*part, *new),
                    Some(_) => true,
                    None => !self.referable(*part),
                };
            }
            // an inline struct the storage had no symbol for: what is not seen may point into it as well
            for (_, new) in stored.into_iter().filter(|(i, _)| unseen && !held.contains_key(i)) {
                self.expose(new, storage.escaped);
            }
        }
        let storage = self.obj_mut(old);
        (storage.vacant, storage.dead) = (false, true);
        followed
    }

    /// The struct value `n` was copied field by field into other storage, which keeps its own symbol (a whole store
    /// through a pointer): `n` is gone, and its fields hold nothing now. What they held, that storage holds alone —
    /// else an object `n` owned would have two holders, and [`State::parent`] could name the dead one.
    pub(super) fn spend(&mut self, n: Sym, fields: u32) {
        let obj = self.obj_mut(n);
        obj.dead = true;
        obj.cur.extend((0..fields).map(|i| (i, open::EMPTIED)));
        let ty = obj.ty;
        self.rare.moved_unnamed.insert(Some(ty));
    }

    /// The struct `o` and the structs stored inline in it lie in storage that pointers the state does not see may
    /// point into: they are not known to be new, nor to be linked by known objects only.
    pub(super) fn expose(&mut self, o: Sym, escaped: bool) {
        let obj = self.obj_mut(o);
        if obj.kind == Kind::New {
            obj.kind = Kind::Any;
        }
        obj.escaped |= escaped;
        obj.linked_from.clear();
        for (_, part) in self.parts(o) {
            self.expose(part, escaped);
        }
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

    /// Whether `p` was owned by one of `roots` at the start of the window through a chain of owner fields the
    /// state names (the parents of [`When::Start`]), every object strictly between them being one of `members` or
    /// destroyed by now.
    ///
    /// This is what the destruction proof of an `Owned(S.f)` class needs of a group member that a write in the
    /// window moved (the new head of a list whose old head was popped). By the invariant, an `f` link that was not
    /// written in the window points to an object its holder owned at the start. The objects that owned `p` then are
    /// the chain and what owned the root, since ownership is a tree. The chain holds no other `S` holder: a
    /// member destroyed with the group or an object destroyed before holds no link any more. The holder above the
    /// root and the links written in the window are checked by the caller. So no holder outside the group has a
    /// link to `p`, whatever was moved along the chain in the window. That `p` is destroyed with the group is not
    /// taken from the chain: members are what the roots own *now*.
    ///
    /// This function itself does not need that no `S` owns an `S`: the chain is excluded as holders by membership
    /// and `dead`. The proof it is a part of uses that fact in one place only: the holder of `S` above a root at
    /// the start is unique, so the holders the caller checks above each root are all the unwritten links into the
    /// group from outside. `owns_by_fields` therefore sees every path, owner fields and structs stored inline.
    ///
    /// `dead` on the chain means: the object was destroyed, its storage was overwritten, or its value was copied
    /// into other storage ([`State::spend`]); in each case the object the symbol named holds no link any more, and
    /// what took its place has a symbol of its own. Emptied storage ([`State::vacate`]) is never on the chain: it
    /// names no start values.
    pub(super) fn hung_at_start(
        &self,
        owner: &dyn Fn(TyId, u32) -> bool,
        p: Sym,
        roots: &[Sym],
        members: &[Sym],
    ) -> bool {
        let mut chain = vec![p];
        let mut cur = p;
        while let Some(q) = self.parent(owner, cur, When::Start) {
            if roots.contains(&q) {
                return true;
            }
            if chain.contains(&q) || !(members.contains(&q) || self.objs[q].dead) {
                return false;
            }
            chain.push(q);
            cur = q;
        }
        false
    }

    /// Whether `above` owned `p` at the start of the window (strictly: it is another object), as far as the state
    /// names the owners between them: the chain of the parents of [`When::Start`] leads from `p` up to `above`.
    pub(super) fn below_at_start(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym, above: Sym) -> bool {
        let mut chain = vec![p];
        let mut cur = p;
        while let Some(q) = self.parent(owner, cur, When::Start) {
            if q == above {
                return true;
            }
            if chain.contains(&q) {
                return false;
            }
            chain.push(q);
            cur = q;
        }
        false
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

    /// Makes the facts of [`State::within`] as precise as the known fields allow. `relevant(ty, below)`: the fields
    /// of the struct type `ty` through which it may own an object of struct type `below` (owner fields, and fields
    /// that store a struct inline).
    ///
    /// - *Up*: the object whose (unwritten) owner field holds `below` lies on the way, so it is within `above` too.
    /// - *Down*: if `above` can own `below` through one field only and that field (unwritten) holds another object,
    ///   `below` is within that object.
    pub(super) fn sharpen(
        &mut self,
        owner: &dyn Fn(TyId, u32) -> bool,
        relevant: &dyn Fn(TyId, TyId) -> std::sync::Arc<Vec<u32>>,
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
    use super::{Buf, Ix, IxAdd, Kind, Nums, Slot, State, V, When};
    use crate::datastructures::ir::mir::Local;
    use crate::datastructures::types::ty::TyId;

    /// A state with a boxed struct of two fields — a link to another object and `none` — that the owner in
    /// variable 1 and the link in field 0 of a third object point to.
    fn boxed() -> (State, [usize; 3]) {
        let mut st = State::default();
        let [o, target, linking] = [Kind::Old, Kind::Old, Kind::Old].map(|kind| st.add(TyId(1), kind));
        st.set(Slot::Field(o, 0), V::Ptr(target));
        st.set(Slot::Field(o, 1), V::None);
        st.set(Slot::Local(Local(1)), V::Ptr(o));
        st.set(Slot::Field(linking, 0), V::Ptr(o));
        (st, [o, target, linking])
    }

    #[test]
    fn a_new_object_is_found_once_an_array_holds_it_and_after_the_array_is_lost() {
        let mut st = State::default();
        let element = st.add(TyId(1), Kind::New);
        let array = st.add_buf(Buf::new(TyId(1), None, true));
        let (holder, link) = (Slot::Local(Local(1)), Slot::Local(Local(2)));
        st.set(holder, V::Buf(array));
        st.set(link, V::At(holder));
        assert!(st.may_be(TyId(1), false).is_empty());
        st.bufs[array].now.push(element);
        // (not as the value of storage that was not written since the start of the window)
        assert!(st.may_be(TyId(1), true).is_empty());
        assert_eq!(st.may_be(TyId(1), false), vec![element]);
        // who finds the link may write the array, and take the element out unseen
        st.lose(link);
        assert!(matches!(st.get(holder), Some(V::Unknown(_))));
        assert!(st.objs[element].escaped);
    }

    #[test]
    fn a_moved_value_keeps_its_symbol_and_the_pointers_follow_the_storage() {
        let (mut st, [o, target, linking]) = boxed();
        let shell = st.vacate(o, 2);
        // the value: alive, with its fields
        assert!(!st.objs[o].dead && !st.objs[o].vacant);
        assert_eq!((st.val(o, 0), st.val(o, 1)), (Some(V::Ptr(target)), Some(V::None)));
        // a pointer of unknown origin may denote the storage as well as the value
        assert_eq!(st.may_be(TyId(1), true), vec![o, target, linking, shell]);
        // the storage: no value, and what pointed to it still does
        assert!(st.objs[shell].dead && st.objs[shell].vacant && st.objs[shell].kind == Kind::Old);
        assert!(matches!((st.val(shell, 0), st.val(shell, 1)), (Some(V::Unknown(_)), Some(V::Unknown(_)))));
        assert_eq!(st.get(Slot::Local(Local(1))), Some(V::Ptr(shell)));
        assert_eq!(st.val(linking, 0), Some(V::Ptr(shell)));
        // the variable the value lay in holds the emptied storage
        st.set(Slot::Local(Local(2)), V::Agg(o));
        st.rehome(o, shell);
        assert_eq!(st.get(Slot::Local(Local(2))), Some(V::Agg(shell)));
        // a field stored in the emptied storage makes it an object again, which is not the moved value
        st.occupy(shell);
        st.set(Slot::Field(shell, 1), V::None);
        assert!(!st.objs[shell].dead && !st.objs[shell].vacant);
        assert_eq!(st.val(o, 0), Some(V::Ptr(target)));
    }

    #[test]
    fn a_new_object_stored_in_lost_storage_may_be_found_through_a_pointer_of_unknown_origin() {
        let mut st = State::default();
        let fresh = st.add(TyId(1), Kind::New);
        assert!(st.may_be(TyId(1), false).is_empty());
        st.lose(Slot::Local(Local(1)));
        st.set(Slot::Local(Local(1)), V::Ptr(fresh));
        assert!(matches!(st.get(Slot::Local(Local(1))), Some(V::Unknown(_))));
        assert_eq!(st.may_be(TyId(1), false), vec![fresh]);
    }

    #[test]
    fn the_links_stored_into_an_index_in_lost_storage_may_be_found_through_pointers_of_unknown_origin() {
        let mut st = State::default();
        let [holder, entry, held] = [Kind::New, Kind::New, Kind::New].map(|kind| st.add(TyId(1), kind));
        let mut ix = Ix::new(0, holder, false);
        ix.added.push(IxAdd { bucket: None, obj: entry, placed: Vec::new(), fresh: Vec::new() });
        st.ixs.push(ix.into());
        st.set(Slot::Field(holder, 0), V::Ix(0));
        st.set(Slot::Field(holder, 1), V::Ptr(held));
        st.lose(Slot::Field(holder, 0));
        st.lose(Slot::Field(holder, 1));
        assert_eq!(st.may_be(TyId(1), false), vec![entry, held]);
    }

    #[test]
    fn a_value_copied_into_storage_leaves_its_owned_objects_to_the_storage() {
        let owner = |_: TyId, i: u32| i == 0;
        let mut st = State::default();
        // a value built before the storage was emptied: it has the lower symbol
        let [value, child, storage] = [Kind::New, Kind::New, Kind::Old].map(|kind| st.add(TyId(1), kind));
        st.set(Slot::Field(value, 0), V::Ptr(child));
        st.set(Slot::Field(storage, 0), V::Ptr(child));
        st.spend(value, 2);
        assert!(st.objs[value].dead);
        assert_eq!(st.parent(&owner, child, When::Now), Some(storage));
    }

    #[test]
    fn a_value_stored_in_linked_storage_takes_the_links_and_is_no_longer_new() {
        let mut st = State::default();
        let [old, new, linking] = [Kind::Old, Kind::New, Kind::Old].map(|kind| st.add(TyId(1), kind));
        st.set(Slot::Local(Local(1)), V::Agg(old));
        st.set(Slot::Field(linking, 0), V::Ptr(old));
        assert!(st.referable(old) && !st.referable(new));
        assert!(st.adopt(old, new));
        assert!(st.objs[old].dead && st.objs[new].kind == Kind::Any);
        assert_eq!(st.val(linking, 0), Some(V::Ptr(new)));
        // a link into an inline struct follows to the inline struct of the stored value, or cannot be followed
        let [outer, inner, value, part] = [Kind::Old, Kind::Old, Kind::New, Kind::New].map(|kind| st.add(TyId(1), kind));
        st.set(Slot::Field(outer, 0), V::Agg(inner));
        st.set(Slot::Field(value, 0), V::Agg(part));
        st.set(Slot::Local(Local(2)), V::At(Slot::Field(inner, 1)));
        assert!(st.referable(outer));
        assert!(st.adopt(outer, value));
        assert_eq!(st.get(Slot::Local(Local(2))), Some(V::At(Slot::Field(part, 1))));
        assert!(st.objs[inner].dead && st.objs[part].kind == Kind::Any);
        let bare = st.add(TyId(1), Kind::New);
        assert!(!st.adopt(value, bare));
        // storage nothing can point to is given up with its value
        let [plain, next] = [Kind::New, Kind::New].map(|kind| st.add(TyId(1), kind));
        assert!(st.adopt(plain, next));
        assert!(st.objs[plain].dead && st.objs[next].kind == Kind::New);
    }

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

    #[test]
    fn the_successor_of_the_largest_constant_has_no_value() {
        let mut nums = Nums::default();
        let (top, zero, one) = (nums.constant(u128::MAX), nums.constant(0), nums.constant(1));
        let (next, two) = (nums.term(super::Op::Succ, vec![top]), nums.term(super::Op::Succ, vec![one]));
        assert!(nums.is(two, 2));
        // (`-1 + 1` of a signed type: neither a wrapped `0` nor anything else is assumed)
        assert_eq!((nums.equal(next, zero), nums.equal(next, two)), (None, None));
    }
}
