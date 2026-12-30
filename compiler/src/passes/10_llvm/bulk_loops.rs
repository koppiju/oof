//! Loops that copy or repeat plain data, one element per iteration: `for x in items { v.push(x) }`, `for x in s => x`,
//! `for i in 0..n { a[i] = b[i] }`, `new [x; n]`, `for i in 0..a.len { a[i] = x }`.
//!
//! LLVM does not turn such a loop into a `memcpy` or `memset` on its own: `push` may grow the array in every iteration,
//! and as far as LLVM knows, a store to an element may change the length or the address of either array. The MIR shows
//! that it does not. So the code generator makes the iterations of such a loop at once where the loop is entered
//! (`body/bulk.rs`) and sets the counter to its limit; the loop itself stays and finds nothing left to do.
//!
//! This is a question of code generation only: hybrid borrow checking, the reports, the static promises and the
//! interpreter see the loop as the program has it.
//!
//! **What is recognized** ([`BulkLoop`]): a loop whose iteration is one path from its header, which tests `counter <
//! limit`, back to it, and which on that path
//!
//! - computes values without side effects, into locals that are dead when the iteration ends,
//! - stores one element: it pushes onto a growable array, or writes the element at the counter of an array or slice;
//!   the value is the element at the counter of an array or slice (or that far behind a raw pointer), or does not
//!   change in the loop,
//! - counts the counter up by one.
//!
//! Everything else keeps a loop as it is: a check, a count of links, a destructor, a call, a second way out (a `break`,
//! or an invariant that is tested at run time).
//!
//! **Why it is the same.** An iteration has no other effect than its element, and none can fail or leave the loop,
//! except that `push` finds no memory left. What the path reads apart from the source element is the same in every
//! iteration:
//!
//! - no local of it is assigned in the loop,
//! - the element type stores no pointer ([`is_plain_data`]), so that a store of an element changes no address or
//!   length of an array, which are pointers' neighbours in the handle of an array or slice,
//! - a limit or a repeated value lies in a local whose address is never taken. (Pushes need no such condition: they
//!   write only to the array and its storage.)
//!
//! `unsafe` code cannot break this: it has undefined behavior if it reaches a pointer or handle as plain data.
//!
//! **What the generated code tests.** The loop may store to the source elements: `for i in 0..n { v.push(v[i]) }`, or
//! raw pointers into the same array. So the ranges read and written are compared, and the loop is left to run if they
//! overlap. For pushes, the range written is the whole storage of the array before it grows, for two reasons:
//! the growth frees it before the elements are copied, whereas the loop reads the first ones earlier; and the loop may
//! read elements that it has appended.
//!
//! **Growing once.** Pushing the elements one by one may grow the array several times, which a program can observe only
//! in these ways, and they stay the same:
//!
//! - the capacity afterwards decides which later push relocates the elements, and with them fails the relocation check
//!   if there is a link, or leaves a raw pointer dangling. The runtime therefore grows to the capacity that the single
//!   pushes reach (`oofrt_buffer_grow`);
//! - the relocation check: the loop makes and ends no link, so that all its growths find the links that the first one
//!   finds, and the storage of the later ones is new. A failed check or no memory left ends the program, and nothing in
//!   the loop can be seen before that;
//! - the metadata of the storage (links, owner) moves with it, once or several times.

use std::collections::{HashMap, HashSet};

use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BlockId, Body, Callee, Const, InstrId, Local, Operand, Origin, Place, Projection, Rvalue, StatementKind,
    Terminator, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;

/// Loops whose iteration is longer than this many blocks are not looked at further.
const MAX_BLOCKS: usize = 16;

/// A loop that copies or repeats elements (see the module documentation).
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BulkLoop {
    /// the blocks of an iteration, from the header to the latch
    pub(crate) blocks: Vec<BlockId>,
    pub(crate) counter: Local,
    /// the loop runs while the counter is below it: a constant or a whole local
    pub(crate) limit: Operand,
    pub(crate) target: BulkTarget,
    pub(crate) source: BulkSource,
}

/// Where the elements go.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum BulkTarget {
    /// they are pushed onto the growable array by a `push` with this origin, which has a site if its relocation check
    /// is not proven
    Push { array: Place, site: Option<InstrId>, origin: Origin },
    /// they are stored from the element at the counter on: this element
    Elements(Place),
}

/// What the elements are.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum BulkSource {
    /// the elements from the one at the counter on: this element
    Elements(Place),
    /// the values from the one at the counter on that lie behind the raw pointer in the local
    Behind(Local),
    /// the same value for all: a constant or a whole local
    Value(Operand),
}

/// What is known about the value of a local that an iteration has assigned.
#[derive(Debug, Clone)]
enum Known {
    /// the value of the counter in this iteration (`usize` or another integer type)
    Counter,
    /// whether the counter is below the limit
    Below(Local, Operand),
    /// the bits of the element at the counter: this place
    Element(Place),
    /// the raw pointer in the local, moved forward by the counter
    Pointer(Local),
    /// the bits of the value at that place
    Behind(Local),
    /// the bits of an operand that does not change in the loop
    Fixed(Operand),
    /// a value without side effects
    Other,
}

/// The path of an iteration, as far as it has been followed.
struct Iteration<'b> {
    tcx: &'b TyCx<'b>,
    body: &'b Body,
    known: HashMap<Local, Known>,
    /// the locals read before the iteration assigned them: the loop must not assign them at all
    fixed: HashSet<Local>,
    /// the locals assigned after the test of the counter that have not died since
    alive: HashSet<Local>,
    guard: Option<(Local, Operand)>,
    counted: bool,
    effect: Option<(BulkTarget, BulkSource)>,
}

/// The loops of `body` that copy or repeat plain data, by their headers. `addressed` are the locals whose address the
/// body takes.
pub(crate) fn bulk_loops(tcx: &TyCx, body: &Body, addressed: &HashSet<Local>) -> HashMap<BlockId, BulkLoop> {
    // the latch of a loop comes after its header
    let back_edges = body.blocks.iter().enumerate().filter_map(|(b, block)| match block.terminator.kind {
        TerminatorKind::Goto(header) if header.0 as usize <= b => Some(header),
        _ => None,
    });
    let headers: HashSet<BlockId> = back_edges.collect();
    let bulk = |header| Iteration::new(tcx, body).follow(header, addressed).filter(|l| l.stores_plain_data(tcx, body));
    headers.into_iter().filter_map(|header| Some((header, bulk(header)?))).collect()
}

impl BulkLoop {
    fn stores_plain_data(&self, tcx: &TyCx, body: &Body) -> bool {
        let elem = match &self.target {
            BulkTarget::Push { array, .. } => match tcx.place_ty_id(&body.locals, array).map(|t| tcx.kind(t)) {
                Some(TyKind::Buffer(elem)) => Some(*elem),
                _ => None,
            },
            BulkTarget::Elements(element) => tcx.place_ty_id(&body.locals, element),
        };
        elem.is_some_and(|elem| is_plain_data(tcx, elem))
    }
}

/// Whether a value of type `ty` is nothing but its bytes: it has some, and it stores no pointer of any kind.
fn is_plain_data(tcx: &TyCx, ty: TyId) -> bool {
    let plain = |k: &TyKind| {
        matches!(
            k,
            TyKind::Unit
                | TyKind::Bool
                | TyKind::Char
                | TyKind::Int(_)
                | TyKind::Float(_)
                | TyKind::Struct { .. }
                | TyKind::Enum { .. }
                | TyKind::EnumSet(_)
                | TyKind::Array { .. }
                | TyKind::Optional(_)
        )
    };
    !tcx.is_zst(ty) && !tcx.reaches(ty, true, &|k| !plain(k))
}

impl<'b> Iteration<'b> {
    fn new(tcx: &'b TyCx<'b>, body: &'b Body) -> Self {
        Iteration {
            tcx,
            body,
            known: HashMap::new(),
            fixed: HashSet::new(),
            alive: HashSet::new(),
            guard: None,
            counted: false,
            effect: None,
        }
    }

    /// Follows the path from `header` back to it; `None` if the loop is not one to do at once.
    fn follow(mut self, header: BlockId, addressed: &HashSet<Local>) -> Option<BulkLoop> {
        let mut blocks = Vec::new();
        let mut at = header;
        loop {
            if blocks.len() == MAX_BLOCKS {
                return None;
            }
            blocks.push(at);
            let block = &self.body.blocks[at.0 as usize];
            for statement in &block.statements {
                self.statement(&statement.kind)?;
            }
            at = self.terminator(&block.terminator)?;
            if at == header {
                break;
            }
        }
        let ((counter, limit), (target, source)) = (self.guard?, self.effect?);
        // the locals that every iteration reads must stay the same: a store to an element may change a local whose
        // address is known, but a push writes only to the array and its storage
        let hidden = |l: Local| matches!(target, BulkTarget::Push { .. }) || !addressed.contains(&l);
        let hidden_operand = |op: &Operand| op.place().is_none_or(|p| hidden(p.local));
        let hidden_source = match &source {
            BulkSource::Value(value) => hidden_operand(value),
            BulkSource::Behind(pointer) => hidden(*pointer),
            BulkSource::Elements(_) => true,
        };
        let same = self.counted && self.alive.is_empty() && hidden(counter) && hidden_operand(&limit) && hidden_source;
        same.then_some(BulkLoop { blocks, counter, limit, target, source })
    }

    /// The effect of a statement; `None` if it has one that an iteration must not have.
    fn statement(&mut self, statement: &StatementKind) -> Option<()> {
        match statement {
            StatementKind::Nop | StatementKind::StorageLive(_) => Some(()),
            StatementKind::StorageDead(l) => {
                self.alive.remove(l);
                Some(())
            }
            StatementKind::Assign(place, value) => match place.whole_local().filter(|_| !self.is_shared(place)) {
                Some(l) => self.assign(l, value),
                None => {
                    let Rvalue::Use(value) = value else { return None };
                    let source = self.source(value)?;
                    let element = self.element(place)?;
                    self.store(BulkTarget::Elements(element), source)
                }
            },
            _ => None,
        }
    }

    /// The assignment of `value` to the local `l`.
    fn assign(&mut self, l: Local, value: &Rvalue) -> Option<()> {
        if let Some((counter, _)) = &self.guard
            && *counter == l
        {
            let counts = !self.counted && self.is_next(l, value);
            self.counted = true;
            return counts.then_some(());
        }
        let known = self.value(value)?;
        // an assignment of a local that was read before is one that the next iteration sees
        if self.fixed.contains(&l) {
            return None;
        }
        if self.guard.is_some() {
            self.alive.insert(l);
        }
        self.known.insert(l, known);
        Some(())
    }

    /// Whether `value` is the counter `counter` plus one.
    fn is_next(&self, counter: Local, value: &Rvalue) -> bool {
        let Rvalue::UncheckedBinary(BinOp::Add, a, Operand::Const(Const::Int { value: 1, .. } | Const::Char(1))) =
            value
        else {
            return false;
        };
        a.place().and_then(Place::whole_local) == Some(counter)
    }

    /// What is known about the value `value`; `None` if computing it may have an effect (a panic, an allocation).
    fn value(&mut self, value: &Rvalue) -> Option<Known> {
        Some(match value {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::Cast(op, to) => match self.operand(op) {
                known @ (Known::Element(_) | Known::Behind(_)) if self.keeps_bits(op, *to) => known,
                _ => Known::Other,
            },
            Rvalue::Binary(BinOp::Lt, a, b) => match (self.operand(a), self.operand(b)) {
                // the test of the counter comes first, so the counter looks like any other local until then
                (Known::Fixed(Operand::Copy(a)), Known::Fixed(limit)) if self.guard.is_none() => {
                    a.whole_local().map_or(Known::Other, |counter| Known::Below(counter, limit))
                }
                _ => Known::Other,
            },
            // (a sum of integers is checked, unlike that of a raw pointer and an index)
            Rvalue::Binary(BinOp::Add, pointer, index) if self.is_raw_pointer(pointer) => {
                match (self.operand(pointer), self.operand(index)) {
                    (Known::Fixed(Operand::Copy(pointer)), Known::Counter) => {
                        pointer.whole_local().map_or(Known::Other, Known::Pointer)
                    }
                    _ => Known::Other,
                }
            }
            Rvalue::Binary(BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne, a, b)
            | Rvalue::UncheckedBinary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => {
                self.operand(a);
                self.operand(b);
                Known::Other
            }
            Rvalue::Len(place) => {
                self.read(place);
                Known::Other
            }
            _ => return None,
        })
    }

    /// Whether a cast of `op` to the type `to` keeps the bits: between integers and characters of the same size.
    fn keeps_bits(&self, op: &Operand, to: TyId) -> bool {
        let bits = |ty: TyId| match self.tcx.kind(ty) {
            TyKind::Char => Some(8),
            TyKind::Int(int) => Some(int.bits()),
            _ => None,
        };
        let from = op.place().and_then(|p| self.tcx.place_ty_id(&self.body.locals, p)).and_then(bits);
        from.is_some() && from == bits(to)
    }

    fn is_raw_pointer(&self, op: &Operand) -> bool {
        let ty = op.place().and_then(|p| self.tcx.place_ty_id(&self.body.locals, p));
        ty.is_some_and(|t| matches!(self.tcx.kind(t), TyKind::Raw { .. }))
    }

    /// What is known about the value of `op`.
    fn operand(&mut self, op: &Operand) -> Known {
        let place = match op {
            Operand::Const(_) => return Known::Fixed(op.clone()),
            Operand::Copy(place) | Operand::Move(place) => place,
        };
        if self.is_shared(place) {
            return Known::Other;
        }
        if let Some(l) = place.whole_local() {
            if let Some(known) = self.known.get(&l) {
                return known.clone();
            }
            if self.guard.as_ref().is_some_and(|(counter, _)| *counter == l) {
                return if self.counted { Known::Other } else { Known::Counter };
            }
            self.fixed.insert(l);
            return Known::Fixed(Operand::Copy(place.clone()));
        }
        if let ([Projection::Deref], Some(Known::Pointer(pointer))) =
            (&place.projection[..], self.known.get(&place.local))
        {
            return Known::Behind(*pointer);
        }
        self.element(place).map_or(Known::Other, Known::Element)
    }

    /// `place` if it is the element at the counter of an array or slice that is the same in every iteration, written
    /// with the counter itself as its index.
    fn element(&mut self, place: &Place) -> Option<Place> {
        self.read(place);
        let (Projection::Index(index), array) = place.projection.split_last()? else { return None };
        let array = Place { projection: array.to_vec(), ..place.clone() };
        if self.is_shared(place) || array.locals().any(|l| self.known.contains_key(&l)) {
            return None;
        }
        let (counter, _) = self.guard.as_ref().filter(|_| !self.counted)?;
        let at_counter = index == counter || matches!(self.known.get(index), Some(Known::Counter));
        (at_counter && !array.uses_local(*counter)).then(|| array.project(Projection::Index(*counter)))
    }

    /// Records the locals that reading `place` reads.
    fn read(&mut self, place: &Place) {
        let counter = self.guard.as_ref().map(|(counter, _)| *counter);
        self.fixed.extend(place.locals().filter(|l| !self.known.contains_key(l) && Some(*l) != counter));
    }

    /// Whether `place` lies in a global or a shared-mutable variable, which other tasks may use.
    fn is_shared(&self, place: &Place) -> bool {
        place.global.is_some() || place.locals().any(|l| self.body.local(l).sync)
    }

    /// The value `op` as the source of the elements.
    fn source(&mut self, op: &Operand) -> Option<BulkSource> {
        match self.operand(op) {
            Known::Element(element) => Some(BulkSource::Elements(element)),
            Known::Behind(pointer) => Some(BulkSource::Behind(pointer)),
            Known::Fixed(value) => Some(BulkSource::Value(value)),
            _ => None,
        }
    }

    /// The one effect of the iteration: `source` is stored to `target`.
    fn store(&mut self, target: BulkTarget, source: BulkSource) -> Option<()> {
        let first = self.guard.is_some() && self.effect.is_none();
        self.effect = Some((target, source));
        first.then_some(())
    }

    /// The block after a terminator, on the way back to the header.
    fn terminator(&mut self, terminator: &Terminator) -> Option<BlockId> {
        match &terminator.kind {
            TerminatorKind::Goto(next) => Some(*next),
            TerminatorKind::If { cond, then, else_ } => {
                let cond = self.operand(cond);
                match (self.is_unreachable(*then), self.is_unreachable(*else_)) {
                    (false, true) => return Some(*then),
                    (true, false) => return Some(*else_),
                    _ => {}
                }
                let Known::Below(counter, limit) = cond else { return None };
                if self.guard.is_some() || limit.place().and_then(Place::whole_local) == Some(counter) {
                    return None;
                }
                // until here, the counter looked like a local that does not change
                self.fixed.remove(&counter);
                for known in self.known.values_mut() {
                    if matches!(known, Known::Fixed(op) if op.place().is_some_and(|p| p.uses_local(counter))) {
                        *known = Known::Counter;
                    }
                }
                self.guard = Some((counter, limit));
                Some(*then)
            }
            TerminatorKind::Call {
                callee: Callee::Intrinsic { kind: Intrinsic::Push, site }, args, target, ..
            } => {
                let [array, value] = args.as_slice() else { return None };
                let array = array.place()?;
                let source = self.source(value)?;
                self.read(array);
                if self.is_shared(array) || array.locals().any(|l| self.known.contains_key(&l) || self.is_counter(l)) {
                    return None;
                }
                self.store(BulkTarget::Push { array: array.clone(), site: *site, origin: terminator.origin }, source)?;
                Some(*target)
            }
            _ => None,
        }
    }

    fn is_counter(&self, l: Local) -> bool {
        self.guard.as_ref().is_some_and(|(counter, _)| *counter == l)
    }

    /// Whether control never reaches `block`: an invariant that hybrid borrow checking has proven leads there if it
    /// does not hold.
    fn is_unreachable(&self, block: BlockId) -> bool {
        matches!(self.body.blocks[block.0 as usize].terminator.kind, TerminatorKind::Unreachable)
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::datastructures::dependencies::Dependencies;
    use crate::driver::{Checked, Options, check};
    use crate::passes::llvm::body::addressed_locals;
    use crate::passes::resolver::Overlay;

    /// The bulk loops of the function `f` of the program with the function `source`.
    fn loops_of(source: &str) -> Vec<BulkLoop> {
        let path = PathBuf::from("test.oof");
        let mut sources = Overlay::default();
        sources.set(path.clone(), format!("{source}\nu8 main() {{ 0 }}\n"));
        let checked = check(&path, &Dependencies::default(), &sources, Options::default());
        let Checked { program, typed, mir, .. } = checked
            .unwrap_or_else(|r| panic!("errors: {:?}", r.diags.iter().map(|d| d.msg.clone()).collect::<Vec<_>>()));
        let root = program.root;
        let body = mir.bodies.values().find(|b| {
            let def = program.defs.get(b.owner);
            def.name == "f" && def.module == root
        });
        let body = body.expect("the function `f`");
        bulk_loops(&TyCx::new(&program, &typed), body, &addressed_locals(body)).into_values().collect()
    }

    fn pushes(source: &str) -> bool {
        matches!(loops_of(source).as_slice(), [BulkLoop { target: BulkTarget::Push { .. }, .. }])
    }

    fn writes(source: &str) -> bool {
        matches!(loops_of(source).as_slice(), [BulkLoop { target: BulkTarget::Elements(_), .. }])
    }

    #[test]
    fn copies_and_fills_are_bulk_loops() {
        assert!(pushes("pub [u32] f([]u32 s) { for x in s => x }"));
        assert!(pushes("pub u0 f(&mut [u32] v, []u32 s) { for x in s { v.push(x) } }"));
        assert!(pushes("pub u0 f(&mut [u32] v, []u32 s) { for i in 0..s.len { v.push(s[i]) } }"));
        assert!(pushes("pub [char] f([]u8 s) { for x in s => x as char }"));
        assert!(pushes("pub [u32] f() { new [7; 1000] }"));
        assert!(pushes("pub [u32] f(i32 n, u32 x) { for _ in 0..n => x }"));
        assert!(pushes("pub u0 f(&mut [char] v, #u8 p, usize n) { for i in 0..n { v.push(unsafe *p[i] as char) } }"));
        assert!(writes("pub u0 f([]mut u32 a, u32 x) { for i in 0..a.len { a[i] = x } }"));
        let copy = "n := if a.len < b.len { a.len } else { b.len }\n for i in 0..n ensure n <= b.len { a[i] = b[i] }";
        assert!(writes(&format!("pub u0 f([]mut u32 a, []u32 b) {{ {copy} }}")));
    }

    #[test]
    fn the_source_of_an_element_is_the_place_at_the_counter() {
        let loops = loops_of("pub u0 f(&mut [u32] v, []u32 s) { for i in 0..s.len { v.push(s[i]) } }");
        let [BulkLoop { counter, source: BulkSource::Elements(element), .. }] = loops.as_slice() else {
            panic!("{loops:?}")
        };
        assert_eq!(element.projection, [Projection::Index(*counter)]);
    }

    #[test]
    fn a_value_that_changes_or_escapes_is_none() {
        for body in [
            // computed from the element or the counter
            "for x in s { v.push(x +% 1) }",
            "for i in 0..s.len { v.push(i as u32) }",
            // the value of the iteration before
            "mut u32 last = 0\n for x in s { v.push(last)\n last = x }",
            // the last element is used after the loop
            "mut u32 last = 0\n for x in s { v.push(x)\n last = x }\n v.push(last)",
            // the counter, by another name
            "for i in 0..s.len { j := i\n v.push(j as u32) }",
            "for i in 0..s.len { v.push(s[s.len -% 1 -% i]) }",
        ] {
            let loops = loops_of(&format!("pub u0 f(&mut [u32] v, []u32 s) {{ {body} }}"));
            assert_eq!(loops, [], "{body}");
        }
    }

    #[test]
    fn only_plain_data_is_copied_at_once() {
        assert_eq!(loops_of("pub [[]char] f([][]char s) { for x in s => x }"), []);
        assert_eq!(loops_of("pub [#u8] f([]#u8 s) { for x in s => x }"), []);
        assert_eq!(loops_of("pub [u32] f([]u8 s) { for x in s => x as u32 }"), []);
        assert!(pushes("pub [?(u8, f64)] f([]?(u8, f64) s) { for x in s => x }"));
    }

    #[test]
    fn a_loop_that_does_more_than_store_an_element_is_none() {
        for body in [
            "for x in s { if x == 0 { break }\n v.push(x) }",
            "for x in s { if x != 0 { v.push(x) } }",
            "for x in s { v.push(x)\n v.push(x) }",
            "for x in s { v.push(x)\n n += 1 }",
            "for x in s { v.push(x)\n g(x) }",
            "for x in s { v.push(x / n) }",
        ] {
            let f = format!("pub u0 f(&mut [u32] v, []u32 s, u32 k) {{ mut u32 n = k\n {body}\n g(n) }}");
            let source = format!("u0 g(u32 x) {{ discard x }}\n{f}");
            assert_eq!(loops_of(&source), [], "{body}");
        }
    }
}
