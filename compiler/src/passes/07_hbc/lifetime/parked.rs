//! Links a callee *parks*: stores behind one of its parameters and reads back through another one that reaches the
//! same storage.
//!
//! Inside a callee a link read from the storage behind parameter `j` is labelled "found behind `j`" (`Carried(j)`),
//! whoever stored it there, and its summaries are stated in these terms: what it returns, what it stores where, and
//! where it moves owning values. The caller resolves them by looking at what is stored behind argument `j`. But the
//! callee may have stored the link there itself: `s.spot = some(p.here); t.spot?!` with `&mut shelf` given as `s`
//! and `t`, a desk argument that links to the shelf, or a link to the shelf that the callee stores behind another
//! parameter first (`k.sh = some(s)`). In the state before the call the shelf is empty, and the caller would see no
//! connection between what the callee reads there and the room the link really points to.
//!
//! So at a call the caller first applies to its state what the callee may store into storage of the caller's own
//! regions ([`LinkFlow::park`]): its `mixes`, the links it stores there that nobody follows (`stores_into`) and the
//! stores of a sealing callee, as weak updates, until nothing grows (a parked link may lead to storage behind which
//! the callee parks more). Everything the call does is then resolved in that state, which over-approximates the
//! storage at every point while the callee runs. A store into storage that belongs to no local of the caller needs
//! no such step: the link escapes there ([`LinkFlow::callee_effects`]), which opens its regions.
//!
//! Whether the callee reads a parked link back is not known: a link it derives from one is may-information. The
//! region analysis merges with what the callee reaches through parked links as with anything else it finds, and
//! also opens the regions it reaches only through them ([`LinkFlow::parked_regions`]): no check on them is proven
//! from that point on, and a holder labelled with them cannot make the program an error there (D124), which a link
//! the callee may as well not have read must not do. This covers the region events only. A link the callee returns
//! or stores is resolved in the parked state too, and the link flow does not tell the fields of one storage apart:
//! a callee that parks a link in `s.spot` and returns one read from `s.other` may return the parked one as far as
//! the caller can see, so a holder of the result that outlives the parked target is still an error (D124). A
//! field-sensitive park would accept such programs.
//!
//! # Parameter facts
//!
//! Whether a call passes a closed region to a parameter (`regions::passes_closed`, `sole_access`) is judged by what
//! the arguments let the callee find when it *starts*, in the state without the parked links. A link the callee
//! parks has one of two origins. It is derived from one of its parameters (labelled with that parameter in the
//! callee): storing it behind a parameter is an escape there, which opens the region of that parameter in the
//! callee's own body from the store on (`Escape::IntoParam`, `Step::OpenHere`), so no check of the callee on that
//! region is proven any more once the link may be read back; and storing it outside opens the region for the callers
//! as well. Or it is a link the callee found behind a parameter, and its target was then found when the callee
//! started, which the facts already take into account. A parked link points at nothing else (the targets of
//! [`LinkFlow::park`] are the arguments' links, storage they own, and what is found through them, transitively). So
//! the parked links add nothing to what the facts must exclude, and counting them refuted the facts of every
//! callee that stores a link into its own parameter's storage, even for its code before the store.

use std::collections::BTreeSet;

use super::link_flow::{Arg, ArgReach, LinkFlow, Pts, Reach, Root, Tgt};
use super::regions::RegionSummary;
use crate::datastructures::ir::mir::Operand;
use crate::datastructures::types::def::DefId;

impl LinkFlow<'_> {
    /// Applies to `s` what the callee `f`, given `given`, may store into the storage of the caller's regions (see the
    /// module documentation). Returns whether `s` changed.
    pub(super) fn park(&self, s: &mut Pts, f: DefId, given: &[Arg]) -> bool {
        let sums = self.summaries;
        let stores = |i: usize| self.stores_behind(f, i);
        if !(0..given.len()).any(stores) {
            return false;
        }
        let mut changed = false;
        loop {
            let mut grown = false;
            for (i, arg) in given.iter().enumerate().filter(|(i, a)| !a.targets.is_empty() && stores(*i)) {
                if arg.link && self.seals(f, i) {
                    grown |= self.sealed_stores(s, &arg.targets);
                    continue;
                }
                if sums.stores_into(f, i) != Some(false) {
                    grown |= self.weak_store(s, &self.reachable(s, &arg.targets), &[Tgt::Other].into());
                }
                for mix in sums.mixes(f, i) {
                    let Some(other) = given.get(mix.behind) else { continue };
                    let stored = arg.mixed(&mix, || self.reachable(s, &self.found_in(s, arg)));
                    grown |= self.weak_store(s, &self.behind(s, other, mix.reached), &stored);
                }
            }
            if !grown {
                return changed;
            }
            changed = true;
        }
    }

    /// The state `s` before a call of `f` with `args`, with the links the callee may park ([`Self::park`]); `None`
    /// if it parks none.
    pub(super) fn parked_state(&self, s: &Pts, f: DefId, args: &[Operand]) -> Option<Pts> {
        if !(0..args.len()).any(|i| self.stores_behind(f, i)) {
            return None;
        }
        let given: Vec<Arg> = args.iter().map(|a| self.arg(s, a)).collect();
        let mut parked = s.clone();
        self.park(&mut parked, f, &given).then_some(parked)
    }

    /// Whether the callee `f` may store links into what its parameter `i` gives access to, or behind another one.
    fn stores_behind(&self, f: DefId, i: usize) -> bool {
        self.summaries.stores_into(f, i) != Some(false) || !self.summaries.mixes(f, i).is_empty()
    }

    /// Adds the targets `tg` to the holders and carriers that the storage at `at` lies in (storage of no local of
    /// the function is left alone). Returns whether one of them grew.
    pub(super) fn weak_store(&self, s: &mut Pts, at: &BTreeSet<Tgt>, tg: &BTreeSet<Tgt>) -> bool {
        let into: BTreeSet<Tgt> = at.iter().copied().filter(|t| self.may_store_links(*t)).collect();
        let mut grown = false;
        for x in self.writable(s, &into) {
            let held = s.entry_or_default(x);
            let before = held.len();
            held.extend(tg.iter().copied());
            grown |= held.len() != before;
        }
        grown
    }

    /// Whether the callee `f` may turn the links it finds behind its parameter `j` into links of the caller or into
    /// moves of owning values: return links derived from them, store them elsewhere, or move owning values through
    /// them. (Storing links *through* them only says where the callee stores, which the caller resolves in the
    /// state with the parked links; keeping them is an escape.)
    pub(super) fn reads_found(&self, f: DefId, j: usize, summary: &RegionSummary) -> bool {
        let returned = self.summaries.returns(f, j);
        returned.found
            || returned.read
            || self.summaries.mixes(f, j).iter().any(|m| m.found)
            || summary.strays.iter().any(|(_, behind)| *behind == j)
            || summary.shuffles.contains(&j)
            || summary.stray_opens.contains(&j)
    }

    /// The regions a callee may reach only through the links it parks: what it finds behind the arguments `args`
    /// (for the arguments `read`) by `reaches`, resolved in the state with the parked links, and not in the state
    /// `s` without them. A region an argument points into itself is not counted: the callee reaches it through that
    /// argument anyway, and a link into it that the callee reads back is one its region summary allows for that
    /// argument.
    pub(super) fn parked_regions(&self, s: &Pts, args: &[Operand], reaches: &[ArgReach], read: impl Fn(usize) -> bool)
    -> Reach {
        let mut out = Reach::default();
        let read_args = args.iter().zip(reaches).enumerate().filter(|(j, _)| read(*j)).map(|(_, arg)| arg);
        for (a, reach) in read_args {
            let before = Reach::of_targets(&self.found_through(s, a));
            let new = |r: &Root| !before.roots.contains(r) && !reach.reach.roots.contains(r);
            out.roots.extend(reach.found.roots.iter().copied().filter(new));
            out.found.extend(reach.found.found.iter().copied().filter(|i| !before.found.contains(i)));
        }
        out
    }
}
