//! The audit of the link counts (`Config::audit_links`): an independent count of the links into every root, compared
//! with the count the program keeps.
//!
//! A copy of a link that the compiler does not count leaves the count of its root one too low. Nothing fails where
//! that happens: the lifetime check of the root passes later although a link still points into it, and safe code
//! reads freed memory. Running with every runtime operation kept (`--hbc=full`) does not help, because the retain
//! itself is what is missing. The audit finds such a copy from the other side: it follows the *values* instead of
//! the retains ([`LinkShadow`](crate::interpreter::shadow::LinkShadow)), so it knows how many live links point into
//! a root, and that number may never exceed the root's count.
//!
//! # What keeps the shadow
//!
//! - Every store of a value with its type ([`Machine::write`]: assignments, arguments, results, the elements
//!   `push`, `replace` and `swap` write, the results of tasks, the initial values of globals) records the links in
//!   the stored value ([`Machine::links_stored`]): the value is walked like the retain glue walks it, by its type and
//!   by the variants and optionals it holds.
//! - Evaluating `Operand::Move` forgets the links of the source ([`Machine::links_moved_out`]), a release forgets
//!   the released slot, `pop` the removed element; the memory forgets what is overwritten, freed or left by a
//!   returning frame, and moves the slots of copied bytes (the growth of element storage, `realloc`, `memmove`).
//!
//! Memory that keeps its old bytes without holding a value (moved-out places, dead locals) is why the shadow follows
//! operations instead of scanning memory by type.
//!
//! # What is checked, and when
//!
//! With the full instrumentation (`HbcMode::Full`) every link into a root is counted, and the audit is exact in one
//! direction. At every lifetime check of a root, which is where a count is read, and for the roots that are left
//! when `main` has returned:
//!
//! - the links the shadow knows may not be more than the count (an *under-count*: a link was stored without a retain).
//!
//! And at every release: it leaves no count below zero (the released link was never counted).
//!
//! In both modes, no retain or release finds its target in freed storage (an object destroyed while a link to it
//! existed).
//!
//! Together they find every link that is stored without a retain and released later, or alive when its root is
//! checked: the count of its root ends below zero, or the check sees one link more than the count.
//!
//! The comparison cannot be made earlier, where the link is stored or at the next release: an assignment stores
//! all links of a value before the retains after it count them one by one, and the release of the copied source
//! may come between the two (`x = copy y; release y; retain x`). For the same reason a lifetime check does not
//! compare while another task runs: it may have lost its turn between an assignment and its retains. A count *above* the shadow's number is not
//! reported either. It only makes a check fail that could pass, and the shadow may know fewer links than exist:
//! bytes copied by unsafe code count as moved, a destructor's receiver is not followed (it is a copy of the value
//! being destroyed), and a link that unsafe code makes from a raw pointer is unknown to it.
//!
//! With the optimized instrumentation the compiler leaves links uncounted on purpose (uncounted holders, erased
//! retains, links whose count nothing reads), so the comparison would report them. A count may fall below zero too:
//! retains are left out for each link, releases only for all links to a type (`hbc/lifetime.rs`, "Unread counts"), so
//! the release of a link may stay whose retain is gone. That is right as long as nothing reads the count. The audit
//! therefore marks the root ([`RootMeta::fell_below_zero`](crate::interpreter::roots::RootMeta)) and reports it at the
//! first operation that reads its count, whatever the count is by then: a counted link after the uncounted release
//! brings it back to zero, and a lifetime check would pass although the link exists. Two operations read counts:
//! the lifetime check, which the test of `unlinked(x)` runs too, and the isolation check.

use super::Machine;
use super::scheduler::{Task, TaskState};
use crate::datastructures::instrumentation::HbcMode;
use crate::datastructures::ir::mir::{Local, RETURN_PLACE};
use crate::datastructures::types::ty::TyId;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::{Addr, AllocKind};
use crate::utils::items;

/// How many holders of links a report names at most.
const HOLDERS_NAMED: usize = 8;

impl<'a> Machine<'a> {
    /// The value of type `ty` was stored at `addr`: the links it holds are live links into their roots from now on.
    #[inline]
    pub(crate) fn links_stored(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        if self.audit.is_none() || !self.layouts.stores_counted_links(ty) {
            return Ok(());
        }
        self.each_inline_link(addr, ty, &mut |m, slot, ty| {
            let v = m.read(ty, slot)?;
            if let (Some(root), Some(links)) = (m.link_root(ty, &v), m.mem.links()) {
                links.record(slot, root);
            }
            Ok(())
        })
    }

    /// The value of type `ty` at `addr` was moved out: its bytes stay, the links in them are no links any more.
    #[inline]
    pub(crate) fn links_moved_out(&mut self, addr: Addr, ty: TyId) {
        if self.audit.is_some() {
            let size = self.layouts.size(ty);
            self.mem.forget_links(addr, size);
        }
    }

    /// The receiver of the implicit destructor that was just entered is a copy of the value being destroyed
    /// (`DestructorArgs`): the links are those of the value, the copy holds none of its own.
    pub(crate) fn receiver_is_a_copy(&mut self) {
        let receiver = Local(1);
        let ty = self.frame().body.local(receiver).ty;
        self.links_moved_out(self.local_addr(receiver), ty);
    }

    /// The root with the key `root` was registered: no link points into it yet.
    #[inline]
    pub(crate) fn root_registered(&mut self, root: Addr) {
        if let Some(links) = self.mem.links() {
            links.root_registered(root);
        }
    }

    /// Audits the count of the root `root` after a release into it: with the full instrumentation it is not negative;
    /// with the optimized one, a root whose count is negative is marked for [`Self::audit_read`].
    #[inline]
    pub(crate) fn audit_released(&mut self, root: Addr) -> Run<()> {
        let count = self.roots.meta(root).count;
        if self.audit.is_none() || count >= 0 {
            return Ok(());
        }
        if self.audit == Some(HbcMode::Optimized) {
            let marked = std::mem::replace(&mut self.roots.meta(root).fell_below_zero, true);
            self.counts_below_zero += usize::from(!marked);
            return Ok(());
        }
        let root = self.describe_address(root);
        Err(self.wrong_count(format!("the link count of {root} fell to {count}: a link was released that was never counted")))
    }

    /// Audits the count of the root `root` where a check reads it: it never fell below zero.
    #[inline]
    pub(crate) fn audit_read(&mut self, root: Addr) -> Run<()> {
        if self.audit.is_none() || !self.roots.get(root).is_some_and(|m| m.fell_below_zero) {
            return Ok(());
        }
        let count = self.roots.meta(root).count;
        let root = self.describe_address(root);
        Err(self.wrong_count(format!(
            "a check reads the link count of {root}, which is {count} but fell below zero before: a link was released \
             that was never counted"
        )))
    }

    /// The number of roots whose count fell below zero, if the run audits the optimized instrumentation.
    pub(crate) fn counts_below_zero(&self) -> Option<usize> {
        (self.audit == Some(HbcMode::Optimized)).then_some(self.counts_below_zero)
    }

    /// Audits the count of the root `root` where a lifetime check reads it: it never fell below zero, and with the
    /// full instrumentation it covers every live link into the root.
    #[inline]
    pub(crate) fn audit_checked(&mut self, root: Addr) -> Run<()> {
        self.audit_read(root)?;
        if self.audit != Some(HbcMode::Full) || self.retains_pending() {
            return Ok(());
        }
        self.audit_covered(root)
    }

    /// Audits the counts of the roots that are left when `main` has returned (those of globals and of what they
    /// own): no retain is pending then, so with the full instrumentation each covers the live links into its root.
    pub(crate) fn audit_at_exit(&mut self) -> Run<()> {
        if self.audit != Some(HbcMode::Full) {
            return Ok(());
        }
        let linked = self.mem.links().map(|links| links.linked_roots()).unwrap_or_default();
        for root in linked {
            if self.roots.get(root).is_some() {
                self.audit_covered(root)?;
            }
        }
        Ok(())
    }

    /// The count of the registered root `root` is at least the number of live links into it.
    fn audit_covered(&mut self, root: Addr) -> Run<()> {
        let count = self.roots.meta(root).count;
        let linked = self.mem.links().map_or(0, |links| links.linked(root));
        if linked > count { Err(self.under_count(root, linked, count)) } else { Ok(()) }
    }

    /// Whether another task may have lost its turn between an assignment and the retains of the links it stored:
    /// the shadow knows these links already, their counts come when the task runs again. Every task may have,
    /// unless it has not begun, is done, or gave up its turn itself, waiting for a task or a lock.
    fn retains_pending(&self) -> bool {
        let settled = |t: &Task| !t.begun || t.state == TaskState::Done || t.wait.is_some() || t.pinned;
        self.tasks.iter().enumerate().any(|(t, task)| t != self.current && !settled(task))
    }

    /// Audits a retain or release of a link to `target`, which lies in no root: the storage must not have been freed.
    pub(crate) fn audit_target(&mut self, target: Addr) -> Run<()> {
        if self.audit.is_some() && self.mem.is_freed(target) {
            let object = self.describe_address(target);
            return Err(self.wrong_count(format!("a link to {object} is counted or released after the object was freed: it was destroyed while the link existed")));
        }
        Ok(())
    }

    /// The report of an under-count: the root, both numbers and where the links are.
    fn under_count(&mut self, root: Addr, linked: i64, count: i64) -> Stop {
        let slots = self.mem.links().map(|links| links.slots_into(root)).unwrap_or_default();
        let holders = self.holders(&slots);
        let root = self.describe_address(root);
        let links = if linked == 1 { "link points" } else { "links point" };
        self.wrong_count(format!(
            "{linked} live {links} into {root}, but its link count is {count}: a link was stored without being counted\n  \
             held by: {holders}"
        ))
    }

    /// What holds the links in `slots` (in ascending order), for a report: each local or object once, with the
    /// address of its first slot and the number of its slots; at most [`HOLDERS_NAMED`] of them.
    fn holders(&mut self, slots: &[Addr]) -> String {
        let mut holders: Vec<(String, Addr, usize)> = Vec::new();
        for slot in slots {
            let holder = self.describe_holder(*slot);
            match holders.last_mut() {
                Some((last, _, n)) if *last == holder => *n += 1,
                _ => holders.push((holder, *slot, 1)),
            }
        }
        let named = holders.iter().take(HOLDERS_NAMED).map(|(holder, first, n)| match n {
            1 => format!("{holder} ({:#x})", first.0),
            _ => format!("{holder} ({n} links, from {:#x})", first.0),
        });
        let more = holders.len().saturating_sub(HOLDERS_NAMED);
        let rest = if more > 0 { format!("; and {more} more") } else { String::new() };
        format!("{}{rest}", named.collect::<Vec<_>>().join("; "))
    }

    /// The stop of a failed audit, located at the current statement.
    fn wrong_count(&self, what: String) -> Stop {
        Stop::WrongCount(format!("{what}{}", self.location()))
    }

    /// The address as a report names it: what it lies in ([`Self::describe_holder`]) and the address itself.
    fn describe_address(&mut self, addr: Addr) -> String {
        format!("{} ({:#x})", self.describe_holder(addr), addr.0)
    }

    /// What the address lies in, as a report names it: the local of a frame, the global, or the heap object.
    fn describe_holder(&mut self, addr: Addr) -> String {
        match self.mem.kind(addr) {
            Some(AllocKind::Stack) => self.local_at(addr).unwrap_or_else(|| "the stack".to_string()),
            Some(AllocKind::Global) => {
                let global = self.globals.iter().find(|(_, a)| a.alloc() == addr.alloc()).map(|(def, _)| *def);
                match global {
                    Some(def) => format!("the global `{}`", items::item_path(self.program, def)),
                    None => "a global".to_string(),
                }
            }
            _ => format!("the heap object #{}", addr.alloc()),
        }
    }

    /// The local whose storage contains the stack address `addr`, named with its function: `` `kept` in `main` ``.
    fn local_at(&mut self, addr: Addr) -> Option<String> {
        let running = addr.alloc() == self.mem.stack();
        let frames = match running {
            true => &self.frames,
            false => &self.tasks.iter().find(|t| t.stack == addr.alloc())?.frames,
        };
        let frame = frames.iter().rev().find(|f| f.base <= addr.offset())?;
        let (body, offset) = (frame.body, addr.offset() - frame.base);
        let layout = std::rc::Rc::clone(&frame.layout);
        let local = (0..body.locals.len()).rev().find(|l| {
            let size = self.layouts.size(body.locals[*l].ty);
            layout.offsets[*l].is_some_and(|start| start <= offset && offset < start + size)
        })?;
        let function = items::item_path(self.program, body.owner);
        Some(match &body.locals[local].name {
            Some(name) => format!("`{name}` in `{function}`"),
            None if local == RETURN_PLACE.0 as usize => format!("the return value of `{function}`"),
            None => format!("the temporary `_{local}` in `{function}`"),
        })
    }
}
