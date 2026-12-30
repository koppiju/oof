//! Objects that are taken out of their structure and put back *across calls* (optional parts of `structures.oof`):
//! between the two writes that take an object out and put it back, the structure is not in the shape its
//! invariants describe, and a call in between is where an analysis has to know what the callee does.
//!
//! - Search tree: a subtree is taken out of its slot with its parent link cleared, something is called (an empty
//!   function, a helper that reads the detached node, one that writes a scalar field of it through a link), and
//!   the subtree is put back by the same function (`hold_nop`, `hold_weigh`, `hold_touch`) or by a helper that
//!   gets the slot and the owner (`hold_put`); or it is returned by one helper and grafted in again by another
//!   (`take_sub` / `graft_sub`, in one function as `regraft`, or with the subtree in the variable `hsub` of the
//!   scenario across other operations).
//! - Lists: a node is popped by a helper, held (in a function: `roll`, `st_l_carry`, whose owner parameter holds
//!   it while the rest of its list is destroyed; or in the variable `hn`) and pushed back by a helper.
//! - N-ary tree: helpers take a child out with `swap_remove` or `pop` and clear its parent link, and `st_k_adopt`
//!   sets the link and pushes; the child goes back into the same node (`recycle`), is held by a function across
//!   the destruction of another subtree (`st_k_hold`; `st_k_carry` holds it in an owner parameter), or lives in
//!   `held` across other operations.
//!
//! The breakers keep a link that the missing write should have cleared or set, while the object is held across
//! the destruction of the link's target: a subtree or child taken out with its parent link in place and kept by
//! the caller (`bk_take_sub`, `bk_grab_kid`, `bk_take_back` for the `prev` of a list node), by the function that
//! destroys the tree itself (`bk_hold_wipe`, `bk_grab_wipe`) or through a callee (`bk_hold_call`, `st_k_bk_hold`),
//! or passed as an argument to a function that holds it while it calls the destroying one (`st_t_bk_keep`,
//! `st_k_bk_keep`); a helper that hangs the object below another node without setting the link (`bk_rehang`,
//! `bk_move_kid`); and a whole array of children moved into a local variable before its node is destroyed
//! (`bk_kids_local`).

use super::owned_arrays::Arrays;
use super::{Checksum, Scenario};
use crate::generator::script::Writes;

/// The probability, in percent, that a legal operation of a scenario with these shapes is one of them, and that
/// a breaker is.
pub(super) const SHARE: usize = 40;
pub(super) const BREAKER_SHARE: usize = 50;

impl Scenario {
    /// The variables that hold a detached list node and a detached subtree across operations.
    pub(super) fn declare_held(&mut self) {
        self.line("mut ?*mut StN hn = none");
        self.line("mut ?*mut StT hsub = none");
    }

    /// The key of a tree node: often one that was inserted.
    fn key(&mut self) -> usize {
        self.value() * 2 + self.rng.below(2)
    }

    /// Moves what the variable `held` owns into `consume` (a statement that uses it as `x`), if it owns anything.
    fn hand_over(&mut self, held: &str, consume: String) {
        self.line(format!("if some(x) = {held} {{ {consume} }}"));
        self.line(format!("{held} = none"));
    }

    /// An operation that holds a list node or a subtree across calls and keeps the invariants.
    pub(super) fn call_op(&mut self) {
        if self.rng.chance(40) { self.list_call_op() } else { self.tree_call_op() }
    }

    fn list_call_op(&mut self) {
        let (l, other) = self.lists();
        let (v, look) = (self.value(), self.rng.chance(50));
        match self.rng.below(13) {
            0..=2 => self.line(format!("if hn == none {{ hn = {l}.take_front() }}")),
            3..=4 => self.hand_over("hn", format!("{l}.put_back(x)")),
            5 => self.hand_over("hn", format!("{l}.put_front(x)")),
            6 => self.line(format!("if some(n) = &mut hn {{ st_n_set(n, {v}) }}")),
            7 => self.line("if some(n) = &hn { cs = (cs + st_n_peek(n)) % 1000 }"),
            8 => self.line("hn = none"),
            9..=10 => self.observe(format!("{l}.roll({look})")),
            // the node in an owner parameter while the rest of its list is destroyed
            _ => self.line(format!(
                "if some(x) = {l}.take_front() {{ cs = (cs + st_l_carry(x, &mut {l}, &mut {other})) % 1000 }}"
            )),
        }
    }

    fn tree_call_op(&mut self) {
        let key = self.key();
        match self.rng.below(15) {
            0 => self.observe(format!("t.hold_nop({key})")),
            1 => self.observe(format!("t.hold_weigh({key})")),
            2 => self.observe(format!("t.hold_touch({key})")),
            3..=4 => self.observe(format!("t.hold_put({key})")),
            5..=6 => self.observe(format!("t.regraft({key})")),
            // a subtree in a variable of the scenario: taken out, looked at, grafted in again, dropped
            7..=9 => self.line(format!("if hsub == none {{ hsub = t.take_sub({key}) }}")),
            10..=11 => {
                let into = if self.rng.chance(75) { "t" } else { "u" };
                self.hand_over("hsub", format!("{into}.graft_sub(x)"));
            }
            12..=13 => self.line("if some(s) = &hsub { cs = (cs + st_t_weigh(s)) % 1000 }"),
            _ => self.line("hsub = none"),
        }
    }

    /// An object that is held across the destruction of the target of a link it should not have any more.
    pub(super) fn call_breaker(&mut self) {
        let (l, _) = self.lists();
        let (key, other) = (self.key(), self.key());
        match self.rng.below(8) {
            // the last node of a list, taken out with its `prev` link in place
            0 => {
                self.line(format!("if hn == none {{ hn = {l}.bk_take_back() }}"));
                match self.rng.below(3) {
                    0 => self.line(format!("{l}.clear()")),
                    1 => self.line(format!("{l} = StL::empty()")),
                    _ => {}
                }
            }
            // a subtree with its parent link in place: in a variable of the scenario, of the function that
            // destroys the tree, of a function whose callee does, and in an owner parameter
            1..=2 => {
                self.line(format!("if hsub == none {{ hsub = t.bk_take_sub({key}) }}"));
                match self.rng.below(4) {
                    0..=1 => self.line("t = StTree::empty()"),
                    2 => self.line(format!("t.remove({other})")),
                    _ => {}
                }
            }
            3 => self.observe(format!("t.bk_hold_wipe({key})")),
            4 => self.observe(format!("t.bk_hold_call({key})")),
            5 => self.line(format!(
                "if some(x) = t.bk_take_sub({key}) {{ cs = (cs + st_t_bk_keep(x, &mut t)) % 1000 }}"
            )),
            // a subtree hung into the other tree by a helper that leaves its parent link
            _ => {
                self.line(format!("t.bk_rehang({key}, &mut u)"));
                if self.rng.chance(70) {
                    self.line("t = StTree::empty()");
                }
            }
        }
    }
}

impl Arrays {
    /// An operation that holds a child of an n-ary tree across calls and keeps the invariants.
    pub(super) fn tree_call_op(&mut self) {
        let ((t, _), (other, _)) = self.trees();
        let (at, gone) = (self.inner_node(), self.node());
        let flag = self.chance(50);
        match self.below(11) {
            0..=1 => self.observe(format!("{t}.recycle({at}, {flag})")),
            // a detached child in the variable of the scenario, put below a node of either tree later
            2..=4 => self.line(format!("if held == none {{ held = {t}.take_kid({at}, {flag}) }}")),
            5..=6 => {
                self.line(format!("if some(sub) = held {{ discard {t}.adopt_kid({gone}, sub) }}"));
                self.line("held = none");
            }
            // held by a function (in a variable, in an owner parameter) across the destruction of a subtree
            7..=8 => self.observe(format!("st_k_hold(&mut {t}, {at}, {gone})")),
            _ => {
                let into = if flag { t } else { other };
                let carried = format!("st_k_carry(sub, &mut {into}, {gone})");
                self.line(format!("if some(sub) = {t}.take_kid({at}, true) {{ cs = (cs + {carried}) % 1000 }}"));
            }
        }
    }

    /// A child that keeps its parent link while it is held across the destruction of its old parent.
    pub(super) fn tree_call_breaker(&mut self) {
        let ((t, root), _) = self.trees();
        let (at, to) = (self.inner_node(), self.node());
        match self.below(8) {
            // returned by a helper and kept by the caller
            0..=1 => {
                self.line(format!("if held == none {{ held = {t}.bk_grab_kid({at}) }}"));
                self.destroy(t, root, at);
            }
            // kept by the function that destroys the tree, by one whose callee does, and in an owner parameter
            2 => self.observe(format!("{t}.bk_grab_wipe({at})")),
            3 => self.observe(format!("st_k_bk_hold(&mut {t}, {at})")),
            4 => self.line(format!(
                "if some(sub) = {t}.bk_grab_kid({at}) {{ cs = (cs + st_k_bk_keep(sub, &mut {t})) % 1000 }}"
            )),
            // pushed below another node by a helper that leaves the parent link
            5..=6 => {
                self.line(format!("discard {t}.bk_move_kid({at}, {to})"));
                self.destroy(t, root, at);
            }
            // all children of a node in a local array while the node is destroyed
            _ => self.observe(format!("{t}.bk_kids_local({at})")),
        }
    }
}
