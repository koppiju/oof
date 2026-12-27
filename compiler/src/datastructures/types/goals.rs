//! The questions "does the type implement the trait?" that are being answered, and the answers found so far. Types can
//! contain each other (`struct Tree(?*Tree left)`), so an answer may rest on a question that is still open. Such a
//! question is assumed to hold: a trait is implemented unless something speaks against it.
//!
//! An answer that rests on an open question is only provisional. Forgetting it would be right too, but `n` structs that
//! all contain each other would then be asked about in every order, which takes `n!` steps. So it is kept until the
//! question at the bottom of the cycle is answered: with "yes", all answers that rest on it become final; with "no", they
//! are dropped and found anew. "No" is always final, since it was found although everything open was assumed.

use std::collections::HashMap;

use super::def::DefId;
use super::ty::TyId;

/// Does this type implement this trait?
pub type Goal = (TyId, DefId);

#[derive(Default)]
pub struct Goals {
    /// the goals being decided, outermost first
    open: Vec<OpenGoal>,
    /// the goals answered with "yes" that rest on an open goal, in the order of the answers
    provisional: Vec<Goal>,
    states: HashMap<Goal, State>,
    /// whether answers hold beyond the outermost goal
    lasting: bool,
}

struct OpenGoal {
    goal: Goal,
    /// the outermost open goal that the answer rests on so far, by its index; its own index if on none further out
    rests_on: usize,
    /// the number of provisional answers when it was opened: the later ones were found for it
    first_provisional: usize,
}

#[derive(Clone, Copy)]
enum State {
    /// by its index in [`Goals::open`]
    Open(usize),
    /// by its index in [`Goals::provisional`]
    Provisional(usize),
    Final(bool),
}

impl Goals {
    /// Goals whose answers never change, because the types are concrete and all impls are known.
    pub fn lasting() -> Goals {
        Goals { lasting: true, ..Goals::default() }
    }

    /// The answer to `goal`, if there is one or it can be assumed. If not, the goal is open from now on:
    /// [`Self::close`] has to follow.
    pub fn answer_or_open(&mut self, goal: Goal) -> Option<bool> {
        let rests_on = match self.states.get(&goal) {
            None => {
                let index = self.open.len();
                self.open.push(OpenGoal { goal, rests_on: index, first_provisional: self.provisional.len() });
                self.states.insert(goal, State::Open(index));
                return None;
            }
            Some(State::Final(holds)) => return Some(*holds),
            Some(State::Open(index)) => *index,
            // it was found for the innermost goal that was open then and still is; what else it rests on is noted there
            Some(State::Provisional(at)) => self.open.partition_point(|o| o.first_provisional <= *at) - 1,
        };
        self.rest_on(rests_on);
        Some(true)
    }

    /// Answers the goal that was opened last.
    pub fn close(&mut self, holds: bool) {
        let closed = self.open.pop().expect("a goal is open");
        let found_for_it = closed.first_provisional..;
        let state = if !holds {
            for goal in self.provisional.drain(found_for_it) {
                self.states.remove(&goal);
            }
            State::Final(false)
        } else if closed.rests_on == self.open.len() {
            for goal in self.provisional.drain(found_for_it) {
                self.states.insert(goal, State::Final(true));
            }
            State::Final(true)
        } else {
            self.rest_on(closed.rests_on);
            self.provisional.push(closed.goal);
            State::Provisional(self.provisional.len() - 1)
        };
        self.states.insert(closed.goal, state);
        if self.open.is_empty() && !self.lasting {
            self.states.clear();
        }
    }

    /// Notes that the innermost open goal rests on the open goal with this index.
    fn rest_on(&mut self, index: usize) {
        if let Some(innermost) = self.open.last_mut() {
            innermost.rests_on = innermost.rests_on.min(index);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A type implements the trait unless it is refused or one of its parts does not; a part is one of several types, any
    /// of which is enough (as an impl or a derivation is).
    struct Graph {
        refused: Vec<bool>,
        parts: Vec<Vec<Vec<usize>>>,
    }

    impl Graph {
        fn random(next: &mut impl FnMut(usize) -> usize) -> Graph {
            let n = 1 + next(7);
            let refused = (0..n).map(|_| next(6) == 0).collect();
            let parts = |next: &mut dyn FnMut(usize) -> usize| {
                (0..next(4)).map(|_| (0..1 + next(2)).map(|_| next(n)).collect()).collect()
            };
            Graph { refused, parts: (0..n).map(|_| parts(next)).collect() }
        }

        /// What holds when everything is assumed and then taken back as long as something speaks against it.
        fn expected(&self) -> Vec<bool> {
            let mut holds = vec![true; self.parts.len()];
            loop {
                let next: Vec<bool> = (0..holds.len())
                    .map(|i| !self.refused[i] && self.parts[i].iter().all(|any| any.iter().any(|p| holds[*p])))
                    .collect();
                if next == holds {
                    return holds;
                }
                holds = next;
            }
        }

        fn ask(&self, goals: &mut Goals, i: usize, steps: &mut usize) -> bool {
            if let Some(answer) = goals.answer_or_open((TyId(i as u32), DefId(0))) {
                return answer;
            }
            *steps += 1;
            let holds = !self.refused[i]
                && self.parts[i].iter().all(|any| any.iter().any(|p| self.ask(goals, *p, steps)));
            goals.close(holds);
            holds
        }
    }

    /// Random types that contain each other, asked about in every order of the first question.
    #[test]
    fn answers_do_not_depend_on_the_order_of_the_questions() {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 33) as usize % n
        };
        let mut refusals = 0;
        for _ in 0..100_000 {
            let graph = Graph::random(&mut next);
            let expected = graph.expected();
            refusals += expected.iter().filter(|holds| !**holds).count();
            let first = next(expected.len());
            for mut goals in [Goals::default(), Goals::lasting()] {
                for i in (first..expected.len()).chain(0..first) {
                    assert_eq!(graph.ask(&mut goals, i, &mut 0), expected[i], "{i} of {:?} {:?}", graph.refused, graph.parts);
                }
                assert!(goals.open.is_empty() && goals.provisional.is_empty());
            }
        }
        assert!(refusals > 10_000, "{refusals}");
    }

    /// Each of 40 types that all contain each other is decided once, and a few times more if one of them is refused.
    #[test]
    fn types_that_contain_each_other_are_decided_in_few_steps() {
        for refused in [None, Some(39)] {
            let n = 40;
            let parts = (0..n).map(|_| (0..n).map(|p| vec![p]).collect()).collect();
            let graph = Graph { refused: (0..n).map(|i| Some(i) == refused).collect(), parts };
            let mut steps = 0;
            assert_eq!(graph.ask(&mut Goals::default(), 0, &mut steps), refused.is_none());
            assert!(steps <= n * n, "{steps}");
        }
    }
}
