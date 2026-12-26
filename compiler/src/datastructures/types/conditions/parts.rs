//! Which parts of a value a condition reads: a write of any other part cannot change whether it holds.
//!
//! A condition reads the places it names, the lengths it names, and *everything* in a value it passes to a `@pure`
//! function by link (`below4(&xs)` reads the elements, `val(&o)` the payload): what the function does with it is not
//! looked at.

use super::{CondExpr, Term, TermStep};

/// A step from a value to a part of it, as far as conditions tell parts apart. Dereferences are no steps: a condition
/// that reads the target of an owner reads a part of the value that owns it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PartStep {
    /// the field (or the element of a tuple) with this index
    Field(u32),
    /// an element of a sequence, or the payload of an optional or enum: only `@pure` functions read them
    Inside,
}

impl<B: Clone + PartialEq> CondExpr<B> {
    /// Whether the condition may read the part `part` of the value at `base`, something in it or something it lies in.
    pub fn reads(&self, base: &B, part: &[PartStep]) -> bool {
        let mut found = false;
        self.map_terms(&mut |b, path, ty| {
            found |= b == base && overlap(path, part);
            Term::<()>::Place { base: (), path: Vec::new(), ty }
        });
        found
    }
}

/// Whether a term with the path `path` reads (something in) the part `part`. A path that ends reads all of the value
/// there: a number, or whatever a function gets a link to.
fn overlap(path: &[TermStep], part: &[PartStep]) -> bool {
    let steps = path.iter().filter(|s| **s != TermStep::Deref);
    steps.zip(part).all(|(read, step)| match (read, step) {
        (TermStep::Field { index, .. }, PartStep::Field(i)) => index == i,
        // (what lies in a sequence does not change its length)
        (TermStep::Len, _) => false,
        _ => true,
    })
}
