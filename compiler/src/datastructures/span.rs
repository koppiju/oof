/// A byte range `lo..hi` in the source text of a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Span {
    pub lo: usize,
    pub hi: usize,
}

impl Span {
    /// The bytes `lo..hi` of a file.
    pub fn new(lo: usize, hi: usize) -> Span {
        Span { lo, hi }
    }

    /// Whether `other` lies within this span.
    pub fn contains(self, other: Span) -> bool {
        self.lo <= other.lo && other.hi <= self.hi
    }

    /// The last byte of the span (the closing `}` of a block).
    pub fn last_byte(self) -> Span {
        Span::new(self.hi.saturating_sub(1).max(self.lo), self.hi)
    }

    /// The smallest span covering both `self` and `other`.
    pub fn to(self, other: Span) -> Span {
        Span {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }
}
