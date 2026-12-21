//! Capability attributes (D170; book: `items/capabilities.md`): `@nowait`, `@nopanic` and `@noalloc`
//! promise that a function, and everything it may call, never blocks, never panics or never allocates heap memory.
//! `@pure` (D213) promises that a function has no side effects: it writes nothing its caller can see, reads no
//! mutable global, does no I/O and never waits, nor does anything it calls. Like the three *effect* capabilities
//! ([`Capability::EFFECTS`]) it is followed along calls, but on the MIR before hybrid borrow checking, since the
//! conditions analysis relies on it (`passes::report::capabilities::purity`).
//!
//! A function declares its capabilities with attributes; a function pointer type carries them as qualifiers
//! (`@nowait fn u0 (u8)`). The type checker checks the conversions between function types and the calls through
//! pointers in a function that declares capabilities; the capability check after hybrid borrow checking
//! (`passes::report::capabilities`) verifies every declaration against the function's body and everything it
//! calls.

use std::fmt;

use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;

/// One capability.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    /// never blocks: no lock that may wait, no join, no blocking system call
    NoWait,
    /// never panics: no runtime check that may fail, no explicit panic, no allocation (which panics when memory is
    /// exhausted)
    NoPanic,
    /// never allocates heap memory
    NoAlloc,
    /// has no side effects (D213): conditions and `assume` may call it
    Pure,
}

impl Capability {
    /// Every capability, in the order of the attribute table.
    pub const ALL: [Capability; 4] = [Capability::NoWait, Capability::NoPanic, Capability::NoAlloc, Capability::Pure];

    /// The capabilities checked transitively along calls (`passes::report::capabilities`): a call of a function with
    /// a body passes the callee's sites on to the caller, on the final bodies. `@pure` is followed along calls too,
    /// but before hybrid borrow checking (`passes::report::capabilities::purity`).
    pub const EFFECTS: [Capability; 3] = [Capability::NoWait, Capability::NoPanic, Capability::NoAlloc];

    /// The name of its attribute (`nowait`).
    pub fn name(self) -> &'static str {
        match self {
            Capability::NoWait => "nowait",
            Capability::NoPanic => "nopanic",
            Capability::NoAlloc => "noalloc",
            Capability::Pure => "pure",
        }
    }

    /// The capability whose attribute is named `name`.
    pub fn from_name(name: &str) -> Option<Capability> {
        Capability::ALL.into_iter().find(|c| c.name() == name)
    }

    /// What code that lacks it does, for messages: "may wait".
    pub fn violation(self) -> &'static str {
        match self {
            Capability::NoWait => "may wait",
            Capability::NoPanic => "may panic",
            Capability::NoAlloc => "may allocate",
            Capability::Pure => "may have side effects",
        }
    }

    fn bit(self) -> u8 {
        1 << self as u8
    }
}

impl fmt::Display for Capability {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "@{}", self.name())
    }
}

/// A set of capabilities.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Caps(u8);

impl Caps {
    /// No capability.
    pub const NONE: Caps = Caps(0);

    /// Whether `c` is one of these.
    pub fn contains(self, c: Capability) -> bool {
        self.0 & c.bit() != 0
    }

    /// Adds `c`.
    pub fn insert(&mut self, c: Capability) {
        self.0 |= c.bit();
    }

    /// Whether there is no capability.
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether every capability of `other` is one of these.
    pub fn includes(self, other: Caps) -> bool {
        other.0 & !self.0 == 0
    }

    /// The capabilities of `other` that these lack.
    pub fn missing(self, other: Caps) -> Caps {
        Caps(other.0 & !self.0)
    }

    /// The capabilities of either.
    pub fn union(self, other: Caps) -> Caps {
        Caps(self.0 | other.0)
    }

    /// The capabilities, in the order of [`Capability::ALL`].
    pub fn iter(self) -> impl Iterator<Item = Capability> {
        Capability::ALL.into_iter().filter(move |c| self.contains(*c))
    }
}

impl FromIterator<Capability> for Caps {
    fn from_iter<I: IntoIterator<Item = Capability>>(iter: I) -> Caps {
        let mut caps = Caps::NONE;
        for c in iter {
            caps.insert(c);
        }
        caps
    }
}

/// `@nowait @noalloc` (empty for no capabilities).
impl fmt::Display for Caps {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let names: Vec<String> = self.iter().map(|c| c.to_string()).collect();
        write!(f, "{}", names.join(" "))
    }
}

/// The capabilities a function declares, with the attributes that declare them (in the function's module).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct CapDecl {
    pub caps: Caps,
    pub attrs: Vec<(Capability, Span)>,
    /// the `@pure` trait member the function implements: an implementation of a `@pure` member is `@pure` without
    /// an attribute of its own (D213)
    pub pure_member: Option<DefId>,
}

impl CapDecl {
    /// Where `c` is declared.
    pub fn attr(&self, c: Capability) -> Option<Span> {
        self.attrs.iter().find(|(k, _)| *k == c).map(|(_, s)| *s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sets_of_capabilities() {
        let caps: Caps = [Capability::NoWait, Capability::NoAlloc].into_iter().collect();
        assert!(caps.contains(Capability::NoWait) && !caps.contains(Capability::NoPanic));
        assert_eq!(caps.to_string(), "@nowait @noalloc");
        let nowait: Caps = [Capability::NoWait].into_iter().collect();
        assert!(caps.includes(nowait) && !nowait.includes(caps));
        assert_eq!(nowait.missing(caps).iter().collect::<Vec<_>>(), [Capability::NoAlloc]);
        assert_eq!(Capability::from_name("nopanic"), Some(Capability::NoPanic));
        assert_eq!(Capability::from_name("static"), None);
        assert_eq!(Capability::from_name("pure"), Some(Capability::Pure));
        assert!(!Capability::EFFECTS.contains(&Capability::Pure));
    }
}
