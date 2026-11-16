//! Lifetime checks (`L`) and relocation checks (`R`).
//!
//! # Links into local variables (header-free roots)
//!
//! A *holder* is a local variable (or temporary) whose type is a link, a slice, or an optional of those (or the
//! `Fallible` result of a call returning one; its value is moved out of the `Payload` on success). The
//! [`LinkFlow`] analysis ([`link_flow`]) computes, flow-sensitively, which link values each holder may contain, as a set of
//! targets: `Local(x)` (a link into the storage of local `x` of this function), `Param(i)` (derived from link
//! parameter `i`) or `Other` (anything else: links loaded from heap objects, struct fields, call results).
//!
//! A local `x` that is the target of some link is **header-free** (it needs no link count, `Body::uncounted_roots`)
//! if
//!
//! 1. no link that may point into `x` *escapes*: it is only ever stored into whole holder locals of this function,
//!    or passed to functions whose summary says that they do not retain that parameter (see `summaries`); it is
//!    never stored into a field, a heap object, a global, an aggregate, the return place, a raw pointer, and no
//!    link to a holder that may contain it is created;
//! 2. no other runtime operation (access, ownership, availability checks and bookkeeping, checked destructions of
//!    places reached through a link) inspects the metadata of `x`: neither one of this function on a place that
//!    may lie in `x`, nor one of a callee a link into `x` is passed to (its `uses_metadata` summary);
//! 3. at every lifetime check that inspects the header of `x` (the destruction group of `x`), after the links of
//!    the group itself have been released, no holder may still contain a link into `x`.
//!
//! *Soundness.* In the fully instrumented program the count of `x` equals the number of places holding a link
//! into `x` (every link creation and copy retains, moves transfer, destruction releases). By (1) all such places
//! are holders of this function or parameters of callees during a call (released when the callee returns, since
//! it does not retain them). By (3) no holder contains such a link when the only check that reads the count of
//! `x` runs, so the check cannot fail. By (2) no other operation reads the header: an operation reaches the header
//! of `x` only through a place based on `x` or on a link into `x`, and by (1) such links exist only in holders of
//! this function (whose operations the link-flow analysis sees) and in parameters of callees, and in the locals
//! the callee derives from them (whose operations its summary covers, transitively). Removing the header therefore
//! changes no observable behavior: links into `x` are created with a null root, which makes their retains and
//! releases no-ops in the runtime (`oofrt_retain`/`oofrt_release` ignore null roots), and the lifetime check on
//! `x` becomes a no-op as well.
//!
//! (Implemented in [`header_free`].)
//!
//! # Links into heap objects
//!
//! Links into heap objects (and element buffers) are counted: a lifetime check on a group with heap objects and a
//! relocation check stay, with the struct fields that may store links into them as the reason ([`linkable`]).
//!
//! # Files
//!
//! - `link_flow.rs`: the link-flow analysis (holders and the targets of their links),
//! - `header_free.rs`: header-free locals,
//! - `linkable.rs`: the targets of links and the reasons for checks on heap roots,
//! - `link_counts.rs`: root types inspected by destructions and relocations,
//! - `verdicts.rs`: the verdicts of `L` and `R` from the results of the analyses.

mod header_free;
mod link_counts;
mod link_flow;
mod linkable;
mod verdicts;

pub(crate) use self::header_free::{LocalLinks, local_links};
pub(crate) use self::link_flow::{Escape, Event, LinkFlow, Tgt};
