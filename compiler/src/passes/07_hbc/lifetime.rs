//! Lifetime checks (`L`), relocation checks (`R`) and link counting (`l`).
//!
//! # Links into local variables (header-free roots)
//!
//! A *holder* is a local variable (or temporary) whose type is a link, a slice, or an optional of those (or the
//! `Result` result of a call returning one; its value is moved out of the `Payload` on success). The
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
//! 2. no other runtime operation (access and ownership checks and their bookkeeping, tests of memory predicates,
//!    checked destructions of places reached through a link) inspects the metadata of `x`: neither one of this
//!    function on a place that may lie in `x`, nor one of a callee a link into `x` is passed to (its
//!    `uses_metadata` summary);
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
//! A local that keeps its count because (2) or (3) fails for another check still needs no lifetime check where (1)
//! holds and no holder may contain a link into it at that check (D160): its count is exact, so it is zero there.
//! Only escapes carry over to every check of the local (`LocalLinks::unseen`). This includes shared-mutable locals,
//! which keep their header for the lock: the links other threads hold are those given to contexts, which end at
//! the join of a quiet context and are escapes otherwise.
//!
//! (Implemented in [`header_free`].)
//!
//! # Links into heap storage owned by locals (regions)
//!
//! A link into heap storage reached from a local through owners and growable arrays is labelled with that local
//! (`Tgt::Owned`). The region analysis ([`regions`]) decides at which points all links into the heap storage a local
//! owns are held by holders of the running function; a check there is proven if no holder may contain such a link,
//! whatever the type-level filter below says, and otherwise names the holders. Soundness: see `regions`.
//!
//! # Links into heap objects (type-level filter)
//!
//! For storage that is not in a tracked region the analysis argues by type. A lifetime check on a group whose heap
//! objects all have root types into which no *counted* link may point cannot fail; the same holds for a relocation check on such an element buffer type. The *counted heap root
//! types* are the intersection of
//!
//! - the *linkable root types*: the root types into which some link creation of the program (`&place`, slices)
//!   points, by the last crossing of the linked place ([`linkable`]), and
//! - the heap root types some *counted* retain may target ([`Retains`]): every retain except those of the
//!   uncounted holders (`uncounted`), by the link-flow targets of the retained holder (links into locals of the
//!   function are left out) or else by the target type of the link (`TypeRel::heap_containers`).
//!
//! *Soundness.* Link counts are only incremented by retains (`l`): link creations and moves do not touch them,
//! releases only decrement. Fix a heap object `o` of root type `T` and an execution of the fully instrumented
//! program, and consider a check that reads the count of `o`. The count equals the number of live link values
//! into `o` that carry a contribution. (a) Values held by uncounted holders: by the soundness argument of
//! `uncounted`, no check reading the count of a possible target of an uncounted value executes while that value
//! lives, so at the check none of them points into `o`. (b) Every other value got its contribution from a counted
//! retain (contributions are created only by retains and move with the values); a link into `o` exists only if
//! some link creation points into a root of type `T`, and the retain's root types over-approximate the roots of
//! the retained value. So if `T` is not a counted heap root type, no live value into `o` carries a contribution at
//! the check, the count is zero and the check passes: erasing it does not change the behaviour of the program.
//!
//! *No circularity.* The uncounted holders are computed from the bodies after the checks other than `L`/`R` have
//! been classified, the function summaries and the local-link analysis; their candidate condition is about the
//! roots that *may be destroyed or relocated* during a holder's life (destruction statements, `push`, the callees'
//! `destroys` summaries), not about which `L`/`R` checks remain. Neither depends on the verdicts computed here, so
//! the counted heap root types are fixed before the checks are classified and no fixpoint is needed. Erasing link
//! counts afterwards (Observation 2) removes only counted retains whose root types no remaining check inspects;
//! since a remaining check on `T` exists only because some counted retain may target `T`, that retain is
//! inspected and stays, so recomputing the filter after the erasure would prove nothing more. Count fusion, which
//! runs afterwards, is different: it removes retains whose root types remaining checks still inspect. A check left
//! with no retain, replacing store (`Replace`) or exposure that may add to a root type it inspects reads a count
//! that is zero whenever it runs (`Hbc::checks_of_untaken_counts`): after erasure and fusion, the count it reads
//! equals that of the fully instrumented program (the fusion lemma), which is at least zero, and only releases can
//! change it any more, starting from zero when the root is created (or from the count of the root a relocation
//! replaces), so it is at most zero.
//!
//! *Root types that roots can have.* The root-type sets of retains and checks name, besides the types a link may
//! point into, every type with generic contents as a stand-in for "may hold anything". Where every body is
//! monomorphic no root has such a type, so Observation 2 compares the sets by their concrete parts
//! (`link_counts::RootTypes`), as the access checks compare their roots with the views'.
//!
//! *Unread counts.* Observation 2 erases retains; the matching releases are in the destruction of the values that
//! hold the links (the end of a link local's life, the glue of a destroyed object, an overwritten field), which
//! names no single link. They are left out by target type instead (`link_counts::unread_link_targets`): code
//! generation emits no release for the links and slices to a type `u` if, in the program it is handed, no
//! operation reads the count of a root type a link to a `u` may point into, and no retain of a value that may
//! carry such a link is left. The counts those releases would change are never read; the second condition means
//! no count is raised that would not be lowered again. Counts that are read keep every update.
//!
//! *Handles of growable arrays.* The root type `[E]` names both a local holding a buffer handle and the element
//! buffer. A link to a handle (`&mut [E]`, e.g. a buffer passed to a function that pushes onto it) points into
//! the storage holding the handle, which is an element buffer of type `[E]` only if `E` stores a `[E]` inline
//! (or if `[E]` is also the type of heap objects, an owner `*([E])`); otherwise its retains do not make the
//! element buffer counted.
//!
//! # Refutation
//!
//! [`MustLinks`] is a *must* analysis: holder `h` definitely contains a counted link to `LocalRoot(x)`, to the heap
//! object currently owned by the local owner `x` (`Owned(x)`), or into the element buffer of the local buffer `x`
//! (`BufData(x)`). A lifetime check that inspects such a target while the fact holds fails whenever it is executed;
//! it is reported as a compile error in optimized mode ([`refutation`]). The relocation check of a `push` runs only
//! when the array has to grow and is therefore never refuted; but a link variable that definitely links into the
//! elements at the check (`BufData(x)`) and is used afterwards on every path ([`explain::used_on_every_path`]) would
//! dangle whenever the array grows there, which is a compile error in optimized mode as well (D236). The check stays
//! in the table, like a static obligation: it does not fail on every execution.
//!
//! # Link counting (`l`)
//!
//! Bookkeeping is erased where no remaining check can observe it (book: `hbc/runtime-checks.md`, "Elimination"),
//! see [`link_counts::erase_link_counts`].
//!
//! # Files
//!
//! - `link_flow.rs`: the link-flow analysis (holders and the targets of their links),
//! - `parked.rs`: links a callee stores behind one parameter and may read back through another one,
//! - `header_free.rs`: header-free locals,
//! - `derived.rs`: holders whose links are derived from one another (which cannot point below one another),
//! - `frame_links.rs`: which variables may be linked at a point,
//! - `outside.rs`: which of these holders still cannot link into an old value when it is destroyed,
//! - `region_flow.rs`, `regions.rs`: links into heap storage owned by locals (regions), their summaries and the
//!   tracking of the places inspected by checks,
//! - `thread_locals.rs`: thread-local globals as regions (the program with every such global handed down as a link
//!   parameter, judged by the region analysis),
//! - `linkable.rs`: linkable root types and the reasons for checks on heap roots,
//! - `refutation.rs`: the must analysis finding checks that always fail,
//! - `relocating.rs`: the link parameters to growable arrays that a function may replace or relocate (D236 through
//!   calls),
//! - `dangling_elements.rs`: the errors for links into the elements used after a relocating operation (D236),
//! - `explain.rs`: the source locations that explain a refuted check (link creation, later uses, end of the link),
//! - `link_counts.rs`: root types inspected by checks and targeted by retains, counted retains, erasure of link
//!   counts,
//! - `verdicts.rs`: the verdicts of `L`, `R` and `l` from the results of the analyses.

mod dangling_elements;
mod derived;
mod explain;
mod frame_links;
mod header_free;
mod link_counts;
mod link_flow;
mod marks;
mod linkable;
mod lock_regions;
mod outside;
mod parked;
mod places;
mod refutation;
mod region_flow;
mod relocating;
pub(crate) mod regions;
pub(crate) mod thread_locals;
mod verdicts;

pub(crate) use self::explain::moved_from_variable;
pub(crate) use self::frame_links::{Asked, FrameLinks};
pub(crate) use self::header_free::{LocalLinks, local_links};
pub(crate) use self::link_counts::{
    Retains, buffer_roots, destruction_roots, group_inspected, isolated_ty, isolation_roots, link_target_roots,
    owned_roots, unlinked_test_roots, unread_link_targets,
};
pub(crate) use self::link_flow::{Escape, Event, LinkFlow, Location, PinnedResults, Point, Pts, Tgt, rt_places};
pub(crate) use self::linkable::{LinkCreations, link_target, linkable_roots};
pub(crate) use self::marks::Marks;
pub(crate) use self::refutation::{BufferLinks, CallBufferLinks, MustLinks};
pub(crate) use self::relocating::ArrayParams;
pub(crate) use self::verdicts::{
    INTO_CHECKED_STORAGE, Linking, LiveLinks, TrackedRegions, held_links, read_count_roots,
};
