//! The errors for links into the elements of a growable array that are used after an operation that may relocate
//! the array on every path (D236): a `push` or `pop` on the array, or a call that may relocate an array it is lent
//! (`relocating`). Whenever the array has to grow there (or loses an element), the link would dangle. Such a program
//! is rejected; the relocation check stays in the table, it is not refuted: a `push` fails only when the array is
//! full. Only links whose creation proves that the element storage exists count (an element link, a slice that
//! cannot be empty), so the check really reads them: a slice of a possibly empty array may be a null link.

use super::explain::{self, Site};
use super::refutation::{BufferLinks, CallBufferLinks};
use super::relocating::Relocator;
use crate::datastructures::instrumentation::InstrInfo;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Local, Place};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::hbc::Hbc;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// An operation that may relocate a growable array, with the link variables that definitely link into its
/// elements there.
struct Relocation<'r> {
    site: Site,
    /// the source span of the operation, and what it does (`push` onto `b` may relocate its buffer)
    span: Span,
    what: String,
    /// the `push` or `pop` that may relocate the array
    op: Intrinsic,
    buffer: Local,
    holders: &'r [Local],
    /// for a call: the name of the callee and the `push` or `pop` in it
    callee: Option<(String, Relocator)>,
}

impl Hbc<'_, '_> {
    /// Reports the link variables that link into the elements of a growable array at the relocation check of a
    /// `push` or `pop` on it (`relocation`) and are used afterwards on every path.
    pub(in crate::passes::hbc) fn live_element_links_error(
        &mut self,
        body: &Body,
        instrs: &[InstrInfo],
        relocation: &BufferLinks,
    ) {
        let Some(info) = instrs.iter().find(|i| i.id == relocation.check) else { return };
        let holders: Vec<Local> = relocation.links.iter().filter(|e| e.counted).map(|e| e.holder).collect();
        let (what, _) = self.checked_operation(body, info, None);
        let site = relocation.check.into();
        let r = Relocation {
            site,
            span: info.origin.span,
            what,
            op: relocation.op,
            buffer: relocation.buffer,
            holders: &holders,
            callee: None,
        };
        self.element_links_error(body, r);
    }

    /// Reports the link variables that link into the elements of a growable array at a call that lends it to a
    /// function that may relocate it (`relocator`, the `push` or `pop` doing so) and are used afterwards on every
    /// path (D236 through calls).
    pub(in crate::passes::hbc) fn lent_element_links_error(
        &mut self,
        body: &Body,
        call: &CallBufferLinks,
        relocator: Relocator,
    ) {
        let callee = item_path(self.program, call.callee);
        let buffer = self.rel.tcx.place_desc(&body.locals, &Place::local(call.buffer));
        let what = match relocator.op {
            Intrinsic::Push => format!("`{callee}` may push onto `{buffer}` and relocate its buffer"),
            Intrinsic::Reserve => format!("`{callee}` may grow `{buffer}` and relocate its buffer"),
            _ => format!("`{callee}` may pop an element from `{buffer}`"),
        };
        let r = Relocation {
            site: Site::Call(call.block),
            span: body.blocks[call.block].terminator.origin.span,
            what,
            op: relocator.op,
            buffer: call.buffer,
            holders: &call.holders,
            callee: Some((callee, relocator)),
        };
        self.element_links_error(body, r);
    }

    /// Reports the holders of `r` that are used after it on every path, if any.
    fn element_links_error(&mut self, body: &Body, r: Relocation) {
        let live: Vec<Local> =
            r.holders.iter().filter(|h| explain::used_on_every_path(body, r.site, **h)).copied().collect();
        if live.is_empty() {
            return;
        }
        let desc = |l| self.rel.tcx.place_desc(&body.locals, &Place::local(l));
        let names: Vec<String> = live.iter().map(|h| self.holder_name(body, *h)).collect();
        let (holders, link, is) = match names.len() {
            1 => (names[0].clone(), "links", "is"),
            _ => (names.join(", "), "link", "are"),
        };
        let buffer = desc(r.buffer);
        let op = r.op.name();
        // where the operation happens, as the note and the hint name it
        let (the_op, after) = match &r.callee {
            None => (format!("`{op}`"), format!("the `{op}`")),
            Some((callee, _)) => (format!("the `{op}` in `{callee}`"), "the call".to_string()),
        };
        let what = &r.what;
        let msg = format!("{what}, but {holders} still {link} into its elements and {is} used afterwards");
        let module = def_module(self.program, body.owner);
        let why = match r.op {
            Intrinsic::Push | Intrinsic::Reserve => format!(
                "when `{buffer}` is full, {the_op} moves its elements to a larger buffer, and {holders} would still \
                 point into the old one: {holders} {is} used after {after} on every path, so the link would dangle"
            ),
            _ => format!(
                "{the_op} removes the last element of `{buffer}`, which {holders} may point to, so no link may point \
                 into the elements: {holders} {is} used after {after} on every path, so the link could dangle"
            ),
        };
        let mut d = Diag::error(module, r.span, msg).local_label(r.span, what.clone());
        if let Some((_, relocator)) = &r.callee {
            let at = def_module(self.program, relocator.owner);
            d = d.label(at, relocator.span, match r.op {
                Intrinsic::Push => format!("this `push` may relocate the buffer of `{buffer}`"),
                Intrinsic::Reserve => format!("this growth may relocate the buffer of `{buffer}`"),
                _ => format!("this `pop` may remove the element a link into `{buffer}` points to"),
            });
        }
        for h in &live {
            d = self.with_link_sites(d, body, r.site, *h, Some(r.buffer));
        }
        let access = live
            .iter()
            .flat_map(|h| explain::link_sites(body, r.site, *h).created)
            .find_map(|span| self.element_access(module, span));
        let over = live.iter().find_map(|h| Some((*h, body.loop_sequences.get(h)?.as_str())));
        let hint = match access {
            _ if let Some(l) = over => self.loop_hint(body, l, &after),
            Some(slice) if slice.contains("..") => format!(
                "keep the bounds instead of the slice and take `{slice}` again where it is needed, copy the elements \
                 you need before {after}, or move {after} before the slice is taken"
            ),
            index => format!(
                "keep an index instead of the link and access the element as `{}` where it is needed, copy the value \
                 (or the fields you need) out of the element before {after}, or move {after} before the link is \
                 taken",
                index.unwrap_or_else(|| format!("{buffer}[i]"))
            ),
        };
        self.diags.push(d.note(why).hint(hint));
    }

    /// The indexing that the link creation at `span` takes the link of, as it is written without the link
    /// (`players[0]` for `&players[0]`, `text[0..2]` for a slice); `None` if the creation is no indexing (`&b`).
    fn element_access(&self, module: ModuleId, span: Span) -> Option<String> {
        let src = self.program.modules.get(module.0 as usize)?.source.get(span.lo..span.hi)?.trim();
        let place = src.strip_prefix("&mut ").or_else(|| src.strip_prefix('&')).unwrap_or(src).trim();
        place.ends_with(']').then(|| place.to_string())
    }
}
