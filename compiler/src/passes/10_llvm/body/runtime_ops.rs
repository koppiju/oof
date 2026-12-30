//! Runtime operations of hybrid borrow checking and destruction groups: the runtime calls with their site records,
//! as the report describes them. Operations whose C code the C parts generate per type (counting the links stored in a value, the walks of the ownership checks) run that code in a
//! helper of the bridge.

use super::{FnLl, PlaceLl, PlaceTy};
use crate::datastructures::instrumentation::{OwnershipRepr, ViewHolder};
use crate::datastructures::ir::mir::{
    BlockEnd, FieldAvailability, InstrId, Lent, Operand, Origin, PartialMember, Place, Projection, RtOp, RtOpKind,
};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::{OwnerWalk, Phase, avail_bit};
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::{Gen, Ll};

/// How a member of a destruction group takes part in the protocol.
enum Member {
    Value,
    UncountedHolder,
    Shell,
    Storage,
    /// this many values, one after the other in raw memory, each as [`Member::Value`]
    Values(Value),
    /// a block of `sal.heap` as a whole, whose values do not end
    Block(BlockEnd),
    /// a partially moved struct: only its user destructor runs, told which fields are unavailable (whether each
    /// field has been moved out, `None`: available)
    Destructor(Vec<Option<Value>>),
}

/// The bytes the backend reserves for the copy of a site that a test of a memory predicate makes (`oofrt_site`; the
/// bridge checks that it fits).
const SITE_BYTES: u64 = 64;

/// The bytes the backend reserves for the view of a guard (`oofrt_part_view`: two pointers, an address and a size).
const PART_VIEW_BYTES: u64 = 32;

/// The bytes the backend reserves for a frozen span (`oofrt_frozen_span`: two pointers, a size and a link).
const FROZEN_SPAN_BYTES: u64 = 32;

impl Ll<'_, '_> {
    /// The site record `site` of the C parts' data, as a pointer.
    fn site_value(&mut self, site: &str) -> Value {
        Value::ptr(self.module.data(site, false))
    }

    /// A runtime operation.
    pub(crate) fn rt_op(&mut self, f: &mut FnLl, op: &RtOp, origin: Origin) -> Gen<()> {
        let site_name = self.cx.site(op.id, f.module, origin.span.lo);
        let site = self.site_value(&site_name);
        if let Some(result) = &op.test {
            return self.test_op(f, op, &site, result);
        }
        match &op.kind {
            RtOpKind::Retain { link } => {
                let p = self.place(f, link)?;
                let Some(ty) = p.sized() else { return Ok(()) };
                let code = self.cx.retain_links(ty, "p");
                self.value_helper(f, ty, &code, &p.addr);
            }
            RtOpKind::Release { link } => {
                let p = self.place(f, link)?;
                let Some(ty) = p.sized() else { return Ok(()) };
                let code = self.cx.release_link(ty, "(*p)");
                self.value_helper(f, ty, &code, &p.addr);
            }
            RtOpKind::Replace { new, old } => self.replace_link(f, new, old)?,
            RtOpKind::Expose { link, .. } => self.expose(f, link)?,
            RtOpKind::CheckUnlinked { place } => self.check_unlinked(f, place, &site, 0)?,
            RtOpKind::CheckNotFrozen { place } => self.check_not_frozen(f, place, &site)?,
            RtOpKind::CheckIsolated { place } => self.check_isolated(f, place, &site)?,
            RtOpKind::CheckBufferUnlinked { buffer } => {
                f.last_r_site = Some(site_name);
                let p = self.place(f, buffer)?;
                let (buf, buffer_ty, elem, _) = self.buffer_handle(f, p)?;
                let storage = self.storage_root(buffer_ty, elem, buf);
                let root = self.root_value(&mut f.b, &storage);
                let check = format!("oofrt_check_unlinked{}", self.cx.atomic_suffix(elem));
                self.rt(&mut f.b, &check, &[root, site]);
            }
            RtOpKind::EnterView { place, part, holder: ViewHolder::Guard, .. } => {
                let (root, atomic) = self.root_and_atomic(f, place)?;
                let (start, size) = self.extent(f, part.as_ref().unwrap_or(place))?;
                let view = f.b.alloca(PART_VIEW_BYTES, 8);
                self.rt(&mut f.b, "oofrt_enter_part", &[view, root, Value::bool(atomic), start, size, site]);
            }
            RtOpKind::EnterView { place, part, mutable: true, .. } if !self.cx.part_views.is_empty() => {
                let (root, atomic) = self.root_and_atomic(f, place)?;
                let (start, size) = self.extent(f, part.as_ref().unwrap_or(place))?;
                self.rt(&mut f.b, "oofrt_enter_view_of_part", &[root, Value::bool(atomic), start, size, site]);
            }
            RtOpKind::EnterView { place, mutable, .. } => {
                let (root, atomic) = self.root_and_atomic(f, place)?;
                self.rt(&mut f.b, "oofrt_enter_view", &[root, Value::bool(*mutable), Value::bool(atomic), site]);
            }
            RtOpKind::ExitView { place, holder: ViewHolder::Guard, .. } => {
                let (root, atomic) = self.root_and_atomic(f, place)?;
                self.rt(&mut f.b, "oofrt_exit_part", &[root, Value::bool(atomic)]);
            }
            RtOpKind::ExitView { place, mutable, .. } => {
                let (root, atomic) = self.root_and_atomic(f, place)?;
                self.rt(&mut f.b, "oofrt_exit_view", &[root, Value::bool(*mutable), Value::bool(atomic)]);
            }
            RtOpKind::CheckAccess { place, part, write, lent, beside, .. } => {
                // (the runtime finds the views of guards beside the access itself)
                let own = beside.iter().filter(|view| !self.cx.part_views.contains(view)).count();
                self.check_access(f, (place, part.as_ref()), *write, lent, own, &site)?
            }
            RtOpKind::CheckNoLocksHeld => {
                self.rt(&mut f.b, "oofrt_check_no_locks", &[site]);
            }
            RtOpKind::FailAssumption { text, .. } => {
                let msg = format!("the assumed condition `{text}` does not hold");
                let msg = Value::ptr(self.module.c_str(msg.as_bytes()));
                self.rt(&mut f.b, "oofrt_fail", &[site, msg]);
            }
            RtOpKind::FailPrecondition { text, callee, .. } => {
                let msg = RtOpKind::precondition_message(text, callee.as_deref());
                let msg = Value::ptr(self.module.c_str(msg.as_bytes()));
                self.rt(&mut f.b, "oofrt_fail", &[site, msg]);
            }
            RtOpKind::FailUnreachable { claim } => {
                let msg = claim.message();
                let msg = Value::ptr(self.module.c_str(msg.as_bytes()));
                self.rt(&mut f.b, "oofrt_fail", &[site, msg]);
            }
            RtOpKind::SetParent { owner, parent_place } => self.set_parent(f, owner, parent_place.as_ref())?,
            RtOpKind::CheckNotAncestor { owner, destination } => self.ownership_check(f, op.id, owner, destination, &site)?,
            RtOpKind::CheckBounds { index, len } => self.compare_check(f, "oofrt_check_bounds", index, len, &site)?,
            RtOpKind::CheckMeasure { new, old } => self.compare_check(f, "oofrt_check_measure", new, old, &site)?,
            RtOpKind::AcquireLocks { targets } => self.lock(f, op.id, targets, &site)?,
            RtOpKind::InnerMark { root, place, depth, write, .. } => self.inner_mark(f, root, place, *depth, *write)?,
            RtOpKind::InnerLock { root, targets, .. } => self.inner_lock(f, root, targets, &site)?,
            RtOpKind::CheckLockOrder { targets } => self.check_lock_order(f, targets, &site)?,
            RtOpKind::CheckOpenedRoot { opened, .. } => self.check_opened_root(f, opened, &site)?,
            RtOpKind::CheckOpenedElement { opened, beside, .. } => self.check_opened_element(f, opened, beside, &site)?,
            RtOpKind::CheckDistinctLocks { pairs } => self.check_distinct_locks(f, pairs, &site)?,
        }
        Ok(())
    }

    /// Runs the C statement `code` (naming the value as `*p`, of type `ty`) on the value at `addr` in a helper;
    /// nothing if the statement is empty.
    fn value_helper(&mut self, f: &mut FnLl, ty: TyId, code: &str, addr: &Value) {
        if code.trim().is_empty() {
            return;
        }
        let cty = self.cx.cty(ty);
        self.call_helper(&mut f.b, &[(format!("{cty} *"), "p")], code, std::slice::from_ref(addr));
    }

    /// The access check `A` of the place (with the lending flag of the link it goes through, D193), which leaves out
    /// `beside` shared views.
    fn check_access(
        &mut self,
        f: &mut FnLl,
        (place, part): (&Place, Option<&Place>),
        write: bool,
        lent: &Lent,
        beside: usize,
        site: &Value,
    ) -> Gen<()> {
        let (root, atomic) = self.root_and_atomic(f, place)?;
        let lent = match lent {
            Lent::No => None,
            Lent::Yes => Some(Value::bool(true)),
            Lent::IfLent(p) => Some(f.lending.get(p).cloned().ok_or("a lending flag of an unflagged parameter")?),
        };
        match lent {
            _ if write && !self.cx.part_views.is_empty() => {
                let (start, size) = self.extent(f, part.unwrap_or(place))?;
                let lent = lent.unwrap_or_else(|| Value::bool(false));
                let own = Value::int(Scalar::I32, beside as i128);
                let args = [root, lent, own, Value::bool(atomic), start, size, site.clone()];
                self.rt(&mut f.b, "oofrt_check_write_of_part", &args)
            }
            _ if beside > 0 => {
                let lent = lent.unwrap_or_else(|| Value::bool(false));
                let own = Value::int(Scalar::I32, beside as i128);
                let args = [root, Value::bool(write), lent, own, Value::bool(atomic), site.clone()];
                self.rt(&mut f.b, "oofrt_check_access_beside", &args)
            }
            None => self.rt(&mut f.b, "oofrt_check_access", &[root, Value::bool(write), Value::bool(atomic), site.clone()]),
            Some(lent) => {
                let args = [root, Value::bool(write), lent, Value::bool(atomic), site.clone()];
                self.rt(&mut f.b, "oofrt_check_access_lent", &args)
            }
        };
        Ok(())
    }

    /// A store of the counted link in `new` over the counted link in `old` (`RtOpKind::Replace`): the new link is
    /// retained and the old one released, unless both lie in the same root (`replace_link`).
    fn replace_link(&mut self, f: &mut FnLl, new: &Place, old: &Place) -> Gen<()> {
        let (n, o) = (self.place(f, new)?, self.place(f, old)?);
        let (Some(new_ty), Some(old_ty)) = (n.sized(), o.sized()) else { return Ok(()) };
        let retain = self.cx.count_link("oofrt_retain", new_ty, "(*n)");
        let release = self.cx.count_link("oofrt_release", old_ty, "(*o)");
        let code = if retain.is_empty() || release.is_empty() {
            format!("{retain} {release}")
        } else {
            let same = match self.cx.headers.metadata() {
                Metadata::Table => "(const void *)(*n) == (const void *)(*o)".to_string(),
                Metadata::Header => {
                    format!("{} == {}", self.cx.link_root(new_ty, "(*n)"), self.cx.link_root(old_ty, "(*o)"))
                }
            };
            format!("if (!({same})) {{ {retain} {release} }}")
        };
        if code.trim().is_empty() {
            return Ok(());
        }
        let (nc, oc) = (self.cx.cty(new_ty), self.cx.cty(old_ty));
        let params = [(format!("{nc} *"), "n"), (format!("{oc} *"), "o")];
        self.call_helper(&mut f.b, &params, &code, &[n.addr, o.addr]);
        Ok(())
    }

    /// Records the target of the link or slice in `link` with its root among the exposed objects (`expose`).
    fn expose(&mut self, f: &mut FnLl, link: &Place) -> Gen<()> {
        let p = self.place(f, link)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        let e = "(*p)";
        let root = self.cx.link_root(ty, e);
        if root == "NULL" || self.cx.headers.metadata() == Metadata::Table {
            return Ok(());
        }
        let code = match self.cx.kind(ty).clone() {
            TyKind::Slice { elem, .. } => {
                let size = self.c_size(elem);
                format!("oofrt_expose(({e}).ptr, ({e}).len * {size}, {root});")
            }
            _ => {
                let size = self.c_size(self.cx.link_target(ty));
                format!("oofrt_expose({}, {size}, {root});", self.cx.link_address(ty, e))
            }
        };
        self.value_helper(f, ty, &code, &p.addr);
        Ok(())
    }

    /// The test of a memory predicate (D104): the check `op` with a copy of its site whose result it clears instead
    /// of failing, then the result stored into `result`.
    fn test_op(&mut self, f: &mut FnLl, op: &RtOp, site: &Value, result: &Place) -> Gen<()> {
        let ok = f.b.alloca(1, 1);
        let quiet = f.b.alloca(SITE_BYTES, 8);
        let params = [("const oofrt_site *".to_string(), "s"), ("bool *".to_string(), "ok"), ("oofrt_site *".to_string(), "q")];
        let body = "_Static_assert(sizeof(oofrt_site) <= 64, \"site\"); *ok = true; *q = *s; q->result = ok;";
        self.call_helper(&mut f.b, &params, body, &[site.clone(), ok.clone(), quiet.clone()]);
        match &op.kind {
            RtOpKind::CheckUnlinked { place } => {
                let path = u64::from(self.through_counted_link(f, place)?);
                self.check_unlinked(f, place, &quiet, path)?;
            }
            RtOpKind::CheckAccess { place, part, write, .. } => {
                self.check_access(f, (place, part.as_ref()), *write, &Lent::No, 0, &quiet)?
            }
            RtOpKind::CheckNoLocksHeld => {
                self.rt(&mut f.b, "oofrt_check_no_locks", &[quiet]);
            }
            RtOpKind::CheckNotAncestor { owner, destination } => {
                let o = self.place(f, owner)?;
                let d = self.place(f, destination)?;
                let Some(ty) = o.sized() else { return Ok(()) };
                let h = self.root_value(&mut f.b, &d.root);
                self.owner_walk(f, OwnerWalk::Owns, ty, &o.addr, &h, &quiet);
            }
            _ => return Err("a test of an operation that is not a check".into()),
        }
        let r = self.place(f, result)?;
        let value = f.b.load(Scalar::I1, &ok);
        f.b.store(&value, &r.addr);
        Ok(())
    }

    /// The lifetime check of destroying the value at `place`, without destroying it (`check_unlinked`): the check
    /// phase on the heap roots its value owns and, if `place` is a whole root, the root containing it. `path`: the
    /// number of links into that root that are the access path itself (D130).
    fn check_unlinked(&mut self, f: &mut FnLl, place: &Place, site: &Value, path: u64) -> Gen<()> {
        let p = self.place(f, place)?;
        let p = self.with_exposed_root(p);
        let Some(ty) = p.sized() else { return Ok(()) };
        // the root before its parts (see `Phase::Check`)
        if !p.root.is_null() && place.ends_with_its_value() {
            let sfx = self.cx.atomic_suffix(ty);
            let root = self.root_value(&mut f.b, &p.root);
            match path {
                0 => self.rt(&mut f.b, &format!("oofrt_check_unlinked{sfx}"), &[root, site.clone()]),
                n => {
                    let args = [root, Value::int(Scalar::I64, n as i128), site.clone()];
                    self.rt(&mut f.b, &format!("oofrt_check_linked_at_most{sfx}"), &args)
                }
            };
        }
        if let Some(g) = self.cx.phase_glue(Phase::Check, ty) {
            self.call_glue(&mut f.b, &g, &[p.addr.clone(), site.clone()]);
        }
        Ok(())
    }

    /// The C expression of the size of a `ty` value (`0` for a zero-sized type).
    fn c_size(&mut self, ty: TyId) -> String {
        if self.cx.is_zst(ty) { "0".to_string() } else { format!("sizeof({})", self.cx.cty_ref(ty)) }
    }

    /// The frozen check `F` of the storage at `place`: its root, found from its address, must not be frozen by a
    /// destruction walk (`oofrt_check_not_frozen`); of a growable array, also the root of its elements
    /// (`oofrt_check_not_frozen_buffer`).
    fn check_not_frozen(&mut self, f: &mut FnLl, place: &Place, site: &Value) -> Gen<()> {
        let p = self.place(f, place)?;
        match p.sized().map(|ty| self.cx.kind(ty)) {
            Some(TyKind::Buffer(elem)) => {
                let code = format!("oofrt_check_not_frozen_buffer(b, {}, site);", self.c_size(*elem));
                let params = [("const oofrt_buffer *".to_string(), "b"), ("const oofrt_site *".to_string(), "site")];
                self.call_helper(&mut f.b, &params, &code, &[p.addr, site.clone()]);
            }
            _ => {
                self.rt(&mut f.b, "oofrt_check_not_frozen", &[p.addr, site.clone()]);
            }
        }
        Ok(())
    }

    /// The isolation check `T` of the value at `place`, which moves into shared-mutable storage (`check_isolated`).
    fn check_isolated(&mut self, f: &mut FnLl, place: &Place, site: &Value) -> Gen<()> {
        let p = self.place(f, place)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        let walk = self.cx.isolation_walk(ty, "p", "&iso");
        if !walk.is_empty() {
            let code = format!("oofrt_iso iso = {{.self = NULL}}; {walk} oofrt_iso_finish(&iso, site);");
            let params = [(format!("{} *", self.cx.cty(ty)), "p"), ("const oofrt_site *".to_string(), "site")];
            self.call_helper(&mut f.b, &params, &code, &[p.addr.clone(), site.clone()]);
        }
        Ok(())
    }

    /// Whether `place` is reached through a counted link (`through_counted_link`).
    fn through_counted_link(&mut self, f: &mut FnLl, place: &Place) -> Gen<bool> {
        let Some(k) = place.projection.iter().rposition(|p| *p == Projection::Deref) else { return Ok(false) };
        let link = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
        let lp = self.place(f, &link)?;
        let counted = lp.sized().is_some_and(|t| {
            matches!(self.cx.kind(t), TyKind::Link { .. }) && !self.link_root(t, lp.addr.clone()).is_null()
        });
        Ok(counted && !link.whole_local().is_some_and(|l| f.body.uncounted_links.contains(&l)))
    }

    /// The address and the size of the storage of `place`; all addresses for the elements of a sequence and the variant
    /// of an enum.
    fn extent(&mut self, f: &mut FnLl, place: &Place) -> Gen<(Value, Value)> {
        let p = self.place(f, place)?;
        Ok(match p.sized() {
            Some(ty) => (p.addr, Value::int(Scalar::I64, self.layouts.layout(self.cx, ty).size.into())),
            None => (Value::null(), Value::int(Scalar::I64, u64::MAX.into())),
        })
    }

    /// The header of the root containing `place` and whether its bookkeeping is atomic (`root_and_atomic`).
    fn root_and_atomic(&mut self, f: &mut FnLl, place: &Place) -> Gen<(Value, bool)> {
        let p = self.place(f, place)?;
        let atomic = match &p.ty {
            PlaceTy::Ty(t) => self.cx.atomic(*t),
            PlaceTy::SliceTarget { elem, .. } | PlaceTy::BufferTarget { elem, .. } => self.cx.atomic(*elem),
            // the variant of an enum: decided by the enum
            PlaceTy::Variant { .. } => {
                let mut whole = place.clone();
                whole.projection.pop();
                let (_, atomic) = self.root_and_atomic(f, &whole)?;
                atomic
            }
        };
        let root = self.root_value(&mut f.b, &p.root);
        Ok((root, atomic))
    }

    /// `o`: the owners in `owner` are now stored in the root containing `parent_place` (`SetParent`); in an implicit
    /// destructor only if the receiver's field is available.
    fn set_parent(&mut self, f: &mut FnLl, owner: &Place, parent_place: Option<&Place>) -> Gen<()> {
        let o = self.place(f, owner)?;
        let parent = match parent_place {
            Some(p) => {
                let p = self.place(f, p)?;
                self.root_value(&mut f.b, &p.root)
            }
            None => Value::null(),
        };
        let Some(ty) = o.sized() else { return Ok(()) };
        let skip = match self.receiver_field_bit(f, owner) {
            Some(bit) => {
                let [avail, ..] = f.destructor.clone().expect("in a destructor");
                let shifted = f.b.value(Scalar::I64, format!("lshr i64 {}, {bit}", avail.text));
                let available = f.b.value(Scalar::I64, format!("and i64 {}, 1", shifted.text));
                let available = f.b.value(Scalar::I1, format!("icmp ne i64 {}, 0", available.text));
                let (yes, done) = (f.b.fresh_label("avail"), f.b.fresh_label("avail.done"));
                f.b.cond_br(&available, &yes, &done);
                f.b.label(&yes);
                Some(done)
            }
            None => None,
        };
        self.owner_walk(f, OwnerWalk::Reparent, ty, &o.addr, &parent, &Value::null());
        if let Some(done) = skip {
            f.b.br(&done);
            f.b.label(&done);
        }
        Ok(())
    }

    /// The availability bit of the receiver field `place` lies in, in an implicit destructor
    /// (`receiver_field_bit`).
    fn receiver_field_bit(&self, f: &FnLl, place: &Place) -> Option<u32> {
        if !f.in_destructor() {
            return None;
        }
        match place.projection.first() {
            Some(Projection::Field(i)) if f.body.args().next() == Some(place.local) => Some(avail_bit(*i)),
            _ => None,
        }
    }

    /// Applies the ownership walk `walk` to the owners stored in the value of type `ty` at `addr`, with the header
    /// `h` and the site `site`, in a helper running the walk of the glue.
    fn owner_walk(&mut self, f: &mut FnLl, walk: OwnerWalk, ty: TyId, addr: &Value, h: &Value, site: &Value) {
        let code = self.cx.owner_walk(walk, ty, "p", "h", "site");
        if code.trim().is_empty() {
            return;
        }
        let cty = self.cx.cty(ty);
        let params = [(format!("{cty} *"), "p"), ("oofrt_header *".to_string(), "h"), ("const oofrt_site *".to_string(), "site")];
        self.call_helper(&mut f.b, &params, &code, &[addr.clone(), h.clone(), site.clone()]);
    }

    /// The call of the runtime check `name` of two integers (`B`: `index < len`, `M`: `new < old`), both widened to
    /// 64 bits.
    fn compare_check(&mut self, f: &mut FnLl, name: &str, a: &Operand, b: &Operand, site: &Value) -> Gen<()> {
        let (a, aty) = self.operand_typed(f, a, None)?;
        let (b, bty) = self.operand_typed(f, b, None)?;
        let a = super::arith::convert(&mut f.b, &a.scalar()?, aty.is_some_and(|t| self.is_signed(t)), Scalar::I64);
        let b = super::arith::convert(&mut f.b, &b.scalar()?, bty.is_some_and(|t| self.is_signed(t)), Scalar::I64);
        self.rt(&mut f.b, name, &[a, b, site.clone()]);
        Ok(())
    }

    /// The ownership check `O` of the owners in `owner` about to be installed into `destination`, in the lowering
    /// the plan gives it (`ownership_check`): a descent of the moved value, the interleaved walk, or the walk over
    /// the ownership parents (or the label comparison).
    fn ownership_check(&mut self, f: &mut FnLl, check: InstrId, owner: &Place, destination: &Place, site: &Value) -> Gen<()> {
        let o = self.place(f, owner)?;
        let Some(ty) = o.sized() else { return Ok(()) };
        let dest = self.place(f, destination)?;
        let cty = self.cx.cty(ty);
        if let Some(scope) = self.cx.ownership.descent(check).cloned() {
            let address = place_address(self, f, &dest);
            let interleaved = self.cx.ownership.repr() == OwnershipRepr::Interleaved;
            let code = match interleaved {
                true => self.cx.interleaved_check(&scope, ty, "p", ("h", "dest"), "site"),
                false => Some(self.cx.descent_check(&scope, ty, "p", "dest", "site")),
            };
            if let Some(code) = code {
                let root = self.root_value(&mut f.b, &dest.root);
                let params = [
                    (format!("{cty} *"), "p"),
                    ("oofrt_header *".to_string(), "h"),
                    ("uintptr_t".to_string(), "dest"),
                    ("const oofrt_site *".to_string(), "site"),
                ];
                if !code.trim().is_empty() {
                    let body = format!("OOFRT_OWNERSHIP_CHECK(); {code}");
                    self.call_helper(&mut f.b, &params, &body, &[o.addr, root, address, site.clone()]);
                }
                return Ok(());
            }
        }
        let mut start = None;
        let mirror = self.cx.mirror_owner_check(
            f.body,
            ty,
            "p",
            destination,
            &mut |_, place| {
                start = Some(place.clone());
                "(*s)".to_string()
            },
            ("h", "site"),
        );
        if let (Some(code), Some(start)) = (mirror, start) {
            let s = self.place(f, &start)?;
            let start_ty = s.sized().ok_or("a mirror walk from an unsized place")?;
            let root = self.root_value(&mut f.b, &dest.root);
            let params = [
                (format!("{cty} *"), "p"),
                (format!("{} *", self.cx.cty(start_ty)), "s"),
                ("oofrt_header *".to_string(), "h"),
                ("const oofrt_site *".to_string(), "site"),
            ];
            let body = format!("OOFRT_OWNERSHIP_CHECK(); {code}");
            self.call_helper(&mut f.b, &params, &body, &[o.addr, s.addr, root, site.clone()]);
            return Ok(());
        }
        let code = self.cx.owner_walk(OwnerWalk::NoAncestor, ty, "p", "h", "site");
        if code.trim().is_empty() {
            return Ok(());
        }
        let root = self.root_value(&mut f.b, &dest.root);
        let params = [(format!("{cty} *"), "p"), ("oofrt_header *".to_string(), "h"), ("const oofrt_site *".to_string(), "site")];
        let body = format!("OOFRT_OWNERSHIP_CHECK(); {code}");
        self.call_helper(&mut f.b, &params, &body, &[o.addr, root, site.clone()]);
        Ok(())
    }

    /// A destruction group (book: `hbc/destruction.md`, "The protocol"; `destroy_group`): each phase of the
    /// protocol on all members before the next phase starts; the lifetime check only if the group has a site.
    pub(crate) fn destroy_group(
        &mut self,
        f: &mut FnLl,
        places: &[Place],
        partial: &[(usize, PartialMember)],
        check: Option<InstrId>,
        origin: Origin,
    ) -> Gen<()> {
        let site = check.map(|id| {
            let name = self.cx.site(id, f.module, origin.span.lo);
            self.site_value(&name)
        });
        let site_arg = site.clone().unwrap_or_else(Value::null);
        let mut members: Vec<(PlaceLl, TyId, Member)> = Vec::new();
        let mut in_raw_memory = Vec::new();
        for (i, place) in places.iter().enumerate() {
            let p = self.place(f, place)?;
            let p = self.with_exposed_root(p);
            let member = match partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m) {
                Some(PartialMember::Shell) => Member::Shell,
                Some(PartialMember::Storage) => Member::Storage,
                Some(PartialMember::Elements(count)) => {
                    let addr = f.local(*count).cloned().ok_or("a count without a value")?;
                    Member::Values(f.b.load(Scalar::I64, &addr))
                }
                Some(PartialMember::Block(end)) => Member::Block(*end),
                Some(PartialMember::Destructor(fields)) => Member::Destructor(self.moved_conditions(f, fields)),
                None if place.whole_local().is_some_and(|l| f.body.uncounted_links.contains(&l)) => Member::UncountedHolder,
                None => Member::Value,
            };
            if let Some(ty) = p.sized() {
                members.push((p, ty, member));
                in_raw_memory.push(self.cx.tcx().is_raw_target(&f.body.locals, place));
            }
        }
        let tys: Vec<TyId> = members.iter().map(|(_, t, _)| *t).collect();
        let tally = site.is_some() && self.cx.group_tallies(&tys);
        let mut frozen = Vec::new();
        for phase in Phase::ALL {
            if (phase.checks() && site.is_none()) || (phase == Phase::Tally && !tally) {
                continue;
            }
            if phase == Phase::Hooks && tally {
                self.rt(&mut f.b, "oofrt_tally_end", &[]);
            }
            for ((p, ty, member), in_raw_memory) in members.iter().zip(&in_raw_memory) {
                // each member is frozen as the walk enters it (a destructor of a member destroyed before may still
                // change it)
                let walked = matches!(member, Member::Value | Member::UncountedHolder | Member::Destructor(_));
                if phase == Phase::Hooks && walked {
                    frozen.extend(self.freeze_span(f, &p.addr, *ty));
                }
                if phase == Phase::Hooks
                    && let Member::Values(count) = member
                {
                    frozen.extend(self.freeze_spans(f, &p.addr, *ty, count));
                }
                // a destructor member destroys no storage: the storage of its remaining parts is checked by their
                // own members; the root is checked before its parts (see `Phase::Check`)
                if phase == Phase::Check && *in_raw_memory {
                    self.check_raw_memory(f, (p, *ty, member), &site_arg)?;
                } else if phase == Phase::Check && !p.root.is_null() && !matches!(member, Member::Destructor(_)) {
                    let check = format!("oofrt_check_unlinked{}", self.cx.atomic_suffix(*ty));
                    let root = self.root_value(&mut f.b, &p.root);
                    self.rt(&mut f.b, &check, &[root, site_arg.clone()]);
                }
                match member {
                    Member::Shell => {
                        let target = match self.cx.kind(*ty) {
                            TyKind::Owner { target, .. } => *target,
                            _ => *ty,
                        };
                        self.shell_phase(f, phase, target, &p.addr, &site_arg);
                    }
                    Member::Destructor(moved) => {
                        if phase == Phase::Hooks
                            && let TyKind::Struct { def, .. } = self.cx.kind(*ty)
                        {
                            let def = *def;
                            self.destructor_call(f, def, *ty, &p.addr, moved);
                        }
                    }
                    Member::Storage | Member::Block(_) => {}
                    Member::Values(count) => self.phase_of_values(f, phase, *ty, (&p.addr, count), &site_arg),
                    Member::UncountedHolder if matches!(phase, Phase::Tally | Phase::Release) => {}
                    _ => {
                        if let Some(g) = self.cx.phase_glue(phase, *ty) {
                            self.call_glue(&mut f.b, &g, &[p.addr.clone(), site_arg.clone()]);
                        }
                    }
                }
            }
        }
        self.thaw(f, &frozen);
        for ((p, ty, member), _) in members.iter().zip(&in_raw_memory).filter(|(_, in_raw_memory)| **in_raw_memory) {
            match member {
                Member::Value => self.vacate(f, *ty, &p.addr),
                Member::Values(count) if self.cx.looks_for_links_in(*ty) => {
                    let code = format!("__builtin_memset(p, 0, n * sizeof({}));", self.cx.cty_ref(*ty));
                    self.with_values(f, *ty, (&p.addr, count), &code, None);
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Runs the C code `code` on `n` values of type `ty` from `p` on (and the site `site`).
    fn with_values(&mut self, f: &mut FnLl, ty: TyId, (addr, count): (&Value, &Value), code: &str, site: Option<&Value>) {
        let mut params = vec![(format!("{} *", self.cx.cty(ty)), "p"), ("uint64_t".to_string(), "n")];
        let mut args = vec![addr.clone(), count.clone()];
        if let Some(site) = site {
            params.push(("const oofrt_site *".to_string(), "site"));
            args.push(site.clone());
        }
        self.call_helper(&mut f.b, &params, code, &args);
    }

    /// `phase` for several values of type `ty` in raw memory.
    fn phase_of_values(&mut self, f: &mut FnLl, phase: Phase, ty: TyId, values: (&Value, &Value), site: &Value) {
        if let Some(g) = self.cx.phase_glue(phase, ty) {
            let code = format!("for (uint64_t i = 0; i < n; i++) {{ {g}(&p[i], site); }}");
            self.with_values(f, ty, values, &code, Some(site));
        }
    }

    /// The lifetime check of a member in raw memory: the links to the values that end, if the memory counts them by value,
    /// otherwise those into the root it lies in (`oofrt_table.h`, "Blocks of values").
    fn check_raw_memory(&mut self, f: &mut FnLl, (p, ty, member): (&PlaceLl, TyId, &Member), site: &Value) -> Gen<()> {
        let by_value = self.cx.headers.counted_by_value(ty);
        let size = self.layouts.layout(self.cx, ty).size;
        match member {
            Member::Block(BlockEnd::Freed) if self.cx.looks_for_links_in(ty) => {
                let own = self.cx.own_links(ty, "&p[i]");
                let code = format!(
                    "uint64_t len = oofrt_linked_block_size(p); if (len) {{ uint64_t n = 0; const oofrt_header *h = (void *)p; \
                     for (uint64_t i = 0; i < len / sizeof(*p); i++) {{ {own} }} oofrt_check_only_own_links(p, n, site); }}"
                );
                let params = [(format!("{} *", self.cx.cty(ty)), "p"), ("const oofrt_site *".to_string(), "site")];
                self.call_helper(&mut f.b, &params, &code, &[p.addr.clone(), site.clone()]);
            }
            Member::Values(count) if by_value => {
                let size = f.b.value(Scalar::I64, format!("mul i64 {}, {size}", count.text));
                self.rt(&mut f.b, "oofrt_check_values_unlinked", &[p.addr.clone(), size, site.clone()]);
            }
            Member::Value | Member::Storage if by_value => {
                let size = Value::int(Scalar::I64, size as i128);
                self.rt(&mut f.b, "oofrt_check_values_unlinked", &[p.addr.clone(), size, site.clone()]);
            }
            Member::Values(count) if !p.root.is_null() => {
                let root = self.root_value(&mut f.b, &p.root);
                let code = "if (n) { oofrt_check_unlinked_atomic(h, site); }";
                let params = [
                    ("oofrt_header *".to_string(), "h"),
                    ("uint64_t".to_string(), "n"),
                    ("const oofrt_site *".to_string(), "site"),
                ];
                self.call_helper(&mut f.b, &params, code, &[root, count.clone(), site.clone()]);
            }
            _ if !p.root.is_null() => {
                let check = format!("oofrt_check_unlinked{}", self.cx.atomic_suffix(ty));
                let root = self.root_value(&mut f.b, &p.root);
                self.rt(&mut f.b, &check, &[root, site.clone()]);
            }
            _ => {}
        }
        Ok(())
    }

    /// Freezes the `ty` value at `addr` as a span while a destruction walks it in place, if the walk runs destructors
    /// and frozen checks remain (`oofrt_freeze_span`, book: `hbc/destruction.md`, "Frozen storage"); returns the
    /// node of the span, for [`Self::thaw`].
    pub(crate) fn freeze_span(&mut self, f: &mut FnLl, addr: &Value, ty: TyId) -> Option<Value> {
        if !self.cx.freezes || !self.cx.phase_needed(Phase::Hooks, ty) || self.cx.is_zst(ty) {
            return None;
        }
        let span = f.b.alloca(FROZEN_SPAN_BYTES, 8);
        let code = format!("oofrt_freeze_span(s, p, sizeof({}), {});", self.cx.cty_ref(ty), self.cx.frozen_mark(ty));
        let params = [("oofrt_frozen_span *".to_string(), "s"), ("void *".to_string(), "p")];
        self.call_helper(&mut f.b, &params, &code, &[span.clone(), addr.clone()]);
        Some(span)
    }

    /// [`Self::freeze_span`] for `count` values of type `ty` from `addr` on.
    fn freeze_spans(&mut self, f: &mut FnLl, addr: &Value, ty: TyId, count: &Value) -> Option<Value> {
        if !self.cx.freezes || !self.cx.phase_needed(Phase::Hooks, ty) || self.cx.is_zst(ty) {
            return None;
        }
        let span = f.b.alloca(FROZEN_SPAN_BYTES, 8);
        let code = format!("oofrt_freeze_span(s, p, n * sizeof({}), {});", self.cx.cty_ref(ty), self.cx.frozen_mark(ty));
        let params =
            [("oofrt_frozen_span *".to_string(), "s"), ("void *".to_string(), "p"), ("uint64_t".to_string(), "n")];
        self.call_helper(&mut f.b, &params, &code, &[span.clone(), addr.clone(), count.clone()]);
        Some(span)
    }

    /// Ends the spans [`Self::freeze_span`] froze, innermost first.
    pub(crate) fn thaw(&mut self, f: &mut FnLl, spans: &[Value]) {
        for span in spans.iter().rev() {
            let params = [("oofrt_frozen_span *".to_string(), "s")];
            self.call_helper(&mut f.b, &params, "oofrt_thaw_span(s);", std::slice::from_ref(span));
        }
    }

    /// Whether each field of a destructor member has been moved out (an `i1`; `None`: available).
    fn moved_conditions(&mut self, f: &mut FnLl, fields: &[FieldAvailability]) -> Vec<Option<Value>> {
        fields
            .iter()
            .map(|a| match a {
                FieldAvailability::Available => None,
                FieldAvailability::MovedOut => Some(Value::bool(true)),
                FieldAvailability::Flags(flags) => {
                    let mut all = Value::bool(true);
                    for flag in flags {
                        let addr = f.local(*flag).cloned().expect("a drop flag has a value");
                        let set = f.b.load(Scalar::I1, &addr);
                        all = f.b.value(Scalar::I1, format!("and i1 {}, {}", all.text, set.text));
                    }
                    Some(f.b.value(Scalar::I1, format!("xor i1 {}, true", all.text)))
                }
            })
            .collect()
    }

    /// The call of the implicit destructor of the struct `def` (of type `ty`) on the value at `addr`, told which
    /// fields have been moved out (`destructor_call_on`), in a helper.
    fn destructor_call(&mut self, f: &mut FnLl, def: crate::datastructures::types::def::DefId, ty: TyId, addr: &Value, moved: &[Option<Value>]) {
        let cty = self.cx.cty(ty);
        let names: Vec<String> = (0..moved.len()).map(|i| format!("m{i}")).collect();
        let conditions: Vec<Option<String>> = moved.iter().zip(&names).map(|(m, n)| m.as_ref().map(|_| n.clone())).collect();
        let mut code = String::new();
        self.cx.destructor_call_on(&mut code, def, "(*v)", &conditions, "&(bool){false}");
        if code.trim().is_empty() {
            return;
        }
        let mut params = vec![(format!("{cty} *"), "v")];
        let mut args = vec![addr.clone()];
        for (m, name) in moved.iter().zip(&names) {
            if let Some(m) = m {
                params.push(("bool".to_string(), name.as_str()));
                args.push(m.clone());
            }
        }
        self.call_helper(&mut f.b, &params, code.trim(), &args);
    }

    /// `phase` for a shell (the owner at `owner` of an object of type `target`): the lifetime check of the target's
    /// storage (if it has a header) and freeing it (`shell_phase`).
    fn shell_phase(&mut self, f: &mut FnLl, phase: Phase, target: TyId, owner: &Value, site: &Value) {
        let words = self.cx.headers.object(target).words();
        let check = phase == Phase::Check && words > 0;
        if !check && phase != Phase::Free {
            return;
        }
        let object = f.b.load(Scalar::Ptr, owner);
        let present = f.b.value(Scalar::I1, format!("icmp ne ptr {}, null", object.text));
        let (yes, done) = (f.b.fresh_label("shell"), f.b.fresh_label("shell.done"));
        f.b.cond_br(&present, &yes, &done);
        f.b.label(&yes);
        if check {
            let header = self.rt(&mut f.b, "oofrt_header_at", &[object.clone(), Value::int(Scalar::I32, words as i128)]);
            let check = format!("oofrt_check_unlinked{}", self.cx.atomic_suffix(target));
            self.rt(&mut f.b, &check, &[header.expect("a header"), site.clone()]);
        } else {
            self.free(f, target, object);
            f.b.store(&Value::null(), owner);
        }
        f.b.br(&done);
        f.b.label(&done);
    }

    /// Frees the heap object `object` of type `target` (`free_call`).
    pub(crate) fn free(&mut self, f: &mut FnLl, target: TyId, object: Value) {
        if self.cx.headers.start_root(target) {
            self.rt(&mut f.b, "oofrt_free_start", &[object]);
        } else {
            let words = Value::int(Scalar::I32, self.cx.headers.object(target).words() as i128);
            self.rt(&mut f.b, "oofrt_free", &[object, words]);
        }
    }
}

/// The address (an `i64`) of a place: of its storage, or of the first element of an unsized slice or array target
/// (`place_address`).
fn place_address(ll: &mut Ll, f: &mut FnLl, p: &PlaceLl) -> Value {
    let addr = match &p.ty {
        PlaceTy::Ty(_) | PlaceTy::Variant { .. } => p.addr.clone(),
        PlaceTy::SliceTarget { slice, fat, .. } => ll.load_member(f, fat, *slice, "ptr", Scalar::Ptr),
        PlaceTy::BufferTarget { buffer, buf, .. } => ll.load_member(f, buf, *buffer, "data", Scalar::Ptr),
    };
    f.b.value(Scalar::I64, format!("ptrtoint ptr {} to i64", addr.text))
}
