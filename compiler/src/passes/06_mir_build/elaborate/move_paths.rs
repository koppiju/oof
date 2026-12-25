//! Move paths: the places whose initialization state is tracked statically.
//!
//! A move path is a local, or a place reached from a local through struct fields and owners (the *trackable
//! prefix* of a place, [`TyCx::tracked_prefix_len`]). Paths form a tree per local; a path's subtree is the path
//! and all its descendants.

use std::collections::HashMap;

use crate::datastructures::ir::mir::{Body, Local, LocalDecl, Place, Projection, StatementKind, TerminatorKind};
use crate::datastructures::types::ty::TyId;
use crate::passes::mir_build::{PTy, TyCx};
use crate::utils::fx_hash::FxHashMap;

#[derive(Debug)]
pub(super) struct MovePath {
    pub local: Local,
    pub proj: Vec<Projection>,
    pub parent: Option<usize>,
    pub children: Vec<usize>,
    pub ty: TyId,
    /// this path and all its descendants
    pub subtree: Vec<usize>,
    /// a mutable link (or raw address) to a place overlapping this path is created somewhere in the body, so the
    /// value may be overwritten through it
    pub mutably_linked: bool,
}

/// The move paths of a body.
#[derive(Default)]
pub(super) struct Paths {
    pub paths: Vec<MovePath>,
    index: FxHashMap<(Local, Vec<Projection>), usize>,
}

impl Paths {
    /// The move paths of a body: every local, plus the trackable prefixes of all places it uses. Also returns the
    /// locals that carry a header because some link points into their frame storage (their destruction needs a
    /// lifetime check, see `rewrite`), with the linked places.
    pub fn of_body(tcx: &TyCx, body: &Body) -> (Paths, HashMap<Local, Vec<Place>>) {
        let mut paths = Paths::default();
        for i in 0..body.locals.len() {
            paths.add(tcx, &body.locals, &Place::local(Local(i as u32)));
        }
        let mut frame_links: HashMap<Local, Vec<Place>> = HashMap::new();
        let mut all: Vec<&Place> = Vec::new();
        let mut mutably_linked: Vec<&Place> = Vec::new();
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(d, rv) => {
                        all.push(d);
                        all.extend(rv.operands().into_iter().filter_map(|o| o.place()));
                        all.extend(rv.place());
                        mutably_linked.extend(tcx.writably_linked_place(&body.locals, d, rv));
                        if let Some(place) = rv.linked_place()
                            && tcx.root_is_local(&body.locals, place)
                        {
                            frame_links.entry(place.local).or_default().push(place.clone());
                        }
                    }
                    StatementKind::SetNone(p) | StatementKind::Drop(p) => all.push(p),
                    StatementKind::DestroyGroup { places, .. } => all.extend(places),
                    StatementKind::Rt(op) => all.extend(&op.test),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { args, destination, .. } = &bb.terminator.kind {
                all.push(destination);
                all.extend(args.iter().filter_map(|o| o.place()));
            }
        }
        for p in all {
            paths.add(tcx, &body.locals, p);
        }
        paths.compute_subtrees();
        for path in &mut paths.paths {
            let place = Place { local: path.local, projection: path.proj.clone(), global: None };
            path.mutably_linked = mutably_linked.iter().any(|l| l.may_overlap(&place));
        }
        (paths, frame_links)
    }

    /// The path of a whole local.
    pub fn root(&self, l: Local) -> usize {
        self.index[&(l, vec![])]
    }

    /// The path of the longest trackable prefix of `place`, and whether it is the whole place.
    pub fn lookup(&self, tcx: &TyCx, locals: &[LocalDecl], place: &Place) -> Option<(usize, bool)> {
        if place.global.is_some() {
            return None;
        }
        let n = tcx.tracked_prefix_len(locals, place);
        let idx = *self.index.get(&(place.local, place.projection[..n].to_vec()))?;
        Some((idx, n == place.projection.len()))
    }

    /// Adds the paths of all trackable prefixes of `place`.
    fn add(&mut self, tcx: &TyCx, locals: &[LocalDecl], place: &Place) {
        if place.global.is_some() {
            return;
        }
        let n = tcx.tracked_prefix_len(locals, place);
        let mut parent: Option<usize> = None;
        let mut t = PTy::Ty(locals[place.local.0 as usize].ty);
        for k in 0..=n {
            if k > 0 {
                t = tcx.project_ty(t, &place.projection[k - 1]);
            }
            let key = (place.local, place.projection[..k].to_vec());
            let idx = match self.index.get(&key) {
                Some(i) => *i,
                None => {
                    let ty = match t {
                        PTy::Ty(t) => t,
                        _ => tcx.typed.common.error,
                    };
                    let i = self.paths.len();
                    self.paths.push(MovePath {
                        local: place.local,
                        proj: key.1.clone(),
                        parent,
                        children: vec![],
                        ty,
                        subtree: vec![],
                        mutably_linked: false,
                    });
                    if let Some(p) = parent {
                        self.paths[p].children.push(i);
                    }
                    self.index.insert(key, i);
                    i
                }
            };
            parent = Some(idx);
        }
    }

    /// Computes the subtree of every path (children are added after their parents).
    fn compute_subtrees(&mut self) {
        for i in (0..self.paths.len()).rev() {
            let mut st = vec![i];
            for c in self.paths[i].children.clone() {
                st.extend(self.paths[c].subtree.iter().copied());
            }
            self.paths[i].subtree = st;
        }
    }

    pub fn place(&self, i: usize) -> Place {
        Place { local: self.paths[i].local, projection: self.paths[i].proj.clone(), global: None }
    }

    /// The child of path `i` reached by the projection `p`.
    pub fn child(&self, i: usize, p: &Projection) -> Option<usize> {
        self.paths[i].children.iter().copied().find(|c| self.paths[*c].proj.last() == Some(p))
    }
}
