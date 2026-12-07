//! Variables in scope, the static move state the compiler tracks for them, and the places reachable from them.
//!
//! The generator mirrors the compiler's static rules conservatively (book: ownership/copy-move.md): a place reached
//! from a local through fields and owners is *tracked* — moving it marks it moved-out, and a moved-out place (or an
//! aggregate containing it) is not used again until it is assigned; places reached through a link are not tracked.

use super::types::{StructDef, Ty};

/// A field path below a variable (indices into the struct's fields; owners are dereferenced transparently).
pub type Path = Vec<usize>;

#[derive(Debug, Clone)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
    pub mutable: bool,
    /// moved-out paths (the empty path is the whole variable)
    pub moved: Vec<Path>,
    /// loop nesting depth at the declaration: tracked moves are only generated at the same depth
    pub loop_depth: usize,
    /// nothing may be moved out of bindings, of global and shared-mutable variables, and of any variable inside
    /// a context block
    pub movable: bool,
    /// the binding of an immutable `lock` (a link `&T`): everything reached through it is frozen
    pub frozen: bool,
    pub kind: VarKind,
    /// not usable at the moment (inside a context block, or while a context uses the variable)
    pub hidden: bool,
    /// a variable of the code around the context block being generated
    captured: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarKind {
    Local,
    /// the name denotes a place locked by an enclosing `lock` block
    Binding,
    /// a global or shared-mutable variable: every context may use it
    Shared,
}

/// What a context block changes about a variable of the enclosing code, saved by [`Scope::enter_context`].
#[derive(Debug, Clone, Copy)]
pub struct Visibility {
    mutable: bool,
    movable: bool,
    hidden: bool,
    captured: bool,
}

/// A place expression reachable from a variable.
#[derive(Debug, Clone)]
pub struct Place {
    /// the place as an operand (`x`, `x.f`, `*o`, `b[2]`)
    pub text: String,
    /// the prefix used for field access, method calls and indexing (`o` for the target `*o`)
    pub access: String,
    pub ty: Ty,
    pub mutable: bool,
    /// root variable and the longest statically tracked prefix of the path
    pub var: usize,
    pub path: Path,
    /// the whole place is tracked (reached from `var` through fields and owners only)
    pub tracked: bool,
    /// the place is the target of a link or an owner (`*o`), not a field
    pub is_target: bool,
    /// the place is (inside) an element of a growable array or slice: nothing can be moved out of it
    pub is_elem: bool,
    /// the place is reached through an immutable link: everything it reaches is read-only (deep freeze), its
    /// mutable links and slices only read (the owners in generated programs are always `*mut T`)
    pub frozen: bool,
    /// the place lies in heap storage reached from the variable through owners and growable arrays only
    pub in_heap: bool,
}

/// Saved move states of the variables in scope (for merging control-flow paths).
pub type MoveSnapshot = Vec<Vec<Path>>;

#[derive(Debug, Default)]
pub struct Scope {
    pub vars: Vec<Var>,
    marks: Vec<usize>,
    /// buffer elements known to exist: (access text of the buffer place, index)
    guards: Vec<(String, usize)>,
    pub loop_depth: usize,
    /// tracked places locked by enclosing `lock` blocks (variable, path): they cannot be moved out of
    pub locked: Vec<(usize, Path)>,
}

fn overlaps(a: &[usize], b: &[usize]) -> bool {
    a.iter().zip(b).all(|(x, y)| x == y)
}

impl Scope {
    pub fn push_scope(&mut self) {
        self.marks.push(self.vars.len());
    }

    pub fn pop_scope(&mut self) {
        let mark = self.marks.pop().expect("balanced scopes");
        self.vars.truncate(mark);
    }

    pub fn declare(&mut self, name: String, ty: Ty, mutable: bool) {
        self.vars.push(Var {
            name,
            ty,
            mutable,
            moved: Vec::new(),
            loop_depth: self.loop_depth,
            movable: true,
            kind: VarKind::Local,
            hidden: false,
            captured: false,
            frozen: false,
        });
    }

    /// Declares the binding of a `lock` block.
    pub fn declare_binding(&mut self, name: String, ty: Ty, mutable: bool) {
        self.declare_fixed(name, ty, mutable, VarKind::Binding);
    }

    /// Declares a global or shared-mutable variable.
    pub fn declare_shared(&mut self, name: String, ty: Ty, mutable: bool) {
        self.declare_fixed(name, ty, mutable, VarKind::Shared);
    }

    fn declare_fixed(&mut self, name: String, ty: Ty, mutable: bool, kind: VarKind) {
        self.declare(name, ty, mutable);
        let var = self.vars.last_mut().expect("just declared");
        (var.movable, var.kind) = (false, kind);
        var.frozen = kind == VarKind::Binding && !mutable;
    }

    /// Restricts the variables in scope to what a context block may do with them (book: concurrency.md, "What a
    /// context may use"): link variables and lock bindings cannot be used at all, and neither can partially moved
    /// variables or those the enclosing code captured itself (inside a context they are links); copy values are
    /// captured by value and cannot be written; nothing is moved out of a variable piecewise. Returns the previous
    /// state for [`Scope::restore_visibility`].
    pub fn enter_context(&mut self) -> Vec<Visibility> {
        let saved = self.visibility();
        for v in self.vars.iter_mut().filter(|v| v.kind != VarKind::Shared) {
            let holds_link = match &v.ty {
                Ty::Link(..) | Ty::Slice(..) => true,
                Ty::Opt(inner) => matches!(**inner, Ty::Link(..)),
                _ => false,
            };
            v.hidden |= holds_link || v.kind == VarKind::Binding || v.captured || !v.moved.is_empty();
            v.mutable &= !v.ty.is_copy();
            v.movable = false;
            v.captured = true;
        }
        saved
    }

    /// Whether the variable belongs to the code around the context block being generated (inside the block it is
    /// reached through the link of its capture).
    pub fn captured(&self, var: usize) -> bool {
        self.vars[var].captured
    }

    /// Hides the variables with the given names (the ones a running context uses). Returns the previous state for
    /// [`Scope::restore_visibility`].
    pub fn hide(&mut self, names: &[String]) -> Vec<Visibility> {
        let saved = self.visibility();
        for v in &mut self.vars {
            v.hidden |= names.contains(&v.name);
        }
        saved
    }

    fn visibility(&self) -> Vec<Visibility> {
        let state =
            |v: &Var| Visibility { mutable: v.mutable, movable: v.movable, hidden: v.hidden, captured: v.captured };
        self.vars.iter().map(state).collect()
    }

    /// Undoes [`Scope::enter_context`] / [`Scope::hide`] for the variables that existed then.
    pub fn restore_visibility(&mut self, saved: &[Visibility]) {
        for (v, s) in self.vars.iter_mut().zip(saved) {
            (v.mutable, v.movable, v.hidden, v.captured) = (s.mutable, s.movable, s.hidden, s.captured);
        }
    }

    pub fn push_guard(&mut self, buffer_access: String, index: usize) {
        self.guards.push((buffer_access, index));
    }

    pub fn pop_guard(&mut self) {
        self.guards.pop();
    }

    /// The variable `name` is in scope and usable.
    pub fn visible(&self, name: &str) -> bool {
        self.vars.iter().any(|v| v.name == name && !v.hidden)
    }

    pub fn snapshot(&self) -> MoveSnapshot {
        self.vars.iter().map(|v| v.moved.clone()).collect()
    }

    /// Merges the state at the end of a path with `other` (the state at the end of another path to the same point):
    /// a place moved on either path counts as moved.
    pub fn merge(&mut self, other: &MoveSnapshot) {
        for (v, moved) in self.vars.iter_mut().zip(other) {
            for p in moved {
                if !v.moved.contains(p) {
                    v.moved.push(p.clone());
                }
            }
        }
    }

    pub fn restore(&mut self, snap: &MoveSnapshot) {
        for (v, moved) in self.vars.iter_mut().zip(snap) {
            v.moved = moved.clone();
        }
    }

    /// No part of `path` of `var` is moved out (neither a prefix nor an extension).
    pub fn usable(&self, var: usize, path: &[usize]) -> bool {
        self.vars[var].moved.iter().all(|m| !overlaps(m, path))
    }

    /// The place can be read (copied, linked to, or accessed through).
    pub fn readable(&self, p: &Place) -> bool {
        self.usable(p.var, &p.path)
    }

    /// The place can be assigned: it is mutable and nothing strictly containing it is moved out.
    pub fn assignable(&self, p: &Place) -> bool {
        if !p.mutable {
            return false;
        }
        // the target of an owner shares the owner's path, but lies strictly inside it
        let path = &p.path;
        let n = if p.tracked && !p.is_target { path.len() } else { path.len() + 1 };
        self.vars[p.var].moved.iter().all(|m| m.len() >= n || !overlaps(m, path))
    }

    /// Records an assignment of the place: what was moved out of it is available again.
    pub fn assigned(&mut self, p: &Place) {
        if p.tracked {
            let path = p.path.clone();
            self.vars[p.var].moved.retain(|m| !m.starts_with(&path));
        }
    }

    /// The value of the place (of a move type) can be moved out without a compile error. Optional places are taken
    /// (left `none`); other places are marked moved-out by [`Scope::moved`].
    pub fn movable(&self, p: &Place) -> bool {
        if p.ty.is_copy() || p.is_elem || !self.readable(p) {
            return false;
        }
        let var = &self.vars[p.var];
        if !var.movable {
            return false;
        }
        if matches!(p.ty, Ty::Opt(_)) {
            return p.mutable;
        }
        // a non-optional value reached through a link is never moved out (the field would be left without a value)
        let locked = self.locked.iter().any(|(v, path)| *v == p.var && overlaps(path, &p.path));
        p.tracked && var.loop_depth == self.loop_depth && !locked
    }

    /// Records that the value of the place was moved out.
    pub fn moved(&mut self, p: &Place) {
        if p.tracked && !matches!(p.ty, Ty::Opt(_)) {
            self.vars[p.var].moved.push(p.path.clone());
        }
    }

    /// Every place reachable from the variables in scope (up to a small depth).
    pub fn places(&self, structs: &[StructDef]) -> Vec<Place> {
        let mut out = Vec::new();
        for (i, v) in self.vars.iter().enumerate().filter(|(_, v)| !v.hidden) {
            let root = Place {
                text: v.name.clone(),
                access: v.name.clone(),
                ty: v.ty.clone(),
                mutable: v.mutable,
                var: i,
                path: Vec::new(),
                tracked: true,
                is_target: false,
                is_elem: false,
                frozen: v.frozen,
                in_heap: false,
            };
            self.expand(root, structs, 0, &mut out);
        }
        out
    }

    fn expand(&self, p: Place, structs: &[StructDef], depth: usize, out: &mut Vec<Place>) {
        let children = if depth >= 4 { Vec::new() } else { self.children(&p, structs) };
        out.push(p);
        for c in children {
            self.expand(c, structs, depth + 1, out);
        }
    }

    fn children(&self, p: &Place, structs: &[StructDef]) -> Vec<Place> {
        let frozen = p.frozen;
        let in_heap = match &p.ty {
            Ty::Owner(_) | Ty::Buf(_) => p.tracked || p.in_heap,
            Ty::Link(..) | Ty::Slice(..) => false,
            _ => p.in_heap,
        };
        let child = |text: String, access: String, ty: Ty, mutable: bool, field: Option<usize>, through_link: bool| {
            let ty = if frozen { ty.frozen() } else { ty };
            let mut path = p.path.clone();
            if let Some(f) = field
                && p.tracked
                && !through_link
            {
                path.push(f);
            }
            Place {
                text,
                access,
                ty,
                mutable,
                var: p.var,
                path,
                tracked: p.tracked && !through_link,
                is_target: field.is_none(),
                is_elem: p.is_elem,
                // the target of an immutable link is frozen
                frozen: frozen || through_link && !mutable && field.is_none(),
                in_heap,
            }
        };
        match &p.ty {
            Ty::Struct(s) => structs[*s]
                .fields
                .iter()
                .enumerate()
                .map(|(i, (name, t))| {
                    let text = format!("{}.{name}", p.access);
                    child(text.clone(), text, t.clone(), p.mutable, Some(i), false)
                })
                .collect(),
            // the target of a `*mut T` is mutable unless the owner is frozen
            Ty::Owner(t) => {
                vec![child(format!("*{}", p.access), p.access.clone(), (**t).clone(), !frozen, None, false)]
            }
            Ty::Link(m, t) => {
                vec![child(format!("*{}", p.access), p.access.clone(), (**t).clone(), *m && !frozen, None, true)]
            }
            Ty::Buf(t) | Ty::Slice(_, t) => self
                .guards
                .iter()
                .filter(|(b, _)| *b == p.access)
                .map(|(_, k)| {
                    let text = format!("{}[{k}]", p.access);
                    let mutable = match &p.ty {
                        Ty::Slice(m, _) => *m && !frozen,
                        _ => p.mutable,
                    };
                    let mut c = child(text.clone(), text, (**t).clone(), mutable, None, true);
                    c.is_target = false;
                    c.is_elem = true;
                    // the elements of a growable array are frozen only with the array, those of a slice also by an
                    // immutable slice
                    c.frozen = frozen || matches!(p.ty, Ty::Slice(false, _));
                    c
                })
                .collect(),
            _ => Vec::new(),
        }
    }
}
