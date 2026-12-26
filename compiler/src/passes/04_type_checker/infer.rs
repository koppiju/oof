//! Inference variables for untyped literals.
//!
//! Every unsuffixed integer literal gets a fresh `IntVar`, every unsuffixed float literal a fresh `FloatVar`
//! (see `docs/language-reference/src/lexical/literals.md`). Variables are unified with each other (`1 + 2`) and bound to a
//! concrete numeric type by their context. A variable remembers the values of the literals it stands for, so that
//! binding it to a type whose range does not contain them is reported, and so that its default type
//! (`i32`, `i64` or `u64` for integers, `f64` for floats) can be determined.

use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{FloatTy, InferVar, IntTy, TyId, TyKind, Types};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum VarKind {
    Int,
    Float,
}

#[derive(Debug, Clone)]
struct VarData {
    parent: u32,
    kind: VarKind,
    bound: Option<TyId>,
    /// `bound` is the default type: nothing else determined it
    defaulted: bool,
    /// values and spans of the integer literals unified into this variable
    lits: Vec<(i128, Span)>,
    /// values and spans of the float literals unified into this variable
    float_lits: Vec<(f64, Span)>,
    /// the variable was negated (it must not become an unsigned type)
    needs_signed: bool,
}

/// Outcome of checking whether a variable can take a type.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum BindCheck {
    Ok,
    /// an integer literal does not fit the type
    OutOfRange {
        value: i128,
        span: Span,
    },
    /// a negated literal cannot become unsigned
    Unsigned,
    /// the type is not numeric (or an int type for a float variable)
    Incompatible,
    /// an integer literal is not exactly representable in the float type (D119)
    InexactInt {
        value: i128,
        span: Span,
    },
    /// a float literal lies beyond the largest finite value of the float type
    FloatOutOfRange {
        value: f64,
        span: Span,
    },
}

/// Whether the integer `value` is exactly representable in the float type `f`.
pub(super) fn exact_in_float(value: i128, f: FloatTy) -> bool {
    match f {
        FloatTy::F32 => value as f32 as i128 == value,
        FloatTy::F64 => value as f64 as i128 == value,
    }
}

/// Whether the finite float `value` lies beyond the range of `f`: rounded to `f`, it becomes infinite. A value a
/// little above the largest finite value that rounds to it (`3.40282347e38` for `f32`) is in range.
pub(super) fn beyond_float_range(value: f64, f: FloatTy) -> bool {
    f == FloatTy::F32 && value.is_finite() && (value as f32).is_infinite()
}

#[derive(Debug, Default)]
pub(super) struct InferTable {
    vars: Vec<VarData>,
    /// the trials under way ([`Self::begin_trial`])
    trials: u32,
    /// what the trials changed: each variable with its state before the change, oldest first
    undo: Vec<(u32, VarData)>,
}

impl InferTable {
    /// A fresh variable for an unsuffixed integer literal of value `value`.
    pub fn new_int(&mut self, types: &mut Types, value: i128, span: Span) -> TyId {
        let v = self.vars.len() as u32;
        self.vars.push(VarData {
            parent: v,
            kind: VarKind::Int,
            bound: None,
            defaulted: false,
            lits: vec![(value, span)],
            float_lits: vec![],
            needs_signed: false,
        });
        types.intern(TyKind::IntVar(InferVar(v)))
    }

    /// A fresh variable for an unsuffixed float literal of value `value`.
    pub fn new_float(&mut self, types: &mut Types, value: f64, span: Span) -> TyId {
        let v = self.vars.len() as u32;
        let float_lits = vec![(value, span)];
        self.vars.push(VarData {
            parent: v,
            kind: VarKind::Float,
            bound: None,
            defaulted: false,
            lits: vec![],
            float_lits,
            needs_signed: false,
        });
        types.intern(TyKind::FloatVar(InferVar(v)))
    }

    /// Begins a trial: [`Self::end_trial`] with the returned mark takes back everything that is unified or bound until
    /// then. Trials may be nested.
    pub fn begin_trial(&mut self) -> usize {
        self.trials += 1;
        self.undo.len()
    }

    /// Ends the trial that began at `mark` and restores the variables that it changed.
    pub fn end_trial(&mut self, mark: usize) {
        self.trials -= 1;
        for (v, data) in self.undo.drain(mark..).rev() {
            self.vars[v as usize] = data;
        }
    }

    /// The representative `root` to be changed; a trial remembers its state.
    fn change(&mut self, root: u32) -> &mut VarData {
        if self.trials > 0 {
            self.undo.push((root, self.vars[root as usize].clone()));
        }
        &mut self.vars[root as usize]
    }

    /// The representative of the variable's equivalence class (union-find).
    pub fn find(&mut self, v: u32) -> u32 {
        let mut root = v;
        while self.vars[root as usize].parent != root {
            root = self.vars[root as usize].parent;
        }
        // path compression (a class that a trial made is taken back with it)
        let mut cur = if self.trials == 0 { v } else { root };
        while self.vars[cur as usize].parent != root {
            let next = self.vars[cur as usize].parent;
            self.vars[cur as usize].parent = root;
            cur = next;
        }
        root
    }

    /// The inference variable that `ty` is, if it is one.
    pub fn var_of(types: &Types, ty: TyId) -> Option<u32> {
        match types.kind(ty) {
            TyKind::IntVar(InferVar(v)) | TyKind::FloatVar(InferVar(v)) => Some(*v),
            _ => None,
        }
    }

    /// Resolves a type shallowly: a bound variable is replaced by its binding, an unbound one by its root.
    pub fn shallow(&mut self, types: &mut Types, ty: TyId) -> TyId {
        let mut ty = ty;
        loop {
            let Some(v) = Self::var_of(types, ty) else { return ty };
            let root = self.find(v);
            let data = &self.vars[root as usize];
            match data.bound {
                Some(b) => ty = b,
                None => {
                    return match data.kind {
                        VarKind::Int => types.intern(TyKind::IntVar(InferVar(root))),
                        VarKind::Float => types.intern(TyKind::FloatVar(InferVar(root))),
                    };
                }
            }
        }
    }

    pub fn kind(&mut self, v: u32) -> VarKind {
        let r = self.find(v);
        self.vars[r as usize].kind
    }

    /// Records that the variable's literal was negated (it cannot become unsigned).
    pub fn mark_signed(&mut self, v: u32) {
        let r = self.find(v);
        self.change(r).needs_signed = true;
    }

    /// Unifies two unbound variables.
    pub fn union(&mut self, a: u32, b: u32) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return;
        }
        let b = self.change(rb);
        b.parent = ra;
        let (lits, float_lits) = (std::mem::take(&mut b.lits), std::mem::take(&mut b.float_lits));
        let (kind_b, signed_b) = (b.kind, b.needs_signed);
        let da = self.change(ra);
        da.lits.extend(lits);
        da.float_lits.extend(float_lits);
        if kind_b == VarKind::Float {
            da.kind = VarKind::Float;
        }
        da.needs_signed |= signed_b;
    }

    /// Whether the variable can take type `ty`, or could have taken it.
    pub fn fits(&mut self, types: &Types, v: u32, ty: TyId) -> bool {
        self.can_bind(types, v, ty) == BindCheck::Ok
    }

    /// Whether the (unbound) variable can take type `ty`.
    pub fn can_bind(&mut self, types: &Types, v: u32, ty: TyId) -> BindCheck {
        let r = self.find(v);
        let data = &self.vars[r as usize];
        match (data.kind, types.kind(ty)) {
            (VarKind::Int, TyKind::Int(it)) => {
                if data.needs_signed && !it.is_signed() {
                    return BindCheck::Unsigned;
                }
                let (lo, hi) = it.range();
                for (value, span) in &data.lits {
                    if *value < lo || *value > hi {
                        return BindCheck::OutOfRange { value: *value, span: *span };
                    }
                }
                BindCheck::Ok
            }
            (_, TyKind::Float(f)) => {
                if let Some((value, span)) = data.lits.iter().find(|(v, _)| !exact_in_float(*v, *f)) {
                    return BindCheck::InexactInt { value: *value, span: *span };
                }
                match data.float_lits.iter().find(|(v, _)| beyond_float_range(*v, *f)) {
                    Some((value, span)) => BindCheck::FloatOutOfRange { value: *value, span: *span },
                    None => BindCheck::Ok,
                }
            }
            _ => BindCheck::Incompatible,
        }
    }

    /// Binds the (unbound) variable to `ty`.
    pub fn bind(&mut self, v: u32, ty: TyId) {
        let r = self.find(v);
        self.change(r).bound = Some(ty);
    }

    /// Binds the (unbound) variable to its default type.
    pub fn bind_default(&mut self, types: &mut Types, v: u32) -> TyId {
        let ty = self.default_of(types, v);
        let r = self.find(v);
        let data = self.change(r);
        (data.bound, data.defaulted) = (Some(ty), true);
        ty
    }

    /// If the variable took its default type: this type, and the literals.
    pub fn defaulted(&mut self, v: u32) -> Option<(TyId, Vec<Span>)> {
        let r = self.find(v);
        let data = &self.vars[r as usize];
        let spans = data.lits.iter().map(|l| l.1).chain(data.float_lits.iter().map(|l| l.1));
        data.bound.filter(|_| data.defaulted).map(|ty| (ty, spans.collect()))
    }

    /// The default type of an unbound variable: `i32`, `i64` or `u64` depending on the literal values; `f64`.
    pub fn default_of(&mut self, types: &mut Types, v: u32) -> TyId {
        let r = self.find(v);
        let data = &self.vars[r as usize];
        match data.kind {
            VarKind::Float => types.intern(TyKind::Float(FloatTy::F64)),
            VarKind::Int => {
                let literals: Vec<i128> = data.lits.iter().map(|l| l.0).collect();
                types.int(default_int_ty(&literals))
            }
        }
    }
}

/// The default type of integer literals with the values `literals` that share a type: the first one of `i32`, `i64`
/// and `u64` that holds them all.
pub(super) fn default_int_ty(literals: &[i128]) -> IntTy {
    let holds = |it: &IntTy| literals.iter().all(|v| (it.range().0..=it.range().1).contains(v));
    [IntTy::I32, IntTy::I64].into_iter().find(holds).unwrap_or(IntTy::U64)
}
