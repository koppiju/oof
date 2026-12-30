//! The declarations of foreign and exported functions that would let C code store a link
//! (`datastructures/types/foreign_links.rs`).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::foreign_links::{Direction, ForeignTypes, Summaries, link_for_c};
use crate::datastructures::types::sigs::{EnumSig, ParamSig, StructSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Label};

impl Checker<'_> {
    /// Reports the parameters `params` and the result `ret` of the function `sig` through which C code could store a
    /// link. The parameters go in the direction `params_go`, the result the other way.
    pub(super) fn check_links_for_c(&mut self, params: &[ParamSig], sig: &ast::FnSig, ret: TyId, params_go: Direction) {
        let name = &sig.name.name;
        for (p, ast_p) in params.iter().zip(&sig.params) {
            self.check_link_for_c(p.ty, ast_p.ty.span, name, params_go);
        }
        let ret_goes = if params_go == Direction::ToC { Direction::FromC } else { Direction::ToC };
        self.check_link_for_c(ret, sig.ret.span, name, ret_goes);
    }

    /// Reports the type `ty` in the declaration of `function` if C code could store a link through it.
    fn check_link_for_c(&mut self, ty: TyId, span: Span, function: &str, direction: Direction) {
        // (other types are reported already)
        if !self.is_ffi_safe(ty) {
            return;
        }
        if let Some(link) = link_for_c(self, ty, direction) {
            let module = self.module;
            let d = link.in_declaration(self, ty, function, direction, |msg| Diag::error(module, span, msg));
            self.emit(d);
        }
    }
}

impl ForeignTypes for Checker<'_> {
    fn type_of(&mut self, kind: TyKind) -> TyId {
        self.types.intern(kind)
    }

    fn member_defs(&mut self, ty: TyId) -> Vec<DefId> {
        match self.kind_of(ty) {
            TyKind::Struct { def, .. } => self.structs.get(&def).map(StructSig::member_defs).unwrap_or_default(),
            TyKind::Enum { def, .. } => self.enums.get(&def).map(EnumSig::member_defs).unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    fn declared_members(&self, def: DefId) -> Vec<TyId> {
        if let Some(s) = self.structs.get(&def) {
            return s.member_types();
        }
        match self.enums.get(&def) {
            Some(e) => e.member_types(),
            None => self.exts.get(&def).map(|e| e.repr).into_iter().collect(),
        }
    }

    fn summaries(&mut self) -> &mut Summaries {
        &mut self.foreign_links
    }

    fn show(&mut self, ty: TyId) -> String {
        self.ty_str(ty)
    }

    fn name_of(&self, def: DefId) -> String {
        self.program.def(def).name.clone()
    }

    fn declared_at(&self, def: DefId, msg: String) -> Label {
        self.def_label(def, msg)
    }
}
