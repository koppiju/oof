//! The conversions that read function pointers as numbers or addresses, or the other way round, and would let C code
//! store a link (`datastructures/types/foreign_links.rs`). They are checked here because the function types of generic
//! code are known only for its instances.

use super::Mono;
use crate::datastructures::ir::hir::{Body, ExprKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::foreign_links::{ForeignTypes, Summaries, function_link_for_c};
use crate::datastructures::types::sigs::{EnumSig, StructSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Label};

impl Mono<'_> {
    /// Checks the conversions in `body`, the (rewritten) body of a concrete function, global or instance.
    pub(super) fn check_function_conversions(&mut self, body: &Body) {
        // the types of a check instance still have parameters
        if self.check_only.is_some() {
            return;
        }
        let module = self.program.def(body.owner).module;
        for e in &body.exprs {
            let ExprKind::Cast(value) = e.kind else {
                continue;
            };
            let Some(link) = function_link_for_c(self, body.expr(value).ty, e.ty) else {
                continue;
            };
            let mut d = link.in_conversion(self, |msg| Diag::error(module, e.span, msg));
            if let Some((def, args)) = &self.current
                && !args.is_empty()
            {
                d = d.note(format!("this is the instance `{}`", self.instance_display(*def, args)));
            }
            self.diags.push(d);
        }
    }
}

impl ForeignTypes for Mono<'_> {
    fn type_of(&mut self, kind: TyKind) -> TyId {
        self.typed.types.intern(kind)
    }

    fn member_defs(&mut self, ty: TyId) -> Vec<DefId> {
        match self.typed.types.kind(ty) {
            TyKind::Struct { def, .. } => self.typed.structs.get(def).map(StructSig::member_defs).unwrap_or_default(),
            TyKind::Enum { def, .. } => self.typed.enums.get(def).map(EnumSig::member_defs).unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    fn declared_members(&self, def: DefId) -> Vec<TyId> {
        if let Some(s) = self.generic_structs.get(&def).or_else(|| self.typed.structs.get(&def)) {
            return s.member_types();
        }
        match self.generic_enums.get(&def).or_else(|| self.typed.enums.get(&def)) {
            Some(e) => e.member_types(),
            None => self.typed.exts.get(&def).map(|e| e.repr).into_iter().collect(),
        }
    }

    fn summaries(&mut self) -> &mut Summaries {
        &mut self.foreign_links
    }

    fn show(&mut self, ty: TyId) -> String {
        self.ty_display(ty)
    }

    fn name_of(&self, def: DefId) -> String {
        self.program.def(def).name.clone()
    }

    fn declared_at(&self, def: DefId, msg: String) -> Label {
        let d = self.program.def(def);
        Label { module: d.module, span: d.span, msg }
    }
}

#[cfg(test)]
mod tests {
    use crate::datastructures::library::LibraryFns;
    use crate::passes::resolver::load_source;
    use crate::passes::type_checker::check_program;
    use crate::utils::diag::{Diag, Diags};

    /// The errors of the conversions in `src`, which the type checker accepts.
    fn errors(src: &str) -> Vec<Diag> {
        let mut diags = Diags::default();
        let mut program = load_source(src, &mut diags);
        let typed = check_program(&program, &mut diags);
        assert!(!diags.has_errors(), "{:#?}", diags.list);
        super::super::run(&mut program, typed, LibraryFns::Reached).1
    }

    /// The program that gives C code the function in a `Handler`, whose parameter has the type `param`.
    fn handler(param: &str) -> String {
        format!(
            "struct Item(u32 id)\nstruct Handler(unsafe fn u0 ({param}) run)\n\
             usize address(&Handler h) {{ unsafe *(h as #Handler as #usize) }}\nu8 main() {{ 0 }}"
        )
    }

    #[test]
    fn a_function_given_to_c_code_has_no_place_for_a_link() {
        for param in ["#mut &Item", "#mut [?&Item; 2]"] {
            let found = errors(&handler(param));
            assert_eq!(found.len(), 1, "{found:#?}");
            assert!(found[0].msg.contains(&format!("store a link behind the `{param}` of `unsafe fn")), "{found:#?}");
            assert!(found[0].labels.iter().any(|l| l.msg == "the function type is declared here"), "{found:#?}");
        }
        assert!(errors(&handler("#mut #Item")).is_empty());
        assert!(errors(&handler("#&Item")).is_empty());
        for param in ["&Item", "?&Item", "&mut ?&Item"] {
            let found = errors(&handler(param));
            assert!(found[0].msg.contains(&format!("a link in the `{param}` of `unsafe fn")), "{found:#?}");
        }
        let as_pointer = handler("#mut &Item").replace("usize address", "#u8 address").replace("as #usize", "as ##u8");
        assert_eq!(errors(&as_pointer).len(), 1);
    }

    #[test]
    fn functions_of_c_code_are_checked_per_instance() {
        let src = |arg: &str| {
            format!(
                "struct Item(u64 id)\n\
                 (unsafe fn u0 (#mut T)) get[T](usize a) {{\n    mut at := a\n    \
                 unsafe {{ *(&mut at as #mut usize as #mut unsafe fn u0 (#mut T)) }}\n}}\n\
                 u8 main() {{\n    _f := get[{arg}](0)\n    0\n}}"
            )
        };
        for arg in ["?&Item", "(&Item, u8)", "[&Item]"] {
            let found = errors(&src(arg));
            assert_eq!(found.len(), 1, "{arg}: {found:#?}");
            let instance = format!("this is the instance `get[{arg}]`");
            assert!(found[0].notes.contains(&instance), "{found:#?}");
        }
        assert!(errors(&src("#Item")).is_empty());
        assert!(errors(&src("Item")).is_empty());
    }

    #[test]
    fn functions_of_c_code_return_no_links() {
        let src = "struct Item(u32 id)\nstruct Bad(#mut ?&Item at)\n\
                   (unsafe fn &Item ()) giver(usize a) {\n    mut at := a\n    \
                   unsafe { *(&mut at as #mut usize as #mut unsafe fn &Item ()) }\n}\nu8 main() { 0 }";
        assert_eq!(errors(src).len(), 1);
        assert!(errors(&src.replace("fn &Item", "fn #Item")).is_empty());
        let fails = src
            .replace("fn &Item ()", "fn u32 () !Err")
            .replace("struct Bad", "enum Err(Bad(#mut ?&Item), Other)\nstruct Bad");
        assert_eq!(errors(&fails).len(), 1);
    }

    #[test]
    fn function_pointers_read_as_other_data_are_checked() {
        let src = |conversion: &str| {
            format!(
                "struct Item(u32 id)\nstruct Handler(unsafe fn u0 (&Item) run)\nstruct InC(usize run)\n\
                 struct Named(Handler h, u32 n)\n\
                 struct InNext(usize run, #Handler next)\nstruct Same(unsafe fn u0 (&Item) run)\n\
                 u0 convert(#Handler h, ##Handler hh, #u8 bytes, #[Handler; 2] hs, #Named n) {{\n    _p := {conversion}\n}}\nu8 main() {{ 0 }}"
            )
        };
        for conversion in [
            "h as #InC",
            "h as #[usize; 1]",
            "h as ##u8",
            "hh as #usize",
            "hh as ##u8",
            "h as #(u64, u8)",
            "h as #f64",
            "h as #InNext",
            "hs as #InNext",
            "hs as #Named",
            "n as #[Handler; 3]",
        ] {
            assert_eq!(errors(&src(conversion)).len(), 1, "{conversion}");
        }
        for conversion in [
            "h as usize",
            "h as #u8",
            "h as #mut Handler",
            "h as #Named",
            "bytes as #Handler",
            "h as #u0",
            "h as #f32",
            "h as #Same",
            "hs as #Handler",
            "h as #[Handler; 2]",
            "n as #Handler",
        ] {
            assert!(errors(&src(conversion)).is_empty(), "{conversion}: {:#?}", errors(&src(conversion)));
        }
    }

    #[test]
    fn user_data_is_passed_as_bytes() {
        // what the hint for `#mut App` in the declaration says
        let src = "struct Event(i32 code)\nstruct App(u32 n, fn u0 (&Event) on_event)\n\
                   struct Callback(unsafe fn u0 (#mut u8) run)\n\
                   extern \"C\" { u0 set_user_data(#mut u8 app)\n u0 set_callback(usize f) }\n\
                   u0 show(&Event _e) { }\n\
                   unsafe u0 fire(#mut u8 data) {\n    app := unsafe &*(data as #mut App)\n    \
                   e := Event(1)\n    f := app.on_event\n    f(&e)\n}\n\
                   u8 main() {\n    mut app := App(1, show)\n    c := Callback(fire)\n    \
                   unsafe set_user_data(&mut app as #mut App as #mut u8)\n    \
                   unsafe set_callback(unsafe *(&c as #Callback as #usize))\n    0\n}";
        let found = errors(src);
        assert!(found.is_empty(), "{found:#?}");
    }

    #[test]
    fn functions_that_stay_in_the_program_may_take_places_for_links() {
        let main = |stmts: &str| {
            format!(
                "struct Item(u32 id)\nstruct Ops(unsafe fn u0 (#mut ?&Item) clear)\n\
                 extern \"C\" {{ #mut u8 malloc(usize n)\n u0 free(#mut u8 p) }}\n\
                 unsafe u0 clear(#mut ?&Item at) {{ unsafe {{ *at = none }} }}\nu8 main() {{\n{stmts}\n0\n}}"
            )
        };
        for stmts in [
            "a := Ops(clear)\nb := Ops(clear)\n_same := &a as #Ops as usize == &b as #Ops as usize",
            "t := unsafe malloc(16) as #mut unsafe fn u0 (#mut ?&Item)\n\
             unsafe { *t = clear }\nunsafe free(t as #mut u8)",
            "mut ?&Item l = none\nf := clear\nunsafe f(&mut l as #mut ?&Item)",
        ] {
            let found = errors(&main(stmts));
            assert!(found.is_empty(), "{stmts}: {found:#?}");
        }
    }
}
