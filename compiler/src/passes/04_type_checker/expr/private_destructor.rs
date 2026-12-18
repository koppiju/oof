//! Calls of a destructor that is private to another module (`items/structs.md`, "Linear structs";
//! `items/visibility.md`, "Visibility and destruction"): outside its module, a value of such a type is linear and
//! ends only in a function that consumes it. The error names those functions instead of suggesting to make the
//! destructor `pub`, which would undo the point of keeping it private (and the destructor the compiler provides for
//! a `@linear` type has no declaration to change).

use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Destructor;
use crate::passes::type_checker::Checker;
use crate::utils::consumers::{ConsumerScope, alternatives};

impl<'p> Checker<'p> {
    /// The struct or enum whose destructor is the function `f`, with that destructor.
    pub(super) fn destructor_owner(&self, f: DefId) -> Option<(DefId, Destructor)> {
        let structs = self.structs.iter().filter_map(|(d, s)| Some((*d, s.destructor?)));
        let enums = self.enums.iter().filter_map(|(d, e)| Some((*d, e.destructor?)));
        structs.chain(enums).find(|(_, dtor)| dtor.def == f)
    }

    /// Reports the call at `span` of the destructor `dtor` of the struct or enum `owner`, private to another module;
    /// `value`: the argument the call would destroy, if it is written.
    pub(super) fn report_private_destructor(&mut self, owner: DefId, dtor: Destructor, span: Span, value: Option<Span>) {
        let decl = self.program.def(owner);
        let n = decl.name.clone();
        let m = self.program.module(decl.module).display_name().to_string();
        let scope = ConsumerScope {
            program: self.program,
            types: &self.types,
            fns: &self.fns,
            module: self.module,
            within: self.b.owner,
        };
        let consumers = scope.consumers(owner, &n, Some(dtor));
        let mut d = self.err(span, format!("the destructor of the linear type `{n}` is private to module `{m}`"));
        d = match dtor.provided {
            true => d.label(
                decl.module,
                decl.span,
                format!("`{n}` is declared `@linear` here: its destructor is provided by the compiler, private to `{m}`"),
            ),
            false => {
                let f = self.program.def(dtor.def);
                d.label(f.module, f.span, format!("the destructor of `{n}` is declared here without `pub`"))
            }
        };
        for c in &consumers {
            let f = self.program.def(c.def);
            d = d.label(f.module, f.span, format!("`{}` consumes values of `{n}`", c.name));
        }
        let names: Vec<String> = consumers.iter().map(|c| c.name.clone()).collect();
        let ends = format!(
            "outside module `{m}`, a value of `{n}` cannot be destroyed: it can only end by being passed to a \
             function that consumes it (takes it by value)"
        );
        d = match alternatives(&names) {
            Some(list) => d.note(format!("{ends}; visible here: {list}")),
            None => d.note(format!("{ends}; none is visible here")),
        };
        let v = value.map(|v| self.source_text(v)).filter(|v| !v.is_empty());
        let hint = match (consumers.first(), &v) {
            (Some(c), Some(v)) if consumers.len() == 1 => format!("pass `{v}` to it: `{}`", c.call(v)),
            (Some(c), Some(v)) => format!("pass `{v}` to one of them: `{}`", c.call(v)),
            (Some(c), None) => format!("pass the value to `{}` instead", c.name),
            (None, _) => {
                let x = v.map_or("the value".to_string(), |v| format!("`{v}`"));
                format!(
                    "return {x} or pass it on to code that consumes it; module `{m}` has to declare a `pub` \
                     function that consumes a `{n}` for other modules to end its values"
                )
            }
        };
        let d = d.hint(hint);
        self.emit(d);
    }
}
