//! The errors for links that foreign code could store or pass on.

use super::{Direction, ForeignLink, ForeignTypes, LinkKind, Step};
use crate::datastructures::types::ty::TyId;
use crate::utils::diag::Diag;

/// The number of declarations on the way to the link that an error shows, starting with the last one.
const SHOWN_DECLARATIONS: usize = 4;

/// `d` with the label `msg` at its own location.
fn label_itself(d: Diag, msg: impl Into<String>) -> Diag {
    let span = d.span;
    d.local_label(span, msg)
}

impl ForeignLink {
    /// The error for the type `ty` in the declaration of `function`, whose values go in `direction`. `report` makes an
    /// error at that type from the message.
    pub fn in_declaration<W: ForeignTypes>(
        &self,
        world: &mut W,
        ty: TyId,
        function: &str,
        direction: Direction,
        report: impl FnOnce(String) -> Diag,
    ) -> Diag {
        let msg = match self.function_message(world) {
            Some(msg) => msg,
            None => {
                let shown = world.show(ty);
                format!("`{function}` could store a {} behind `{shown}`, which nothing would count", self.noun())
            }
        };
        let place = world.show(self.place);
        let label = match self.passed {
            true => format!("a `{place}` can pass between the program and C code through this"),
            false => format!("C code can write a `{place}` through this"),
        };
        let d = label_itself(report(msg), label);
        let d = self.with_declarations(world, d).note(self.reason()).hint(self.change(world));
        let mut steps = self.through.iter().filter(|s| !matches!(s, Step::Ext { .. }));
        match (steps.next_back(), self.link) {
            (None, LinkKind::Link { .. }) if direction == Direction::ToC => d.hint(format!(
                "if `{function}` only exchanges the links there with each other, as a sorting function does, declare \
                 `#mut u8` instead and convert the pointer with `as #mut u8`"
            )),
            (Some(Step::Member { .. }), _) => {
                let back = world.show(ty);
                d.hint(format!(
                    "if C code only keeps the pointer for the program, as user data, declare `#mut u8` instead: convert \
                     the pointer with `as #mut u8` for C code, and back with `as {back}` in the callback"
                ))
            }
            _ => d,
        }
    }

    /// The error for a conversion that lets the program exchange functions with C code ([`function_link_for_c`]).
    pub fn in_conversion<W: ForeignTypes>(&self, world: &mut W, report: impl FnOnce(String) -> Diag) -> Diag {
        let msg = self.function_message(world).expect("only links in function types are searched");
        let d = label_itself(report(msg), "function pointers can pass between the program and C code here");
        self.with_declarations(world, d).note(self.reason()).hint(self.change(world)).hint(
            "if no C code is involved, convert the pointer to `usize` to compare addresses, or to `#mut u8` to free \
             the memory or to use it for something else",
        )
    }

    fn noun(&self) -> &'static str {
        match self.link {
            LinkKind::Link { .. } => "link",
            LinkKind::Slice { .. } => "slice",
        }
    }

    fn reason(&self) -> &'static str {
        match self.passed {
            true => {
                "the program counts the links to an object to know when it may be destroyed; a function gives up the \
                 links it gets, and C code did not count those it passes"
            }
            false => {
                "the program counts the links to an object to know when it may be destroyed; C code cannot count those \
                 it stores"
            }
        }
    }

    /// The message for a link that a function could store which passes between the program and C code.
    fn function_message<W: ForeignTypes>(&self, world: &mut W) -> Option<String> {
        let (ty, part) = self.through.iter().find_map(|s| match s {
            Step::Function { ty, part, .. } => Some((*ty, *part)),
            _ => None,
        })?;
        let (ty, part, noun) = (world.show(ty), world.show(part), self.noun());
        if self.passed {
            return Some(format!(
                "a {noun} in the `{part}` of `{ty}` could pass between the program and C code, which nothing would count"
            ));
        }
        Some(format!("C code could store a {} behind the `{part}` of `{ty}`, which nothing would count", noun))
    }

    /// Adds labels at the last declarations that lead to the place.
    fn with_declarations<W: ForeignTypes>(&self, world: &mut W, mut d: Diag) -> Diag {
        let (mut inside_function, mut shown) = (false, 0);
        for step in &self.through {
            let label = match step {
                Step::Function { .. } => {
                    inside_function = true;
                    continue;
                }
                Step::Member { def, .. } if inside_function => {
                    inside_function = false;
                    world.declared_at(*def, "the function type is declared here".to_string())
                }
                Step::Member { def, .. } => world.declared_at(*def, "C code gets there through this".to_string()),
                Step::Ext { ty, def, repr } => {
                    let msg = format!("`{}` stands for `{}`", world.show(*ty), world.show(*repr));
                    world.declared_at(*def, msg)
                }
            };
            d = d.with_label(label);
            shown += 1;
            if shown == SHOWN_DECLARATIONS {
                break;
            }
        }
        d
    }

    /// What to change so that C code stores no link.
    fn change<W: ForeignTypes>(&self, world: &mut W) -> String {
        let (mutable, optional) = match self.link {
            LinkKind::Slice { elem } => {
                let (place, elem) = (world.show(self.place), world.show(elem));
                let span = if self.passed { "`#Span`" } else { "it" };
                return format!(
                    "declare a struct for the pointer and the length that C code writes, such as `struct Span(#{elem} \
                     data, usize len)`, write {span} in place of `{place}`, and read the elements through its pointer in \
                     `unsafe` code"
                );
            }
            LinkKind::Link { mutable, optional, .. } => (mutable, optional),
        };
        let declare = match self.through.iter().find(|s| !matches!(s, Step::Ext { .. })) {
            None => format!("declare it as `{}`", world.show(self.instead)),
            Some(Step::Function { instead, .. }) => {
                format!("write `{}` in the function type", world.show(*instead))
            }
            Some(Step::Member { def, instead }) => {
                format!("use a type with `{}` in `{}`", world.show(*instead), world.name_of(*def))
            }
            Some(Step::Ext { .. }) => unreachable!("skipped above"),
        };
        let (exception, link) = match (mutable, optional) {
            (false, false) => ("", "&*p"),
            (true, false) => ("", "&mut *p"),
            (false, true) => (", unless `p` is null", "some(&*p)"),
            (true, true) => (", unless `p` is null", "some(&mut *p)"),
        };
        format!("{declare}, and make the link from the pointer `p` in `unsafe` code{exception}: `{link}`")
    }
}
