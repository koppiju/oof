//! Matching the arguments of a call to the parameters of a candidate: positional arguments come first and are for the
//! parameters from the left on, named arguments may follow in any order, and a parameter with a default value may be
//! left out (`docs/language-reference/src/expr/calls.md#arguments`).

use std::ops::Index;

use super::overloads::{Cand, CandParam};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::type_checker::{Checker, plural};
use crate::utils::diag::Diag;

/// The parameters of the arguments of a call: `map[i]` is the index of the parameter of the argument `i`.
pub(super) struct ArgMap {
    /// the parameter of every argument
    pub(super) params: Vec<usize>,
    /// the parameters left out, in declaration order, with their default values
    pub(super) omitted: Vec<(usize, DefId)>,
}

impl Index<usize> for ArgMap {
    type Output = usize;

    fn index(&self, arg: usize) -> &usize {
        &self.params[arg]
    }
}

/// Why a candidate does not take the arguments of a call. Arguments and parameters are given by their indices.
pub(super) enum ArgMismatch {
    /// more positional arguments than parameters
    TooMany,
    PositionalAfterNamed { arg: usize, named: usize },
    UnknownName { arg: usize },
    /// `arg` names a parameter that `first` is already for
    GivenTwice { arg: usize, first: usize },
    /// the parameters without a default value that are left out
    Missing(Vec<usize>),
}

/// "expected 2 arguments, found 3"
pub(super) fn arg_count_msg(expected: usize, found: usize) -> String {
    format!("expected {}, found {}", plural(expected, "argument"), found)
}

/// Matches the arguments `args` of a call to the parameters `params`.
pub(super) fn match_args(params: &[CandParam], args: &[ast::Arg]) -> Result<ArgMap, ArgMismatch> {
    let mut map: Vec<usize> = Vec::new();
    let mut named = None;
    for (arg, a) in args.iter().enumerate() {
        let param = match (&a.name, named) {
            (None, Some(named)) => return Err(ArgMismatch::PositionalAfterNamed { arg, named }),
            (None, None) if arg < params.len() => arg,
            (None, None) => return Err(ArgMismatch::TooMany),
            (Some(n), _) => {
                named = named.or(Some(arg));
                params.iter().position(|p| p.name == n.name).ok_or(ArgMismatch::UnknownName { arg })?
            }
        };
        if let Some(first) = map.iter().position(|p| *p == param) {
            return Err(ArgMismatch::GivenTwice { arg, first });
        }
        map.push(param);
    }
    let left_out = || (0..params.len()).filter(|p| !map.contains(p));
    let missing: Vec<usize> = left_out().filter(|p| params[*p].default.is_none()).collect();
    if !missing.is_empty() {
        return Err(ArgMismatch::Missing(missing));
    }
    let omitted = left_out().filter_map(|p| Some((p, params[p].default?))).collect();
    Ok(ArgMap { params: map, omitted })
}

/// Whether candidate `c` takes the arguments `args` by number and names (whatever their types).
pub(super) fn accepts_args(c: &Cand, args: &[ast::Arg]) -> bool {
    match_args(&c.params, args).is_ok()
}

/// "`a`", "`a` and `b`", "`a`, `b` and `c`"
fn listed(names: &[&str]) -> String {
    let quoted: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    match quoted.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => quoted.concat(),
    }
}

impl<'p> Checker<'p> {
    /// Reports that the only candidate `cand` for the call of `name` at `span` does not take the arguments `args`.
    pub(super) fn report_arg_mismatch(
        &mut self,
        name: &str,
        cand: &Cand,
        args: &[ast::Arg],
        mismatch: ArgMismatch,
        span: Span,
    ) {
        let sig = self.sig_str(name, cand);
        let declared = self.cand_label(cand, format!("`{name}` is declared here: `{sig}`"));
        let has_defaults = cand.params.iter().any(|p| p.default.is_some());
        let error = |c: &Self, msg: String| c.err(span, msg).with_label_opt(declared);
        let one_per_param = format!("pass one argument per parameter of `{sig}`");
        let d = match mismatch {
            ArgMismatch::TooMany if has_defaults => {
                let found = args.len();
                error(self, format!("expected at most {}, found {found}", plural(cand.params.len(), "argument")))
                    .hint(format!("remove the arguments that `{sig}` has no parameters for"))
            }
            ArgMismatch::TooMany => error(self, arg_count_msg(cand.params.len(), args.len())).hint(one_per_param),
            ArgMismatch::PositionalAfterNamed { arg, named } => {
                let d = error(self, "a positional argument cannot follow a named argument".into())
                    .local_label(args[named].value.span, "from this argument on, the arguments are named")
                    .local_label(args[arg].value.span, "this argument has no name")
                    .note(
                        "positional arguments are for the parameters from the left on, so that all of them come before \
                         the named ones",
                    );
                self.name_the_argument(d, cand, args, arg)
            }
            ArgMismatch::UnknownName { arg } => {
                let unknown = args[arg].name.as_ref().expect("a named argument");
                let d = error(self, format!("there is no parameter named `{}`", unknown.name))
                    .local_label(unknown.span, "no parameter has this name");
                let names = cand.params.iter().map(|p| p.name.as_str());
                self.suggestion_hint(d, &unknown.name, names, &format!("use the parameter names of `{sig}`"))
            }
            ArgMismatch::GivenTwice { arg, first } => {
                let param = args[arg].name.as_ref().map_or("", |n| n.name.as_str());
                error(self, format!("the parameter `{param}` is given more than once"))
                    .local_label(args[first].value.span, format!("the first argument for `{param}`"))
                    .local_label(args[arg].value.span, format!("another argument for `{param}`"))
                    .hint(format!("remove one of the arguments for `{param}`"))
            }
            ArgMismatch::Missing(_) if !has_defaults && args.iter().all(|a| a.name.is_none()) => {
                error(self, arg_count_msg(cand.params.len(), args.len())).hint(one_per_param)
            }
            ArgMismatch::Missing(missing) => {
                let names: Vec<&str> = missing.iter().map(|p| cand.params[*p].name.as_str()).collect();
                let msg = match names.as_slice() {
                    [one] => format!("missing argument for parameter `{one}`"),
                    _ => format!("missing arguments for the parameters {}", listed(&names)),
                };
                let d = error(self, msg);
                let d = if has_defaults { d.note("only a parameter with a default value can be left out") } else { d };
                let written: Vec<String> = names.iter().map(|n| format!("{n}: ..")).collect();
                d.hint(format!("pass {} by name: `{}`", listed(&names), written.join(", ")))
            }
        };
        self.emit(d);
    }

    /// `d` with the hint to name the positional argument `arg`, if a parameter is left that it may be for.
    fn name_the_argument(&self, d: Diag, cand: &Cand, args: &[ast::Arg], arg: usize) -> Diag {
        let given_by_name = |p: &CandParam| args.iter().any(|a| a.name.as_ref().is_some_and(|n| n.name == p.name));
        let positional = args.iter().take_while(|a| a.name.is_none()).count();
        match cand.params.iter().skip(positional).find(|p| !given_by_name(p)) {
            Some(p) if !p.name.is_empty() => {
                let value = self.source_text(args[arg].value.span);
                d.hint(format!("name this argument, too: `{}: {value}`", p.name))
            }
            _ => d.hint("remove the argument: the other arguments already are for all parameters"),
        }
    }
}
