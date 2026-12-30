//! The optional rules of the formatter: each is named, described and has options with defaults ([`RULES`]). The
//! configuration selects rules by name (`select` / `ignore` in `[fmt]` of a `poof.toml`) and sets their options
//! (`[fmt.rules.<name>]`). Adding a rule means writing its `apply` function and adding a [`Rule`] to [`RULES`].

mod attribute_lines;
mod blank_lines;
mod block_lines;
mod block_spacing;
mod f_string_spacing;
mod short_functions;
mod sort_uses;
mod struct_fields;
mod trailing_comma;

use super::Config;
use super::doc::Doc;
use super::layout;

/// When a rule runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// on the line structure of the source, before long lines are broken
    Source,
    /// after long lines are broken (again after each round of breaking, until nothing changes)
    Layout,
}

/// The value of a rule option.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionValue {
    Bool(bool),
    Int(i64),
    /// one of the names of [`OptionKind::Choice`]
    Choice(&'static str),
}

/// The values a rule option takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionKind {
    Bool,
    /// an integer from `min` to `max`
    Int { min: i64, max: i64 },
    /// one of these names
    Choice(&'static [&'static str]),
}

/// An option of a rule.
#[derive(Debug)]
pub struct RuleOption {
    pub name: &'static str,
    /// what it sets, for help texts and diagnostics
    pub about: &'static str,
    pub kind: OptionKind,
    pub default: OptionValue,
}

/// An optional formatting rule.
#[derive(Debug)]
pub struct Rule {
    pub name: &'static str,
    /// what the rule does, for help texts and diagnostics
    pub about: &'static str,
    /// whether the rule applies when the configuration selects no rules explicitly
    pub default_on: bool,
    pub options: &'static [RuleOption],
    pub phase: Phase,
    /// applies the rule with the given options; returns whether the document changed
    pub apply: fn(&mut Doc, &Options) -> bool,
}

/// Every rule, in the order they apply within a phase.
pub static RULES: [Rule; 9] = [
    trailing_comma::RULE,
    sort_uses::RULE,
    blank_lines::RULE,
    block_spacing::RULE,
    f_string_spacing::RULE,
    attribute_lines::RULE,
    struct_fields::RULE,
    block_lines::RULE,
    short_functions::RULE,
];

/// The rule named `name`.
pub fn rule(name: &str) -> Option<&'static Rule> {
    RULES.iter().find(|r| r.name == name)
}

/// The rules that apply by default.
pub fn default_rules() -> Vec<RuleConfig> {
    RULES.iter().filter(|r| r.default_on).map(RuleConfig::new).collect()
}

/// A rule chosen by the configuration, with the options it sets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleConfig {
    pub name: &'static str,
    /// the options set explicitly; the others have their default values
    pub options: Vec<(&'static str, OptionValue)>,
}

impl RuleConfig {
    /// `rule` with the default values of its options.
    pub fn new(rule: &'static Rule) -> RuleConfig {
        RuleConfig { name: rule.name, options: Vec::new() }
    }
}

/// The option values a rule runs with, and the layout options of the formatter.
pub struct Options<'c> {
    /// the configuration of the formatter
    pub config: &'c Config,
    rule: &'static Rule,
    set: &'c [(&'static str, OptionValue)],
}

impl Options<'_> {
    /// The value of the option `name` of the rule (set, else its default).
    fn value(&self, name: &str) -> OptionValue {
        let set = self.set.iter().find(|(n, _)| *n == name).map(|(_, v)| *v);
        set.unwrap_or_else(|| {
            let option = self.rule.options.iter().find(|o| o.name == name);
            option.unwrap_or_else(|| panic!("`{}` has no option `{name}`", self.rule.name)).default
        })
    }

    /// The value of the integer option `name`.
    pub fn int(&self, name: &str) -> i64 {
        match self.value(name) {
            OptionValue::Int(i) => i,
            _ => panic!("`{name}` is no integer option"),
        }
    }

    /// The value of the boolean option `name`.
    pub fn bool(&self, name: &str) -> bool {
        match self.value(name) {
            OptionValue::Bool(b) => b,
            _ => panic!("`{name}` is no boolean option"),
        }
    }

    /// The name chosen by the option `name`.
    pub fn choice(&self, name: &str) -> &'static str {
        match self.value(name) {
            OptionValue::Choice(chosen) => chosen,
            _ => panic!("`{name}` is no option with names"),
        }
    }
}

/// Applies the rules of `config` that run in `phase` to `doc`; returns whether the document changed.
pub fn apply(doc: &mut Doc, config: &Config, phase: Phase) -> bool {
    let mut changed = false;
    for chosen in RULES.iter().filter(|r| r.phase == phase) {
        if let Some(rule) = config.rules.iter().find(|c| c.name == chosen.name) {
            let applied = (chosen.apply)(doc, &Options { config, rule: chosen, set: &rule.options });
            if applied && phase == Phase::Source {
                // a line break that the rule put into a block on one line opens that block
                layout::expand_blocks(doc);
            }
            changed |= applied;
        }
    }
    changed
}

#[cfg(test)]
mod tests;
