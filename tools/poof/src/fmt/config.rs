//! The formatter settings of a `poof.toml`: the `[fmt]` table (D-2026-12-11a) with the layout keys `line-length`,
//! `indent` and `brace-style`, the optional rules chosen by `select` / `ignore`, and their options in `[fmt.rules.<name>]`.

use std::ops::Range;

use oof::utils::diag::Diag;
use oof::utils::formatter::{BraceStyle, Config};
use oof::utils::formatter::rules::{OptionKind, OptionValue, RULES, Rule, RuleConfig, rule};
use oof::utils::suggest::closest;
use toml::Spanned;
use toml::de::{DeString, DeTable, DeValue};

use crate::diag::{error, one_of};
use crate::settings::{Key, Value};

/// The keys of the `[fmt]` table.
const KEYS: [Key; 6] = [
    Key { name: "line-length", about: "the length lines are broken at, in characters" },
    Key { name: "indent", about: "the spaces per indentation level" },
    Key { name: "brace-style", about: "where the `{` of a body of several lines stands" },
    Key { name: "select", about: "the optional rules that apply instead of the default ones (`\"all\"`: every rule)" },
    Key { name: "ignore", about: "optional rules that do not apply" },
    Key { name: "rules", about: "the options of the rules, in tables `[fmt.rules.<name>]`" },
];

/// The values of `brace-style`.
const BRACE_STYLES: [(&str, BraceStyle); 2] = [("same-line", BraceStyle::SameLine), ("next-line", BraceStyle::NextLine)];

/// What `select` stands for, besides rule names: every rule.
const ALL: &str = "all";

/// The formatter configuration of the `[fmt]` table `table`; returns every error in the table, in the order of the
/// file.
pub fn parse(table: &DeTable<'_>) -> Result<Config, Vec<Diag>> {
    let mut fmt = FmtTable::default();
    for (key, value) in table.iter() {
        fmt.key(key, value);
    }
    fmt.errors.sort_by_key(|d| d.span.lo);
    if fmt.errors.is_empty() { Ok(fmt.config()) } else { Err(fmt.errors) }
}

/// The `[fmt]` table, being parsed.
#[derive(Default)]
struct FmtTable {
    line_length: Option<usize>,
    indent: Option<usize>,
    brace_style: BraceStyle,
    /// the rules named by `select` (`None`: the default rules)
    select: Option<Vec<&'static str>>,
    ignore: Vec<&'static str>,
    /// the options set in `[fmt.rules.<name>]`: rule, option, value
    options: Vec<(&'static str, &'static str, OptionValue)>,
    errors: Vec<Diag>,
}

impl FmtTable {
    /// Sets the key `key` to `value`.
    fn key(&mut self, key: &Spanned<DeString<'_>>, value: &Spanned<DeValue<'_>>) {
        let Some(k) = KEYS.iter().find(|k| k.name == key.get_ref()) else {
            let names = KEYS.iter().map(|k| k.name);
            self.errors.push(unknown("key", key.get_ref(), key.span(), "[fmt]", names));
            return;
        };
        let v = Value { key: k, value };
        let set = match k.name {
            "line-length" => v.integer(20, 1000).map(|n| self.line_length = Some(n as usize)),
            "indent" => v.integer(1, 16).map(|n| self.indent = Some(n as usize)),
            "brace-style" => v.choice(&BRACE_STYLES).map(|style| self.brace_style = style),
            "select" => rule_names(&v, true).map(|names| self.select = Some(names)),
            "ignore" => rule_names(&v, false).map(|names| self.ignore = names),
            "rules" => {
                self.rule_tables(&v);
                Ok(())
            }
            _ => unreachable!("every key of KEYS is handled"),
        };
        self.errors.extend(set.err());
    }

    /// The tables `[fmt.rules.<name>]` in the value of `rules`.
    fn rule_tables(&mut self, v: &Value<'_, '_>) {
        let Some(tables) = v.value.get_ref().as_table() else {
            self.errors.push(v.mismatch(&v.found(), "tables `[fmt.rules.<name>]`"));
            return;
        };
        for (name, options) in tables.iter() {
            let Some(r) = rule(name.get_ref()) else {
                let names = RULES.iter().map(|r| r.name);
                self.errors.push(unknown("rule", name.get_ref(), name.span(), "[fmt.rules]", names));
                continue;
            };
            let Some(options) = options.get_ref().as_table() else {
                let found = format!("found {}", options.get_ref().type_str());
                let msg = format!("`[fmt.rules.{}]` must be a table", r.name);
                self.errors.push(error(options.span(), msg, found).hint(format!("write the options below a header `[fmt.rules.{}]`", r.name)));
                continue;
            };
            for (option, value) in options.iter() {
                match rule_option(r, option, value) {
                    Ok((name, value)) => self.options.push((r.name, name, value)),
                    Err(d) => self.errors.push(d),
                }
            }
        }
    }

    /// The configuration the table describes.
    fn config(self) -> Config {
        let default = Config::default();
        let chosen = |r: &Rule| match &self.select {
            Some(names) => names.contains(&ALL) || names.contains(&r.name),
            None => r.default_on,
        };
        let rules = RULES
            .iter()
            .filter(|r| chosen(r) && !self.ignore.contains(&r.name))
            .map(|r| RuleConfig {
                name: r.name,
                options: self.options.iter().filter(|(rule, ..)| *rule == r.name).map(|(_, o, v)| (*o, *v)).collect(),
            })
            .collect();
        Config {
            line_length: self.line_length.unwrap_or(default.line_length),
            indent: self.indent.unwrap_or(default.indent),
            brace_style: self.brace_style,
            rules,
        }
    }
}

/// The option `option` of the rule `r`, set to `value`.
fn rule_option(
    r: &Rule,
    option: &Spanned<DeString<'_>>,
    value: &Spanned<DeValue<'_>>,
) -> Result<(&'static str, OptionValue), Diag> {
    let Some(o) = r.options.iter().find(|o| o.name == option.get_ref()) else {
        let place = format!("[fmt.rules.{}]", r.name);
        let names = r.options.iter().map(|o| o.name);
        let d = unknown("option", option.get_ref(), option.span(), &place, names.clone());
        return Err(if r.options.is_empty() { d.note(format!("`{}` has no options", r.name)) } else { d });
    };
    let key = Key { name: o.name, about: o.about };
    let v = Value { key: &key, value };
    let value = match o.kind {
        OptionKind::Bool => OptionValue::Bool(v.boolean()?),
        OptionKind::Int { min, max } => OptionValue::Int(v.integer(min, max)?),
        OptionKind::Choice(names) => OptionValue::Choice(v.choice(&names.iter().map(|n| (*n, *n)).collect::<Vec<_>>())?),
    };
    Ok((o.name, value))
}

/// The rule names of `select` or `ignore` (`"all"` only if `all`).
fn rule_names(v: &Value<'_, '_>, all: bool) -> Result<Vec<&'static str>, Diag> {
    let array = v.value.get_ref().as_array().ok_or_else(|| v.mismatch(&v.found(), "an array of rule names"))?;
    let names = || RULES.iter().map(|r| r.name).chain(all.then_some(ALL));
    array
        .iter()
        .map(|item| match item.get_ref().as_str() {
            Some(s) => names().find(|n| *n == s).ok_or_else(|| unknown("rule", s, item.span(), v.key.name, names())),
            None => Err(error(item.span(), format!("invalid rule in `{}`", v.key.name), "not a string")
                .note(format!("`{}` lists {}", v.key.name, v.key.about))
                .hint("quote the name of the rule, e.g. `\"sort-uses\"`")),
        })
        .collect()
}

/// The error that `name` at `span` in `place` is no `what` (`key`, `rule`, `option`) of the formatter, with the
/// closest of `candidates` as a suggestion.
fn unknown<'c>(
    what: &str,
    name: &str,
    span: Range<usize>,
    place: &str,
    candidates: impl Iterator<Item = &'c str> + Clone,
) -> Diag {
    let hint = match closest(name, candidates.clone()) {
        Some(similar) => format!("did you mean `{similar}`?"),
        None => format!("the {what}s are {}", one_of(candidates)),
    };
    error(span, format!("unknown {what} `{name}` in `{place}`"), format!("not a {what} of the formatter"))
        .note("poof rejects unknown names, so that a misspelling is not ignored silently")
        .hint(hint)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The configuration of the `[fmt]` table `src`, or the messages and first hints of its errors.
    fn parse_fmt(src: &str) -> Result<Config, Vec<(String, Option<String>)>> {
        let table = DeTable::parse(src).expect("valid TOML");
        let first_hint = |d: &Diag| d.hints().first().map(|h| h.to_string());
        parse(table.get_ref()).map_err(|ds| ds.iter().map(|d| (d.msg.clone(), first_hint(d))).collect())
    }

    fn names(config: &Config) -> Vec<&str> {
        config.rules.iter().map(|r| r.name).collect()
    }

    #[test]
    fn defaults_and_layout_keys() {
        assert_eq!(parse_fmt("").unwrap(), Config::default());
        let c = parse_fmt("line-length = 100\nindent = 2\n").unwrap();
        assert_eq!((c.line_length, c.indent), (100, 2));
        let defaults = [
            "trailing-comma",
            "block-spacing",
            "f-string-spacing",
            "attribute-lines",
            "struct-fields",
            "block-lines",
            "short-functions",
        ];
        assert_eq!(names(&c), defaults);
    }

    #[test]
    fn brace_styles() {
        assert_eq!(parse_fmt("brace-style = \"same-line\"\n").unwrap(), Config::default());
        assert_eq!(parse_fmt("brace-style = \"next-line\"\n").unwrap().brace_style, BraceStyle::NextLine);
        let errs = parse_fmt("brace-style = \"nextline\"\n").unwrap_err();
        assert_eq!(errs, [("invalid value `\"nextline\"` for `brace-style`".to_string(), Some("did you mean `\"next-line\"`?".to_string()))]);
    }

    #[test]
    fn select_ignore_and_rule_options() {
        let c = parse_fmt("select = [\"all\"]\nignore = [\"trailing-comma\"]\n[rules.blank-lines]\ncount = 2\n").unwrap();
        assert_eq!(names(&c)[..3], ["sort-uses", "blank-lines", "block-spacing"]);
        assert_eq!(c.rules[1].options, [("count", OptionValue::Int(2))]);
        let c = parse_fmt("select = [\"sort-uses\"]\n[rules.sort-uses]\ngroups = true\n").unwrap();
        assert_eq!(names(&c), ["sort-uses"]);
        assert_eq!(c.rules[0].options, [("groups", OptionValue::Bool(true))]);
        let c = parse_fmt("select = [\"short-functions\"]\n[rules.short-functions]\nstyle = \"arrow\"\n").unwrap();
        assert_eq!(c.rules[0].options, [("style", OptionValue::Choice("arrow"))]);
    }

    #[test]
    fn errors_name_the_mistake_and_suggest_a_fix() {
        let errs = parse_fmt("line-lenght = 80\nindent = 0\nselect = [\"sort-use\", 3]\nignore = [\"all\"]\n").unwrap_err();
        let expected = [
            ("unknown key `line-lenght` in `[fmt]`", Some("did you mean `line-length`?")),
            ("invalid value `0` for `indent`", Some("write an integer from 1 to 16")),
            ("unknown rule `sort-use` in `select`", Some("did you mean `sort-uses`?")),
            ("unknown rule `all` in `ignore`", Some("the rules are `trailing-comma`, `sort-uses`, `blank-lines`, `block-spacing`, `f-string-spacing`, `attribute-lines`, `struct-fields`, `block-lines` or `short-functions`")),
        ];
        let expected: Vec<_> = expected.iter().map(|(m, h)| (m.to_string(), h.map(str::to_string))).collect();
        assert_eq!(errs, expected);
        let errs = parse_fmt("[rules.blank-line]\n[rules.blank-lines]\ncont = 1\n[rules.trailing-comma]\nx = 1\n").unwrap_err();
        assert_eq!(errs[0], ("unknown rule `blank-line` in `[fmt.rules]`".to_string(), Some("did you mean `blank-lines`?".into())));
        assert_eq!(errs[1].0, "unknown option `cont` in `[fmt.rules.blank-lines]`");
        assert_eq!(errs[1].1.as_deref(), Some("did you mean `count`?"));
        assert_eq!(errs[2].0, "unknown option `x` in `[fmt.rules.trailing-comma]`");
        let errs = parse_fmt("[rules.blank-lines]\ncount = 9\n").unwrap_err();
        assert_eq!(errs[0].0, "invalid value `9` for `count`");
        let errs = parse_fmt("[rules.short-functions]\nstyle = \"arow\"\n").unwrap_err();
        assert_eq!(errs, [("invalid value `\"arow\"` for `style`".to_string(), Some("did you mean `\"arrow\"`?".to_string()))]);
    }
}
