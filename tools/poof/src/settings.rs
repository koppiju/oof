//! The compiler settings of a `poof.toml` ([`Settings`]): the keys of the `[settings]` table and of the
//! `[mode.<name>]` tables. Settings are layered — a mode overrides `[settings]`, the command line overrides both —
//! and finally applied to a compilation [`Job`] of the compiler.

use std::ops::Range;

use oof::datastructures::capabilities::HaltsMode;
use oof::datastructures::instrumentation::{CheckCategories, CheckCategory, HbcMode, OwnershipRepr, StaticMode};
use oof::datastructures::layout::Metadata;
use oof::driver::{DiagStyle, Job};
use oof::passes::report;
use oof::utils::diag::pretty::ColorChoice;
use oof::utils::suggest::closest;
use toml::Spanned;
use toml::de::{DeString, DeTable, DeValue};

use oof::utils::diag::Diag;

use crate::diag::{error, one_of};

/// What `poof build` and `poof run` print about the program's runtime checks (D-2026-12-22m); `poof check` always
/// prints the full report (as JSON with `Json`, else as text).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReportSetting {
    /// nothing
    Off,
    /// the count of checks per category with the change since the last build (the default of `release`)
    Summary,
    /// the summary and the checks that are new since the last build (the default of `dev` and other modes)
    New,
    /// the full report as text
    Text,
    /// the full report as JSON
    Json,
    /// the text report with the operations the program writes explicitly (locks, D141; `assume`, D157; like
    /// `oofc --report=all`)
    All,
}

impl ReportSetting {
    /// The settings by their names in `poof.toml` and in `--report=<name>`.
    pub const NAMES: [(&str, ReportSetting); 6] = [
        ("new", ReportSetting::New),
        ("summary", ReportSetting::Summary),
        ("off", ReportSetting::Off),
        ("text", ReportSetting::Text),
        ("json", ReportSetting::Json),
        ("all", ReportSetting::All),
    ];

    /// The setting named `name`.
    pub fn from_name(name: &str) -> Option<ReportSetting> {
        Self::NAMES.iter().find(|(n, _)| *n == name).map(|(_, r)| *r)
    }

    /// The setting of mode `mode` where no layer sets one: `summary` in `release`, else `new`.
    pub fn default_for(mode: &str) -> ReportSetting {
        if mode == "release" { ReportSetting::Summary } else { ReportSetting::New }
    }

    /// Whether builds print the full report (through the compiler) rather than poof's summary or nothing.
    pub fn is_full(self) -> bool {
        matches!(self, ReportSetting::Text | ReportSetting::Json | ReportSetting::All)
    }
}

/// Compiler settings; a key that is `None` keeps the value of the layer below (in the end, the compiler's default).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Settings {
    pub report: Option<ReportSetting>,
    pub hbc: Option<HbcMode>,
    /// the static mode for the whole program and the further categories of checks that are errors
    /// (`--static=<categories>`)
    pub static_mode: Option<(StaticMode, CheckCategories)>,
    /// strict mode for the whole program and the further categories of checks that are errors
    /// (`--strict=<categories>`), in addition to `static_mode`
    pub strict_mode: Option<(StaticMode, CheckCategories)>,
    /// whether the report lists the arithmetic checks (`false`: like `oofc --no-arith-report`)
    pub arith_report: Option<bool>,
    /// what happens where a function is not proven to halt (like `oofc --halts`)
    pub halts: Option<HaltsMode>,
    pub ownership_repr: Option<OwnershipRepr>,
    pub metadata: Option<Metadata>,
    pub cycle_checks: Option<bool>,
    /// whether errors record their traces (D227; `false`: like `oofc --no-error-traces`)
    pub error_traces: Option<bool>,
    pub diagnostics: Option<DiagStyle>,
    pub color: Option<ColorChoice>,
    /// the optimization level of the C compiler (`-O<n>`)
    pub opt_level: Option<u8>,
    /// whether the C compiler emits debug information (`-g`)
    pub debug_info: Option<bool>,
    /// further flags of the C compiler
    pub cflags: Option<Vec<String>>,
}

/// A key of a settings table and what it sets (for the notes of diagnostics).
pub(crate) struct Key {
    pub(crate) name: &'static str,
    pub(crate) about: &'static str,
}

/// The keys of a settings table.
const KEYS: [Key; 15] = [
    Key { name: "report", about: "what builds print about the runtime checks (`poof check` prints them all)" },
    Key { name: "arith-report", about: "whether the report lists arithmetic checks (`false`: like `--no-arith-report`)" },
    Key { name: "hbc", about: "how much instrumentation hybrid borrow checking removes (like `oofc --hbc`)" },
    Key { name: "static", about: "which remaining runtime checks are errors (like `oofc --static=<categories>`)" },
    Key {
        name: "strict",
        about: "which runtime checks the compiler inserts are errors, those of `assume` excepted (like `oofc \
                --strict=<categories>`)",
    },
    Key { name: "halts", about: "what happens where a function is not proven to halt (like `oofc --halts`)" },
    Key { name: "ownership-repr", about: "the runtime representation of the ownership forest" },
    Key { name: "metadata", about: "where the metadata of memory-safety checks lives (like `oofc --metadata`)" },
    Key { name: "cycle-checks", about: "whether ownership cycle checks are kept (`false`: like `--no-cycle-checks`)" },
    Key { name: "error-traces", about: "whether errors record where they come from (like `oofc --error-traces`)" },
    Key { name: "diagnostics", about: "how diagnostics are printed (like `oofc --diagnostics`)" },
    Key { name: "color", about: "whether output is coloured (like `oofc --color`)" },
    Key { name: "opt-level", about: "the optimization level of the C compiler (`-O<n>`)" },
    Key { name: "debug-info", about: "whether the C compiler emits debug information (`-g`)" },
    Key { name: "cflags", about: "further flags of the C compiler" },
];

/// The names of the keys of a settings table.
pub fn key_names() -> impl Iterator<Item = &'static str> {
    KEYS.iter().map(|k| k.name)
}

impl Settings {
    /// The settings of `table`, which is called `table_name` in diagnostics (`[settings]`, `[mode.release]`).
    /// Returns every error in the table, in the order of the file.
    pub fn parse(table: &DeTable<'_>, table_name: &str) -> Result<Settings, Vec<Diag>> {
        let mut settings = Settings::default();
        let mut errors: Vec<Diag> =
            table.iter().filter_map(|(key, value)| settings.set(key, value, table_name).err()).collect();
        errors.sort_by_key(|d| d.span.lo);
        if errors.is_empty() { Ok(settings) } else { Err(errors) }
    }

    /// Sets the key `key` to `value`.
    fn set(&mut self, key: &Spanned<DeString<'_>>, value: &Spanned<DeValue<'_>>, table_name: &str) -> Result<(), Diag> {
        let Some(k) = KEYS.iter().find(|k| k.name == key.get_ref()) else {
            return Err(unknown_key(key.get_ref(), key.span(), table_name));
        };
        let v = Value { key: k, value };
        match k.name {
            "report" => self.report = Some(v.choice(&ReportSetting::NAMES)?),
            "arith-report" => self.arith_report = Some(v.boolean()?),
            "hbc" => self.hbc = Some(v.choice(&[("optimized", HbcMode::Optimized), ("full", HbcMode::Full)])?),
            "static" => self.static_mode = Some(v.static_mode(StaticMode::Checks)?),
            "strict" => self.strict_mode = Some(v.static_mode(StaticMode::Strict)?),
            "halts" => self.halts = Some(v.choice(&HaltsMode::NAMES)?),
            "ownership-repr" => {
                let names: Vec<_> =
                    OwnershipRepr::names().filter_map(|n| Some((n, OwnershipRepr::from_name(n)?))).collect();
                self.ownership_repr = Some(v.choice(&names)?);
            }
            "metadata" => {
                let names: Vec<_> = Metadata::names().filter_map(|n| Some((n, Metadata::from_name(n)?))).collect();
                self.metadata = Some(v.choice(&names)?);
            }
            "cycle-checks" => self.cycle_checks = Some(v.boolean()?),
            "error-traces" => self.error_traces = Some(v.boolean()?),
            "diagnostics" => {
                self.diagnostics = Some(v.choice(&[("pretty", DiagStyle::Pretty), ("plain", DiagStyle::Plain)])?);
            }
            "color" => {
                let names =
                    [("auto", ColorChoice::Auto), ("always", ColorChoice::Always), ("never", ColorChoice::Never)];
                self.color = Some(v.choice(&names)?);
            }
            "opt-level" => self.opt_level = Some(v.opt_level()?),
            "debug-info" => self.debug_info = Some(v.boolean()?),
            "cflags" => self.cflags = Some(v.strings()?),
            _ => unreachable!("every key of KEYS is handled"),
        }
        Ok(())
    }

    /// Replaces the values of `self` by those that `over` sets.
    pub fn overlay(&mut self, over: &Settings) {
        fn pick<T: Clone>(below: &mut Option<T>, above: &Option<T>) {
            if above.is_some() {
                below.clone_from(above);
            }
        }
        pick(&mut self.report, &over.report);
        pick(&mut self.hbc, &over.hbc);
        pick(&mut self.static_mode, &over.static_mode);
        pick(&mut self.strict_mode, &over.strict_mode);
        pick(&mut self.arith_report, &over.arith_report);
        pick(&mut self.halts, &over.halts);
        pick(&mut self.ownership_repr, &over.ownership_repr);
        pick(&mut self.metadata, &over.metadata);
        pick(&mut self.cycle_checks, &over.cycle_checks);
        pick(&mut self.error_traces, &over.error_traces);
        pick(&mut self.diagnostics, &over.diagnostics);
        pick(&mut self.color, &over.color);
        pick(&mut self.opt_level, &over.opt_level);
        pick(&mut self.debug_info, &over.debug_info);
        pick(&mut self.cflags, &over.cflags);
    }

    /// Sets the options of `job` that these settings set (`debug-info` is the compiler's `--debug-info`). The flags of
    /// the C compiler are `-O<opt-level>` and the `cflags`, in this order.
    pub fn apply(&self, job: &mut Job) {
        if let Some(r) = self.report {
            job.report = match r {
                ReportSetting::Off | ReportSetting::Summary | ReportSetting::New => None,
                ReportSetting::Text => Some(report::Format::Text),
                ReportSetting::Json => Some(report::Format::Json),
                ReportSetting::All => Some(report::Format::Text),
            };
            job.options.report_explicit = r == ReportSetting::All;
        }
        let options = &mut job.options;
        options.hbc = self.hbc.unwrap_or(options.hbc);
        for (mode, categories) in [self.static_mode, self.strict_mode].into_iter().flatten() {
            options.request_static(mode, categories);
        }
        if let Some(on) = self.arith_report {
            options.no_arith_report = !on;
        }
        options.halts = self.halts.unwrap_or(options.halts);
        options.ownership_repr = self.ownership_repr.unwrap_or(options.ownership_repr);
        options.metadata = self.metadata.unwrap_or(options.metadata);
        if let Some(on) = self.cycle_checks {
            options.no_cycle_checks = !on;
        }
        if let Some(on) = self.error_traces {
            options.no_error_traces = !on;
        }
        job.style = self.diagnostics.unwrap_or(job.style);
        job.color = self.color.unwrap_or(job.color);
        if let Some(on) = self.debug_info {
            job.options.debug_info = on;
        }
        job.cflags.extend(self.opt_level.map(|n| format!("-O{n}")));
        job.cflags.extend(self.cflags.iter().flatten().cloned());
    }
}

/// The error of the key `key` at `span`, which is no setting.
fn unknown_key(key: &str, span: Range<usize>, table_name: &str) -> Diag {
    let negatable = ["arith-report", "cycle-checks", "debug-info", "error-traces"];
    let hint = match key.strip_prefix("no-").filter(|rest| negatable.contains(rest)) {
        Some(positive) => format!("write `{positive} = false`"),
        None => match closest(key, key_names()) {
            Some(similar) => format!("did you mean `{similar}`?"),
            None => format!("the settings are {}", one_of(key_names())),
        },
    };
    error(span, format!("unknown key `{key}` in `{table_name}`"), "not a compiler setting")
        .note("poof rejects unknown keys, so that a misspelt setting is not ignored silently")
        .hint(hint)
}

/// The value of a settings key, being parsed.
pub(crate) struct Value<'v, 'i> {
    pub(crate) key: &'v Key,
    pub(crate) value: &'v Spanned<DeValue<'i>>,
}

impl Value<'_, '_> {
    /// The error that the value (described as `found`) is not `expected`, without a hint.
    fn invalid(&self, found: &str, expected: &str) -> Diag {
        let msg = format!("invalid value {found} for `{}`", self.key.name);
        error(self.value.span(), msg, format!("expected {expected}"))
            .note(format!("`{}` sets {}", self.key.name, self.key.about))
    }

    /// The error that the value (described as `found`) is not `expected`, with the hint to write that.
    pub(crate) fn mismatch(&self, found: &str, expected: &str) -> Diag {
        self.invalid(found, expected).hint(format!("write {expected}"))
    }

    /// The type of the value, for messages.
    pub(crate) fn found(&self) -> String {
        match self.value.get_ref() {
            DeValue::String(s) => format!("`\"{s}\"`"),
            other => format!("of type {}", other.type_str()),
        }
    }

    /// The value associated with the string naming it in `names`.
    fn choice<T: Copy>(&self, names: &[(&str, T)]) -> Result<T, Diag> {
        let expected = one_of(names.iter().map(|(n, _)| *n)).replace('`', "\"");
        let Some(s) = self.value.get_ref().as_str() else {
            return Err(self.mismatch(&self.found(), &expected));
        };
        if let Some((_, value)) = names.iter().find(|(n, _)| *n == s) {
            return Ok(*value);
        }
        Err(match closest(s, names.iter().map(|(n, _)| *n)) {
            Some(similar) => self.invalid(&self.found(), &expected).hint(format!("did you mean `\"{similar}\"`?")),
            None => self.mismatch(&self.found(), &expected),
        })
    }

    pub(crate) fn boolean(&self) -> Result<bool, Diag> {
        self.value.get_ref().as_bool().ok_or_else(|| self.mismatch(&self.found(), "`true` or `false`"))
    }

    /// `static` and `strict`, which request `mode`: `"off"` / `false`, `"on"` / `true`, or the mode with further
    /// categories of checks, like `oofc --static=<categories>` (D-2026-12-17e): `"all"`, a comma-separated list
    /// (`"bounds,arith"`) or an array of names (`["bounds", "stack"]`). `static = "strict"` requests strict mode.
    fn static_mode(&self, mode: StaticMode) -> Result<(StaticMode, CheckCategories), Diag> {
        let none = CheckCategories::default();
        let value = self.value.get_ref();
        if let Some(on) = value.as_bool() {
            return Ok((if on { mode } else { StaticMode::Off }, none));
        }
        let list = match value.as_array() {
            Some(items) => items.iter().map(|i| i.get_ref().as_str()).collect::<Option<Vec<_>>>().map(|n| n.join(",")),
            None => value.as_str().map(str::to_string),
        };
        let words: &[(&str, StaticMode)] = match mode {
            StaticMode::Checks => &[("off", StaticMode::Off), ("strict", StaticMode::Strict), ("on", mode)],
            _ => &[("off", StaticMode::Off), ("on", mode)],
        };
        let quoted: Vec<String> = words.iter().map(|(w, _)| format!("`\"{w}\"`")).collect();
        let expected = format!(
            "{} or categories of checks: `\"all\"`, `\"bounds,arith\"` or `[\"bounds\", \"stack\"]`",
            quoted.join(", ")
        );
        let Some(list) = list.as_deref() else { return Err(self.mismatch(&self.found(), &expected)) };
        if let Some((_, mode)) = words.iter().find(|(w, _)| *w == list) {
            return Ok((*mode, none));
        }
        CheckCategories::parse(list).map(|c| (mode, c)).ok_or_else(|| {
            let unknown = list.split(',').map(str::trim).find(|n| CheckCategories::parse(n).is_none());
            let names = CheckCategory::ALL.into_iter().map(CheckCategory::name).chain(["all"]);
            let similar = unknown.and_then(|n| closest(n, names.chain(words.iter().map(|(w, _)| *w))));
            let d = self.invalid(&self.found(), &expected);
            match similar {
                Some(similar) => d.hint(format!("did you mean `\"{similar}\"`?")),
                None => d.hint(format!("the categories are {}", CheckCategories::EXPECTED)),
            }
        })
    }

    /// `opt-level`: an integer from 0 to 3.
    fn opt_level(&self) -> Result<u8, Diag> {
        Ok(u8::try_from(self.integer(0, 3)?).expect("from 0 to 3"))
    }

    /// An integer from `min` to `max`.
    pub(crate) fn integer(&self, min: i64, max: i64) -> Result<i64, Diag> {
        let value = self.value.get_ref().as_integer();
        let number = value.and_then(|i| i64::from_str_radix(i.as_str(), i.radix()).ok());
        number.filter(|n| (min..=max).contains(n)).ok_or_else(|| {
            let found = match value {
                Some(i) => format!("`{}`", i.as_str()),
                None => self.found(),
            };
            self.mismatch(&found, &format!("an integer from {min} to {max}"))
        })
    }

    /// An array of strings.
    fn strings(&self) -> Result<Vec<String>, Diag> {
        let mismatch = || self.mismatch(&self.found(), "an array of strings");
        let array = self.value.get_ref().as_array().ok_or_else(mismatch)?;
        array
            .iter()
            .map(|item| match item.get_ref().as_str() {
                Some(s) => Ok(s.to_string()),
                None => Err(error(item.span(), format!("invalid flag in `{}`", self.key.name), "not a string")
                    .note(format!("`{}` sets {}, one string per flag", self.key.name, self.key.about))
                    .hint("quote the flag, e.g. `\"-march=native\"`")),
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The settings of the table `src`, or the messages and hints of its errors.
    fn parse(src: &str) -> Result<Settings, Vec<(String, Option<String>)>> {
        let table = DeTable::parse(src).expect("valid TOML");
        let first_hint = |d: &Diag| d.hints().first().map(|h| h.to_string());
        let hints = |ds: Vec<Diag>| ds.iter().map(|d| (d.msg.clone(), first_hint(d))).collect();
        Settings::parse(table.get_ref(), "[settings]").map_err(hints)
    }

    #[test]
    fn parses_every_key() {
        let src = "report = \"json\"\nhbc = \"full\"\nstatic = \"bounds\"\nownership-repr = \"label\"\nmetadata = \"header\"\n\
                   cycle-checks = false\nerror-traces = false\ndiagnostics = \"plain\"\ncolor = \"never\"\nopt-level = 2\n\
                   debug-info = true\ncflags = [\"-march=native\"]\n";
        let s = parse(src).unwrap();
        assert_eq!(s.report, Some(ReportSetting::Json));
        assert_eq!(s.hbc, Some(HbcMode::Full));
        let categories = |names: &[CheckCategory]| names.iter().fold(CheckCategories::default(), |s, c| s.with(*c));
        assert_eq!(s.static_mode, Some((StaticMode::Checks, categories(&[CheckCategory::Bounds]))));
        assert_eq!(s.ownership_repr, Some(OwnershipRepr::Label));
        assert_eq!(s.metadata, Some(Metadata::Header));
        assert_eq!(s.cycle_checks, Some(false));
        assert_eq!(s.error_traces, Some(false));
        assert_eq!(s.diagnostics, Some(DiagStyle::Plain));
        assert_eq!(s.color, Some(ColorChoice::Never));
        assert_eq!(s.opt_level, Some(2));
        assert_eq!(s.debug_info, Some(true));
        assert_eq!(s.cflags, Some(vec!["-march=native".to_string()]));
        let none = CheckCategories::default();
        assert_eq!(parse("static = true").unwrap().static_mode, Some((StaticMode::Checks, none)));
        assert_eq!(parse("static = \"strict\"").unwrap().static_mode, Some((StaticMode::Strict, none)));
        let arith = categories(&[CheckCategory::Arith]);
        assert_eq!(parse("static = \"arith\"").unwrap().static_mode, Some((StaticMode::Checks, arith)));
        let both = categories(&[CheckCategory::Bounds, CheckCategory::Arith]);
        assert_eq!(parse("static = \"bounds,arith\"").unwrap().static_mode, Some((StaticMode::Checks, both)));
        // D-2026-12-17e: `all` and arrays of categories
        let all = Some((StaticMode::Checks, CheckCategories::all()));
        assert_eq!(parse("static = \"all\"").unwrap().static_mode, all);
        assert_eq!(parse("static = [\"stack\", \"bounds\", \"arith\"]").unwrap().static_mode, all);
        for (value, categories) in [
            ("true", none),
            ("\"on\"", none),
            ("\"bounds\"", categories(&[CheckCategory::Bounds])),
            ("[\"bounds\", \"arith\"]", categories(&[CheckCategory::Bounds, CheckCategory::Arith])),
            ("\"all\"", CheckCategories::all()),
        ] {
            let strict = parse(&format!("strict = {value}")).unwrap().strict_mode;
            assert_eq!(strict, Some((StaticMode::Strict, categories)), "{value}");
        }
        assert_eq!(parse("strict = false").unwrap().strict_mode, Some((StaticMode::Off, none)));
        assert!(parse("strict = \"strict\"").is_err());
        assert_eq!(parse("halts = \"all\"").unwrap().halts, Some(HaltsMode::All));
        assert_eq!(parse("halts = \"off\"").unwrap().halts, Some(HaltsMode::Off));
        assert!(parse("halts = \"strict\"").is_err());
        // D141, D157: `report = "all"` is the text report with the explicit locks and assumptions
        let all = parse("report = \"all\"").unwrap();
        assert_eq!(all.report, Some(ReportSetting::All));
        let mut job = oof::driver::Job::new("main.oof".into(), None);
        all.apply(&mut job);
        assert!(job.options.report_explicit && job.report == Some(report::Format::Text));
    }

    /// D-2026-12-22m: the summaries of builds compile without a report of the compiler.
    #[test]
    fn build_summaries_ask_the_compiler_for_no_report() {
        for (name, setting) in [("new", ReportSetting::New), ("summary", ReportSetting::Summary)] {
            let s = parse(&format!("report = \"{name}\"")).unwrap();
            assert_eq!(s.report, Some(setting));
            let mut job = Job::new("main.oof".into(), None);
            s.apply(&mut job);
            assert_eq!(job.report, None);
        }
        assert_eq!(ReportSetting::default_for("dev"), ReportSetting::New);
        assert_eq!(ReportSetting::default_for("release"), ReportSetting::Summary);
        assert_eq!(ReportSetting::default_for("profile"), ReportSetting::New);
        let errs = parse("report = \"nwe\"").unwrap_err();
        assert_eq!(errs[0].1.as_deref(), Some("did you mean `\"new\"`?"));
    }

    #[test]
    fn unknown_keys_suggest_similar_ones() {
        let errs = parse("hcb = \"full\"\nno-cycle-checks = true\nfoo = 1\n").unwrap_err();
        let all = format!("the settings are {}", one_of(key_names()));
        assert_eq!(errs[0], ("unknown key `hcb` in `[settings]`".into(), Some("did you mean `hbc`?".into())));
        let negated = Some("write `cycle-checks = false`".into());
        assert_eq!(errs[1], ("unknown key `no-cycle-checks` in `[settings]`".into(), negated));
        assert_eq!(errs[2], ("unknown key `foo` in `[settings]`".into(), Some(all)));
    }

    #[test]
    fn invalid_values_name_the_expected_ones() {
        let errs = parse("hbc = \"ful\"\nopt-level = 7\ncycle-checks = \"no\"\ncflags = [\"-g\", 1]\n").unwrap_err();
        let msgs: Vec<&str> = errs.iter().map(|(m, _)| m.as_str()).collect();
        assert_eq!(msgs, [
            "invalid value `\"ful\"` for `hbc`",
            "invalid value `7` for `opt-level`",
            "invalid value `\"no\"` for `cycle-checks`",
            "invalid flag in `cflags`",
        ]);
        assert_eq!(errs[0].1.as_deref(), Some("did you mean `\"full\"`?"));
    }

    /// `static` and `strict` add up like the flags: the strictest mode, and the categories of both.
    #[test]
    fn static_and_strict_add_up() {
        let requested = |src: &str| {
            let mut job = Job::new("main.oof".into(), None);
            parse(src).unwrap().apply(&mut job);
            (job.options.static_mode, job.options.static_categories)
        };
        let bounds = CheckCategories::default().with(CheckCategory::Bounds);
        assert_eq!(requested("strict = \"bounds\""), (StaticMode::Strict, bounds));
        assert_eq!(requested("strict = \"bounds\"\nstatic = true"), (StaticMode::Checks, bounds));
        assert_eq!(requested("strict = \"bounds\"\nstatic = \"off\""), (StaticMode::Strict, bounds));
    }

    #[test]
    fn invalid_static_categories_suggest_similar_ones() {
        let errs = parse("static = \"bonds,arith\"\n").unwrap_err();
        assert_eq!(errs[0].0, "invalid value `\"bonds,arith\"` for `static`");
        assert_eq!(errs[0].1.as_deref(), Some("did you mean `\"bounds\"`?"));
        let errs = parse("static = [\"stack\", 1]\n").unwrap_err();
        assert_eq!(errs[0].0, "invalid value of type array for `static`");
    }

    #[test]
    fn layers_override_the_keys_they_set() {
        let mut s = parse("hbc = \"full\"\ncflags = [\"-a\"]\n").unwrap();
        s.overlay(&parse("cflags = [\"-b\"]\nopt-level = 2\n").unwrap());
        assert_eq!(s.hbc, Some(HbcMode::Full));
        assert_eq!(s.cflags, Some(vec!["-b".to_string()]));
        assert_eq!(s.opt_level, Some(2));
    }

    #[test]
    fn settings_apply_to_a_job() {
        let mut job = Job::new("main.oof".into(), None);
        let src = "report = \"text\"\ncycle-checks = false\nopt-level = 2\ndebug-info = true\ncflags = [\"-x\"]\n\
                   arith-report = false\nstatic = \"arith\"\n";
        parse(src).unwrap().apply(&mut job);
        assert!(job.options.no_arith_report && job.options.static_categories.contains(CheckCategory::Arith));
        assert_eq!(job.report, Some(report::Format::Text));
        assert!(job.options.no_cycle_checks);
        assert!(!job.options.no_error_traces, "error traces stay on unless a layer turns them off");
        assert!(job.options.debug_info);
        assert_eq!(job.cflags, ["-O2", "-x"]);
    }
}
