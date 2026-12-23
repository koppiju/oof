//! The settings of the language server, given by the client: the `initializationOptions` of `initialize` and the
//! `oof` section of `workspace/didChangeConfiguration` (in VS Code the `oof.*` settings, compiler reference:
//! `docs/compiler-reference/src/editors.md`).

use std::time::Duration;

use serde_json::Value;

/// How long the server waits after an edit before it checks the program for its diagnostics, unless the client
/// gives `diagnostics.delay`.
const DEFAULT_DIAGNOSTICS_DELAY: Duration = Duration::from_millis(200);

/// The longest delay a client may set (longer ones are cut to it).
const MAX_DIAGNOSTICS_DELAY: Duration = Duration::from_secs(10);

/// Where the attributes inferred for a function that it does not declare are shown (`oof.inferredAttributes`).
///
/// A code lens is the default: attributes are written one per line above a function, and an inlay hint cannot
/// start a line of its own, so a hint before the return type crowds the signature once several attributes hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttributeDisplay {
    /// a code lens above the function; clicking an attribute writes it on a line of its own (`"codelens"`)
    CodeLens,
    /// an inlay hint before the return type (`"inlay"`)
    Inlay,
    /// only in the hover of the function (`"off"`)
    Off,
}

impl AttributeDisplay {
    /// The display named `name` in the settings, or `None` for an unknown name.
    fn parse(name: &str) -> Option<Self> {
        match name {
            "codelens" => Some(AttributeDisplay::CodeLens),
            "inlay" => Some(AttributeDisplay::Inlay),
            "off" => Some(AttributeDisplay::Off),
            _ => None,
        }
    }
}

/// The settings of the server; each has a default that applies until the client gives the setting.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Settings {
    /// whether variables declared without a type show their inferred type as an inlay hint before the name, and
    /// written generic types their inferred type arguments after the type (`oof.inlayHints.types.enabled`, on by
    /// default)
    pub type_hints: bool,
    /// whether the type hints include the variables whose initializer names their type (`p := Point(1, 2)`,
    /// `t := Instant::now()`; `oof.inlayHints.types.whenObvious`, off by default)
    pub obvious_type_hints: bool,
    /// whether the calls of `@implicit` constructors are shown as inlay hints around the converted value
    /// (`Celsius(` … `)`; `oof.inlayHints.implicitConversions`, off by default: the hover names the conversion)
    pub implicit_conversion_hints: bool,
    /// where the functions show the attributes inferred for them that they do not declare (`@pure`, `@nopanic`):
    /// as a code lens above the function, as an inlay hint before its return type, or not at all
    /// (`oof.inferredAttributes`: `"codelens"` by default, `"inlay"`, `"off"`)
    pub inferred_attributes: AttributeDisplay,
    /// how long the documents must stay unchanged after an edit before the program is checked for its diagnostics
    /// (`oof.diagnostics.delay` in milliseconds, 200 by default), so that a burst of keystrokes is checked once;
    /// requests do not wait for it
    pub diagnostics_delay: Duration,
}

impl Default for Settings {
    fn default() -> Self {
        Settings {
            type_hints: true,
            obvious_type_hints: false,
            implicit_conversion_hints: false,
            inferred_attributes: AttributeDisplay::CodeLens,
            diagnostics_delay: DEFAULT_DIAGNOSTICS_DELAY,
        }
    }
}

impl Settings {
    /// Takes over the settings that `options` gives (`{ "inlayHints": { "implicitConversions": true } }`); the
    /// others, and settings of the wrong type or with an unknown value, keep their values. The type hints are
    /// switched by `{ "types": { "enabled": b } }` (the form of the VS Code settings, where
    /// `oof.inlayHints.types.whenObvious` sits under `oof.inlayHints.types`) or by the shorter `{ "types": b }`. The
    /// delay of the diagnostics is `{ "diagnostics": { "delay": ms } }`, the display of the inferred attributes
    /// `{ "inferredAttributes": "inlay" }`.
    pub fn update(&mut self, options: &Value) {
        let flag = |pointer: &str| options.pointer(pointer).and_then(Value::as_bool);
        if let Some(on) = flag("/inlayHints/types").or_else(|| flag("/inlayHints/types/enabled")) {
            self.type_hints = on;
        }
        if let Some(on) = flag("/inlayHints/types/whenObvious") {
            self.obvious_type_hints = on;
        }
        if let Some(on) = flag("/inlayHints/implicitConversions") {
            self.implicit_conversion_hints = on;
        }
        let display = options.pointer("/inferredAttributes").and_then(Value::as_str);
        if let Some(display) = display.and_then(AttributeDisplay::parse) {
            self.inferred_attributes = display;
        }
        if let Some(ms) = options.pointer("/diagnostics/delay").and_then(Value::as_u64) {
            self.diagnostics_delay = Duration::from_millis(ms).min(MAX_DIAGNOSTICS_DELAY);
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn settings_take_over_what_the_options_give() {
        let mut settings = Settings::default();
        assert!(!settings.implicit_conversion_hints, "off by default");
        settings.update(&json!({ "inlayHints": { "implicitConversions": true } }));
        assert!(settings.implicit_conversion_hints);
        settings.update(&json!({ "server": { "path": "oofc" } }));
        assert!(settings.implicit_conversion_hints, "not mentioned: unchanged");
        settings.update(&json!({ "inlayHints": { "implicitConversions": "no" } }));
        assert!(settings.implicit_conversion_hints, "wrong type: unchanged");
        settings.update(&json!({ "inlayHints": { "implicitConversions": false } }));
        assert!(!settings.implicit_conversion_hints);
    }

    #[test]
    fn type_hints_are_on_until_switched_off() {
        let mut settings = Settings::default();
        assert!(settings.type_hints, "on by default");
        settings.update(&json!({ "inlayHints": { "implicitConversions": true } }));
        assert!(settings.type_hints, "not mentioned: unchanged");
        settings.update(&json!({ "inlayHints": { "types": false } }));
        assert!(!settings.type_hints);
        assert!(settings.implicit_conversion_hints, "the other setting keeps its value");
    }

    #[test]
    fn type_hint_settings_take_both_forms() {
        let mut settings = Settings::default();
        assert!(!settings.obvious_type_hints, "off by default");
        settings.update(&json!({ "inlayHints": { "types": { "enabled": false, "whenObvious": true } } }));
        assert!(!settings.type_hints);
        assert!(settings.obvious_type_hints);
        settings.update(&json!({ "inlayHints": { "types": true } }));
        assert!(settings.type_hints, "the short form");
        assert!(settings.obvious_type_hints, "not mentioned: unchanged");
    }

    #[test]
    fn inferred_attributes_show_as_code_lenses_unless_set_otherwise() {
        let mut settings = Settings::default();
        assert_eq!(settings.inferred_attributes, AttributeDisplay::CodeLens, "the default");
        settings.update(&json!({ "inferredAttributes": "inlay" }));
        assert_eq!(settings.inferred_attributes, AttributeDisplay::Inlay);
        settings.update(&json!({ "inferredAttributes": "sideways" }));
        assert_eq!(settings.inferred_attributes, AttributeDisplay::Inlay, "unknown: unchanged");
        settings.update(&json!({ "inferredAttributes": "off" }));
        assert_eq!(settings.inferred_attributes, AttributeDisplay::Off);
        settings.update(&json!({ "inlayHints": { "types": true } }));
        assert_eq!(settings.inferred_attributes, AttributeDisplay::Off, "not mentioned: unchanged");
    }

    #[test]
    fn the_diagnostics_delay_is_given_in_milliseconds() {
        let mut settings = Settings::default();
        assert_eq!(settings.diagnostics_delay, DEFAULT_DIAGNOSTICS_DELAY);
        settings.update(&json!({ "diagnostics": { "delay": 0 } }));
        assert_eq!(settings.diagnostics_delay, Duration::ZERO);
        settings.update(&json!({ "diagnostics": { "delay": "soon" } }));
        assert_eq!(settings.diagnostics_delay, Duration::ZERO, "wrong type: unchanged");
        settings.update(&json!({ "diagnostics": { "delay": 3_600_000 } }));
        assert_eq!(settings.diagnostics_delay, MAX_DIAGNOSTICS_DELAY, "cut to the longest delay");
    }
}
