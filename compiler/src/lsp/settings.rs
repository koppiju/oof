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
    /// whether the functions show the attributes inferred for them that they do not declare (`@pure @nopanic`) as
    /// an inlay hint before their return type (`oof.inlayHints.inferredAttributes`, on by default)
    pub attribute_hints: bool,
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
            attribute_hints: true,
            diagnostics_delay: DEFAULT_DIAGNOSTICS_DELAY,
        }
    }
}

impl Settings {
    /// Takes over the settings that `options` gives (`{ "inlayHints": { "implicitConversions": true } }`); the
    /// others, and settings of the wrong type, keep their values. The type hints are switched by
    /// `{ "types": { "enabled": b } }` (the form of the VS Code settings, where `oof.inlayHints.types.whenObvious`
    /// sits under `oof.inlayHints.types`) or by the shorter `{ "types": b }`. The delay of the diagnostics is
    /// `{ "diagnostics": { "delay": ms } }`.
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
        if let Some(on) = flag("/inlayHints/inferredAttributes") {
            self.attribute_hints = on;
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
    fn attribute_hints_are_on_until_switched_off() {
        let mut settings = Settings::default();
        assert!(settings.attribute_hints, "on by default");
        settings.update(&json!({ "inlayHints": { "inferredAttributes": false } }));
        assert!(!settings.attribute_hints);
        settings.update(&json!({ "inlayHints": { "types": true } }));
        assert!(!settings.attribute_hints, "not mentioned: unchanged");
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
