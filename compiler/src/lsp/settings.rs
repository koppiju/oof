//! The settings of the language server, given by the client: the `initializationOptions` of `initialize` and the
//! `oof` section of `workspace/didChangeConfiguration` (in VS Code the `oof.*` settings, compiler reference:
//! `docs/compiler-reference/src/editors.md`).

use serde_json::Value;

/// The settings of the server; each has a default that applies until the client gives the setting.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Settings {
    /// whether variables declared without a type show their inferred type as an inlay hint before the name, and
    /// written generic types their inferred type arguments after the type (`oof.inlayHints.types`, on by default)
    pub type_hints: bool,
    /// whether the calls of `@implicit` constructors are shown as inlay hints around the converted value
    /// (`Celsius(` … `)`; `oof.inlayHints.implicitConversions`, off by default: the hover names the conversion)
    pub implicit_conversion_hints: bool,
}

impl Default for Settings {
    fn default() -> Self {
        Settings { type_hints: true, implicit_conversion_hints: false }
    }
}

impl Settings {
    /// Takes over the settings that `options` gives (`{ "inlayHints": { "implicitConversions": true } }`); the
    /// others, and settings of the wrong type, keep their values.
    pub fn update(&mut self, options: &Value) {
        let flag = |pointer: &str| options.pointer(pointer).and_then(Value::as_bool);
        if let Some(on) = flag("/inlayHints/types") {
            self.type_hints = on;
        }
        if let Some(on) = flag("/inlayHints/implicitConversions") {
            self.implicit_conversion_hints = on;
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::Settings;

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
}
