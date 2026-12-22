//! The settings of the language server, given by the client: the `initializationOptions` of `initialize` and the
//! `oof` section of `workspace/didChangeConfiguration` (in VS Code the `oof.*` settings, compiler reference:
//! `docs/compiler-reference/src/editors.md`).

use serde_json::Value;

/// The settings of the server; each has a default that applies until the client gives the setting.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Settings {
    /// whether the calls of `@implicit` constructors are shown as inlay hints around the converted value
    /// (`Celsius(` … `)`; `oof.inlayHints.implicitConversions`, off by default: the hover names the conversion)
    pub implicit_conversion_hints: bool,
}

impl Settings {
    /// Takes over the settings that `options` gives (`{ "inlayHints": { "implicitConversions": true } }`); the
    /// others, and settings of the wrong type, keep their values.
    pub fn update(&mut self, options: &Value) {
        if let Some(on) = options.pointer("/inlayHints/implicitConversions").and_then(Value::as_bool) {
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
}
