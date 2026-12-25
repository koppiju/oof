//! The errors of `use dep.<name>` paths that name no dependency of the package using them (D237): each package (the
//! program included) uses only the packages it declares itself, so that its dependencies are written down in one
//! place, its `poof.toml`.

use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::utils::diag::Diag;
use crate::utils::suggest::closest;

/// The error of the path `dep.<name>` (`name` at `span`) in `module` of the package `user` (`None`: of the
/// program), if `user` does not declare the dependency `name`.
pub(super) fn undeclared(
    deps: &Dependencies,
    user: Option<&str>,
    name: &str,
    module: ModuleId,
    span: Span,
) -> Option<Diag> {
    if deps.declares(user, name) {
        return None;
    }
    let who = match user {
        Some(user) => format!("the package '{user}'"),
        None => "the program".to_string(),
    };
    let declare = match user {
        Some(user) => format!("add '{name}' to the [dependencies] of the poof.toml of '{user}'"),
        None => format!("add it with `poof add <git url>//<dir> --as {name}` (or pass `--dep {name}=<dir>` to oofc)"),
    };
    let users = deps.users_of(name);
    let d = if deps.package(name).is_some() {
        let owners: Vec<String> =
            users.iter().map(|u| u.map_or("the program".to_string(), |u| format!("'{u}'"))).collect();
        Diag::error(module, span, format!("'{name}' is not a dependency of {who}"))
            .label(module, span, format!("{who} does not declare '{name}'"))
            .note(format!(
                "'{name}' is a dependency of {}, but each package uses only the dependencies it declares itself",
                owners.join(", ")
            ))
            .hint(declare)
    } else {
        let d = Diag::error(module, span, format!("there is no dependency '{name}'"))
            .label(module, span, "not a dependency")
            .note("'dep.<name>' names a library declared in the [dependencies] of poof.toml (poof passes them to the compiler), or given to oofc with `--dep <name>=<dir>`");
        match closest(name, deps.declared_by(user)) {
            Some(similar) => d.hint(format!("did you mean '{similar}'?")),
            None => d.hint(declare),
        }
    };
    Some(d)
}
