//! The errors of `use dep.<name>` paths that name no dependency of the package using them (D237): each package (the
//! program included) uses only the packages it declares itself, so that its dependencies are written down in one
//! place, its `poof.toml`. The libraries of the former layer `estd` are such dependencies now.

use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::ir::ast;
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

/// The repository that holds the libraries of the former layer `estd`.
const ESTD_REPOSITORY: &str = "git@github.com:koppiju/oof-cc-estd.git";

/// The error of a path `estd.<library>…` (`segments`) in `module`, if it is one: the extended standard library
/// left the compiler and is a repository of dependencies now (D237).
pub(super) fn moved_estd(segments: &[ast::Ident], module: ModuleId) -> Option<Diag> {
    let root = segments.first().filter(|s| s.name == "estd")?;
    let library = segments.get(1).map_or("<library>", |s| s.name.as_str());
    let rest: Vec<&str> = segments.iter().skip(1).map(|s| s.name.as_str()).collect();
    let span = root.span.to(segments.last().map_or(root.span, |s| s.span));
    let d = Diag::error(module, span, "estd moved to its own repository")
        .label(module, span, "no longer shipped with the compiler")
        .note(format!("the libraries of the extended standard library are dependencies now, in {ESTD_REPOSITORY}"))
        .hint(format!("add it with `poof add {ESTD_REPOSITORY}//{library}`, then write `use dep.{}`", rest.join(".")));
    Some(d)
}
