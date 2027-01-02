//! Helper attributes of generators (D239, `docs/language-reference/src/items/annotations.md#helper-attributes`):
//! `attr(field) for Parser arg(?char short, [char] help)` declares `@arg(..)`, data for the generator of `Parser`,
//! written on a type declared `@impl(Parser)`, its fields, variants, methods and their parameters. A declaration may
//! name several traits (`for Serialize, Deserialize`), whose generators all read the attribute.
//!
//! A helper attribute is found through the traits that the item's type requests with `@impl(..)`, so a program
//! needs no import for it. The checker checks the declarations (`check_helper_decls`) and every use: the name, the
//! request of the trait, the kind of place and the arguments, constants of the declared types
//! (`check_helper_uses`; the arguments in `attr_args.rs`). The checked uses are kept in [`Annotations::helper_uses`] for the generators.
//!
//! [`Annotations::helper_uses`]: crate::datastructures::types::annotations::Annotations::helper_uses

use std::collections::{BTreeSet, HashMap};

use super::Checker;
use super::attr_args::{DataTaker, TakerKind};
use crate::datastructures::attributes::{AttrTarget, attribute};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::attr_args::attribute_args;
use crate::datastructures::span::Span;
use crate::datastructures::types::annotations::{DataParam, HelperAttr, HelperSite, HelperTarget, HelperUse};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::suggest::closest;

/// A place with attributes, as the checker visits it.
struct Site<'a> {
    site: HelperSite,
    target: HelperTarget,
    module: ModuleId,
    /// the struct or enum whose requests make helper attributes available (`None`: a free function)
    owner: Option<DefId>,
    attrs: &'a [ast::Attribute],
}

impl<'p> Checker<'p> {
    /// The names of all helper attributes the program declares, found before any item is checked, so that the
    /// attribute checks of items leave them to [`Self::check_helper_uses`].
    pub(super) fn collect_helper_names(&mut self) {
        let program = self.program;
        let decls = program.modules.iter().flat_map(|m| &m.ast.items).filter_map(|i| match &i.kind {
            ast::ItemKind::Attr(a) => Some(a.name.name.clone()),
            _ => None,
        });
        self.helper_names = decls.collect();
    }

    /// Checks the declarations of helper attributes and records them in [`Self::annotations`]. Runs once the
    /// generators are known.
    pub(super) fn check_helper_decls(&mut self) {
        let decls = std::mem::take(&mut self.helper_decls);
        let mut seen: HashMap<(DefId, String), Span> = HashMap::new();
        for (module, decl) in decls {
            self.enter_module(module);
            let targets = self.helper_targets(decl);
            let traits = self.helper_traits(decl);
            if traits.is_empty() {
                continue;
            }
            let name = &decl.name.name;
            if let Some(spec) = attribute(name) {
                let d = self
                    .err(decl.name.span, format!("`@{name}` is an attribute of the language"))
                    .note(format!("`@{name}` {}", spec.doc))
                    .hint("choose another name for the helper attribute");
                self.emit(d);
                continue;
            }
            if let Some((tr, first)) = traits.iter().find_map(|t| Some((*t, *seen.get(&(*t, name.clone()))?))) {
                let trait_name = &self.program.def(tr).name;
                let d = self
                    .err(decl.name.span, format!("`@{name}` is declared twice for `{trait_name}`"))
                    .local_label(first, "first declared here")
                    .hint("remove one of the declarations");
                self.emit(d);
                continue;
            }
            seen.extend(traits.iter().map(|t| ((*t, name.clone()), decl.name.span)));
            let params = self.helper_params(decl);
            let helper = HelperAttr { traits, name: name.clone(), targets, params, module, span: decl.name.span };
            self.annotations.helpers.push(helper);
        }
    }

    /// The traits of a declaration, reporting repeated ones and those without a generator.
    fn helper_traits(&mut self, decl: &ast::AttrDecl) -> Vec<DefId> {
        let mut traits = vec![];
        for path in &decl.traits {
            let Some(tr) = self.resolve_trait(path, path.span) else { continue };
            let (name, trait_name) = (&decl.name.name, &self.program.def(tr).name);
            if traits.contains(&tr) {
                let d = self.err(path.span, format!("the trait `{trait_name}` is listed twice"));
                let d = d.fix(self.removal(format!("remove `{trait_name}`"), path.span));
                self.emit(d);
            } else if self.annotations.generators.contains_key(&tr) {
                traits.push(tr);
            } else {
                let d = self
                    .err(path.span, format!("the trait `{trait_name}` has no generator"))
                    .note(format!("a helper attribute is data for the generator of its trait; nothing reads `@{name}`"))
                    .hint(format!("declare the generator: `@implements({trait_name}) Code derive(&Struct s) {{..}}`"));
                self.emit(d);
            }
        }
        traits
    }

    /// The targets of a declaration, reporting unknown and repeated ones.
    fn helper_targets(&mut self, decl: &ast::AttrDecl) -> Vec<HelperTarget> {
        let mut targets = vec![];
        let keywords = HelperTarget::ALL.map(|t| format!("`{}`", t.keyword())).join(", ");
        for t in &decl.targets {
            match HelperTarget::from_keyword(&t.name) {
                Some(target) if targets.contains(&target) => {
                    let d = self.err(t.span, format!("the target `{}` is listed twice", t.name));
                    let d = d.fix(self.removal(format!("remove `{}`", t.name), t.span));
                    self.emit(d);
                }
                Some(target) => targets.push(target),
                None => {
                    let mut d = self
                        .err(t.span, format!("unknown target `{}`", t.name))
                        .note(format!("a helper attribute may be written on {keywords}"));
                    if let Some(near) = closest(&t.name, HelperTarget::ALL.iter().map(|t| t.keyword())) {
                        d = d.hint(format!("did you mean `{near}`?"));
                    }
                    self.emit(d);
                }
            }
        }
        if decl.targets.is_empty() {
            let d = self
                .err(decl.name.span, format!("`@{}` can be written nowhere", decl.name.name))
                .note(format!("the list after `attr` names where it may be written: {keywords}"))
                .hint(format!("write e.g. `attr(field) for {} {}(..)`", super::path_str(&decl.traits[0]), decl.name.name));
            self.emit(d);
        }
        targets
    }

    /// The lowered parameters of a declaration, reporting repeated names, types that are no attribute data and default
    /// values that are no constants of the type.
    fn helper_params(&mut self, decl: &ast::AttrDecl) -> Vec<DataParam> {
        let mut params: Vec<DataParam> = vec![];
        let mut spans: HashMap<&str, Span> = HashMap::new();
        for p in &decl.params {
            let ty = self.lower_ty(&p.ty);
            if let Some(first) = spans.get(p.name.name.as_str()) {
                let d = self
                    .err(p.name.span, format!("the parameter `{}` is declared twice", p.name.name))
                    .local_label(*first, "first declared here")
                    .hint("rename one of the parameters");
                self.emit(d);
                continue;
            }
            spans.insert(&p.name.name, p.name.span);
            params.push(self.data_param(&p.name.name, (ty, p.ty.span), p.default.as_deref(), TakerKind::Helper));
        }
        params
    }

    // --------------------------------------------------------------------------------------------
    // uses
    // --------------------------------------------------------------------------------------------

    /// Checks every attribute that names a helper attribute, and every attribute of a field, variant or parameter
    /// (only helper attributes may be written there). Runs after [`Self::check_helper_decls`].
    pub(super) fn check_helper_uses(&mut self) {
        let mut sites: Vec<Site<'p>> = vec![];
        for (&def, &(module, item, s)) in &self.struct_items {
            let site = HelperSite::Def(def);
            sites.push(Site { site, target: HelperTarget::Struct, module, owner: Some(def), attrs: &item.attrs });
            for f in &s.fields {
                self.push_member_site(&mut sites, module, def, f.id, HelperTarget::Field, &f.attrs);
            }
        }
        for (&def, &(module, item, e)) in &self.enum_items {
            let site = HelperSite::Def(def);
            sites.push(Site { site, target: HelperTarget::Enum, module, owner: Some(def), attrs: &item.attrs });
            for v in &e.variants {
                self.push_member_site(&mut sites, module, def, v.id, HelperTarget::Variant, &v.attrs);
                self.push_payload_sites(&mut sites, module, def, v);
            }
        }
        for (&def, info) in &self.fn_items {
            let inherent = info.trait_decl.is_none() && info.trait_impl.is_none();
            let owner = info.self_def.filter(|_| inherent);
            let module = info.module;
            let site = HelperSite::Def(def);
            sites.push(Site { site, target: HelperTarget::Fn, module, owner, attrs: &info.item.attrs });
            for (i, p) in info.f.sig.params.iter().enumerate() {
                let site = HelperSite::Param(def, i);
                sites.push(Site { site, target: HelperTarget::Param, module, owner, attrs: &p.attrs });
            }
        }
        for site in &sites {
            self.check_site(site);
        }
    }

    /// The site of the field or variant `node` of the type `owner`.
    fn push_member_site(
        &self,
        sites: &mut Vec<Site<'p>>,
        module: ModuleId,
        owner: DefId,
        node: ast::NodeId,
        target: HelperTarget,
        attrs: &'p [ast::Attribute],
    ) {
        if attrs.is_empty() {
            return;
        }
        if let Some(def) = self.def_of(module, node) {
            sites.push(Site { site: HelperSite::Def(def), target, module, owner: Some(owner), attrs });
        }
    }

    /// The sites of the values of the variant `v` of the enum `owner`: they are fields, as in a struct.
    fn push_payload_sites(&self, sites: &mut Vec<Site<'p>>, module: ModuleId, owner: DefId, v: &'p ast::Variant) {
        let attrs: Vec<&'p [ast::Attribute]> = match &v.kind {
            ast::VariantKind::Unit { .. } => return,
            ast::VariantKind::Tuple(values) => values.iter().map(|x| x.attrs.as_slice()).collect(),
            ast::VariantKind::Record(fields) => fields.iter().map(|f| f.attrs.as_slice()).collect(),
        };
        let Some(variant) = self.def_of(module, v.id) else { return };
        for (i, attrs) in attrs.into_iter().enumerate().filter(|(_, attrs)| !attrs.is_empty()) {
            let site = HelperSite::Payload(variant, i);
            sites.push(Site { site, target: HelperTarget::Field, module, owner: Some(owner), attrs });
        }
    }

    /// The attributes of one site: on structs, enums and functions only the helper attributes (the checks of the
    /// attribute table cover the others), on fields, variants and parameters all.
    fn check_site(&mut self, site: &Site) {
        let members = matches!(site.target, HelperTarget::Field | HelperTarget::Variant | HelperTarget::Param);
        let mut used: HashMap<&str, Span> = HashMap::new();
        for a in site.attrs {
            let name = a.name.name.as_str();
            if attribute(name).is_some() && !members {
                continue;
            }
            if !members && !self.helper_names.contains(name) {
                continue;
            }
            self.enter_module(site.module);
            if let Some(first) = used.get(name) {
                let d = self
                    .err(a.span, format!("`@{name}` is written twice here"))
                    .local_label(*first, "first written here")
                    .fix(self.removal(format!("remove the second `@{name}`"), a.span));
                self.emit(d);
                continue;
            }
            used.insert(name, a.span);
            self.check_helper_use(site, a);
        }
    }

    /// One attribute `a` at `site` that is no attribute of the language there.
    fn check_helper_use(&mut self, site: &Site, a: &ast::Attribute) {
        let name = a.name.name.as_str();
        if let Some(spec) = attribute(name) {
            let d = self
                .err(a.span, format!("`@{name}` cannot be written on {}", site.target.describe()))
                .note(format!("`@{name}` applies to {}: {}", spec.targets_text(), spec.doc))
                .note(format!("only the helper attributes of generators can be written on {}", site.target.describe()))
                .fix(self.removal(format!("remove `@{name}`"), a.span));
            self.emit(d);
            return;
        }
        let requested: BTreeSet<DefId> = match site.owner {
            Some(owner) => self.annotations.requests.keys().filter(|(t, _)| *t == owner).map(|(_, tr)| *tr).collect(),
            None => BTreeSet::new(),
        };
        let declared: Vec<usize> =
            (0..self.annotations.helpers.len()).filter(|i| self.annotations.helpers[*i].name == name).collect();
        if declared.is_empty() {
            self.report_unknown_helper(site, a, &requested);
            return;
        }
        let matching: Vec<usize> =
            declared.iter().copied().filter(|i| self.annotations.helpers[*i].is_for(&requested)).collect();
        let helper = match matching.as_slice() {
            [] => return self.report_unrequested_helper(site, a, declared[0]),
            [one] => *one,
            [first, second, ..] => return self.report_ambiguous_helper(a, *first, *second, &requested),
        };
        let h = self.annotations.helpers[helper].clone();
        if !h.targets.contains(&site.target) {
            let allowed: Vec<&str> = h.targets.iter().map(|t| t.describe()).collect();
            let d = self
                .err(a.span, format!("`@{name}` cannot be written on {}", site.target.describe()))
                .label(h.module, h.span, format!("`@{name}` is declared for {} here", allowed.join(", ")))
                .note(format!("{} `@{name}` only there", self.readers_of(&h)))
                .fix(self.removal(format!("remove `@{name}`"), a.span));
            self.emit(d);
            return;
        }
        let taker = DataTaker {
            kind: TakerKind::Helper,
            name: format!("@{name}"),
            params: &h.params,
            module: h.module,
            span: h.span,
        };
        if let Some(args) = self.data_args(&taker, &attribute_args(a), a.span) {
            let span = a.span;
            let used = HelperUse { helper, site: site.site, module: site.module, span, args };
            self.annotations.helper_uses.push(used);
        }
    }

    /// `a` names no attribute: neither one of the language nor a declared helper attribute.
    fn report_unknown_helper(&mut self, site: &Site, a: &ast::Attribute, requested: &BTreeSet<DefId>) {
        let name = a.name.name.as_str();
        let available: Vec<&str> = self
            .annotations
            .helpers
            .iter()
            .filter(|h| h.is_for(requested) && h.targets.contains(&site.target))
            .map(|h| h.name.as_str())
            .collect();
        let mut d = self.err(a.span, format!("unknown attribute `@{name}`"));
        if let Some(near) = closest(name, available.iter().copied()) {
            d = d.hint(format!("did you mean `@{near}`?"));
        }
        let what = site.target.describe();
        d = match available.is_empty() {
            true => d.note(format!(
                "{what} take only the helper attributes of the generators their type requests with `@impl(..)`"
            )),
            false => {
                let list: Vec<String> = available.iter().map(|n| format!("`@{n}`")).collect();
                d.note(format!("the helper attributes available here are {}", list.join(", ")))
            }
        };
        let d = d.fix(self.removal(format!("remove `@{name}`"), a.span));
        self.emit(d);
    }

    /// `a` names the helper attribute `helper`, but the type of the site does not request its trait.
    fn report_unrequested_helper(&mut self, site: &Site, a: &ast::Attribute, helper: usize) {
        let h = self.annotations.helpers[helper].clone();
        let name = &h.name;
        let wanted = |sep: &str, form: &dyn Fn(&str) -> String| {
            h.traits.iter().map(|t| form(&self.program.def(*t).name)).collect::<Vec<_>>().join(sep)
        };
        let (impls, traits) = (wanted(" or ", &|t| format!("`@impl({t})`")), wanted(" or ", &|t| format!("`{t}`")));
        let mut d = self
            .err(a.span, format!("`@{name}` needs {impls}"))
            .label(h.module, h.span, format!("`@{name}` is data for the generator of {traits}"));
        d = match site.owner {
            Some(owner) => {
                let ty = self.program.def(owner);
                let (ty_name, ty_span, ty_module) = (ty.name.clone(), ty.span, ty.module);
                d.label(ty_module, ty_span, format!("`{ty_name}` does not request {traits}"))
                    .note(format!("`@{name}` only has a meaning where the generator of {traits} runs"))
                    .hint(format!("declare `{ty_name}` with {impls}, or remove `@{name}`"))
            }
            None => d
                .note(format!("`@{name}` is written on the items of a type declared {impls}"))
                .hint(format!("move the function into an `impl` of such a type, or remove `@{name}`")),
        };
        self.emit(d);
    }

    /// "the generator of `A` reads" or "the generators of `A` and `B` read", for the traits of `h`.
    fn readers_of(&self, h: &HelperAttr) -> String {
        let names: Vec<String> = h.traits.iter().map(|t| format!("`{}`", self.program.def(*t).name)).collect();
        match names.as_slice() {
            [one] => format!("the generator of {one} reads"),
            _ => format!("the generators of {} read", names.join(" and ")),
        }
    }

    /// Two declarations of helper attributes named like `a` are for requested traits.
    fn report_ambiguous_helper(&mut self, a: &ast::Attribute, first: usize, second: usize, requested: &BTreeSet<DefId>) {
        let (f, s) = (&self.annotations.helpers[first], &self.annotations.helpers[second]);
        let trait_name = |h: &HelperAttr| {
            let tr = h.traits.iter().find(|t| requested.contains(t)).expect("a requested trait");
            self.program.def(*tr).name.clone()
        };
        let (tf, ts) = (trait_name(f), trait_name(s));
        let d = self
            .err(a.span, format!("`@{}` is ambiguous", a.name.name))
            .label(f.module, f.span, format!("declared for `{tf}` here"))
            .label(s.module, s.span, format!("and for `{ts}` here"))
            .note("both traits are requested with `@impl(..)`, so either generator could read it")
            .hint(format!(
                "declare it once for both in the library, `attr(..) for {tf}, {ts} {}(..)`, or rename one of them",
                a.name.name
            ));
        self.emit(d);
    }
}

/// Whether `target` is a place of the language's attribute table that can hold helper attributes too (checked by
/// [`Checker::check_helper_uses`]).
pub(super) fn takes_helpers(target: Option<AttrTarget>) -> bool {
    matches!(target, Some(AttrTarget::Struct | AttrTarget::Enum | AttrTarget::Fn))
}
