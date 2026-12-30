//! Helper attributes of generators (D239, `docs/language-reference/src/items/annotations.md#helper-attributes`):
//! `attr(field) for Parser arg(?char short, [char] help)` declares `@arg(..)`, data for the generator of `Parser`,
//! written on a type declared `@impl(Parser)`, its fields, variants, methods and their parameters.
//!
//! A helper attribute is found through the traits that the item's type requests with `@impl(..)`, so a program
//! needs no import for it. The checker checks the declarations (`check_helper_decls`) and every use: the name, the
//! request of the trait, the kind of place and the arguments, constants of the declared types
//! (`check_helper_uses`). The checked uses are kept in [`Annotations::helper_uses`] for the generators.
//!
//! [`Annotations::helper_uses`]: crate::datastructures::types::annotations::Annotations::helper_uses

use std::collections::{BTreeSet, HashMap};

use super::Checker;
use crate::datastructures::attributes::{AttrTarget, attribute};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::annotations::{AttrValue, HelperAttr, HelperSite, HelperTarget, HelperUse};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::suggest::closest;

/// The parameter types a helper attribute may have, for messages.
const DATA_TYPES: &str =
    "integers, `u1`, `char`, `f32`, `f64`, text `[char]`, optionals `?T` and growable arrays `[T]` of these";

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
            let Some(tr) = self.resolve_trait(&decl.trait_, decl.trait_.span) else { continue };
            let name = &decl.name.name;
            if !self.annotations.generators.contains_key(&tr) {
                let trait_name = &self.program.def(tr).name;
                let d = self
                    .err(decl.trait_.span, format!("the trait `{trait_name}` has no generator"))
                    .note(format!("a helper attribute is data for the generator of its trait; nothing reads `@{name}`"))
                    .hint(format!("declare the generator: `@implements({trait_name}) Code derive(&Struct s) {{..}}`"));
                self.emit(d);
                continue;
            }
            if let Some(spec) = attribute(name) {
                let d = self
                    .err(decl.name.span, format!("`@{name}` is an attribute of the language"))
                    .note(format!("`@{name}` {}", spec.doc))
                    .hint("choose another name for the helper attribute");
                self.emit(d);
                continue;
            }
            if let Some(first) = seen.get(&(tr, name.clone())) {
                let trait_name = &self.program.def(tr).name;
                let d = self
                    .err(decl.name.span, format!("`@{name}` is declared twice for `{trait_name}`"))
                    .local_label(*first, "first declared here")
                    .hint("remove one of the declarations");
                self.emit(d);
                continue;
            }
            seen.insert((tr, name.clone()), decl.name.span);
            let params = self.helper_params(decl);
            let helper =
                HelperAttr { trait_: tr, name: name.clone(), targets, params, module, span: decl.name.span };
            self.annotations.helpers.push(helper);
        }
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
                .hint(format!("write e.g. `attr(field) for {} {}(..)`", super::path_str(&decl.trait_), decl.name.name));
            self.emit(d);
        }
        targets
    }

    /// The lowered parameters of a declaration, reporting repeated names and types that are no attribute data.
    fn helper_params(&mut self, decl: &ast::AttrDecl) -> Vec<(String, TyId)> {
        let mut params: Vec<(String, TyId)> = vec![];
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
            if !self.is_attr_data(ty, true) && ty != self.common.error {
                let found = self.ty_str(ty);
                let d = self
                    .err(p.ty.span, format!("a helper attribute cannot take a `{found}`"))
                    .note(format!("its arguments are constants written in the attribute: {DATA_TYPES}"))
                    .hint("take the value as text or a number");
                self.emit(d);
            }
            params.push((p.name.name.clone(), ty));
        }
        params
    }

    /// Whether `ty` is a type of attribute data (`DATA_TYPES`); `nested`: an optional or array may wrap it.
    fn is_attr_data(&self, ty: TyId, nested: bool) -> bool {
        match self.types.kind(ty) {
            TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char => true,
            TyKind::Buffer(e) if *e == self.common.char => true,
            TyKind::Optional(t) | TyKind::Buffer(t) => nested && self.is_attr_data(*t, false),
            _ => false,
        }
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
            declared.iter().copied().filter(|i| requested.contains(&self.annotations.helpers[*i].trait_)).collect();
        let helper = match matching.as_slice() {
            [] => return self.report_unrequested_helper(site, a, declared[0]),
            [one] => *one,
            [first, second, ..] => return self.report_ambiguous_helper(a, *first, *second),
        };
        let h = self.annotations.helpers[helper].clone();
        if !h.targets.contains(&site.target) {
            let allowed: Vec<&str> = h.targets.iter().map(|t| t.describe()).collect();
            let d = self
                .err(a.span, format!("`@{name}` cannot be written on {}", site.target.describe()))
                .label(h.module, h.span, format!("`@{name}` is declared for {} here", allowed.join(", ")))
                .note(format!("the generator of `{}` reads `@{name}` only there", self.program.def(h.trait_).name))
                .fix(self.removal(format!("remove `@{name}`"), a.span));
            self.emit(d);
            return;
        }
        if let Some(args) = self.helper_args(&h, a) {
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
            .filter(|h| requested.contains(&h.trait_) && h.targets.contains(&site.target))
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
        let h = &self.annotations.helpers[helper];
        let (name, trait_name) = (h.name.clone(), self.program.def(h.trait_).name.clone());
        let mut d = self
            .err(a.span, format!("`@{name}` needs `@impl({trait_name})`"))
            .label(h.module, h.span, format!("`@{name}` is data for the generator of `{trait_name}`"));
        d = match site.owner {
            Some(owner) => {
                let ty = self.program.def(owner);
                let (ty_name, ty_span, ty_module) = (ty.name.clone(), ty.span, ty.module);
                d.label(ty_module, ty_span, format!("`{ty_name}` does not request `{trait_name}`"))
                    .note(format!("`@{name}` only has a meaning where the generator of `{trait_name}` runs"))
                    .hint(format!("declare `{ty_name}` with `@impl({trait_name})`, or remove `@{name}`"))
            }
            None => d
                .note(format!("`@{name}` is written on the items of a type declared `@impl({trait_name})`"))
                .hint(format!("move the function into an `impl` of such a type, or remove `@{name}`")),
        };
        self.emit(d);
    }

    /// Two requested traits declare a helper attribute named like `a`.
    fn report_ambiguous_helper(&mut self, a: &ast::Attribute, first: usize, second: usize) {
        let (f, s) = (&self.annotations.helpers[first], &self.annotations.helpers[second]);
        let (tf, ts) = (self.program.def(f.trait_).name.clone(), self.program.def(s.trait_).name.clone());
        let d = self
            .err(a.span, format!("`@{}` is ambiguous", a.name.name))
            .label(f.module, f.span, format!("declared for `{tf}` here"))
            .label(s.module, s.span, format!("and for `{ts}` here"))
            .note("both traits are requested with `@impl(..)`, so either generator could read it")
            .hint("rename one of the helper attributes in its library");
        self.emit(d);
    }

    // --------------------------------------------------------------------------------------------
    // arguments
    // --------------------------------------------------------------------------------------------

    /// The values of the arguments of `a`, a use of `h`, in parameter order (`None` after a reported error). An
    /// argument is positional or named (`help = "text"`), the named ones after the positional ones.
    fn helper_args(&mut self, h: &HelperAttr, a: &ast::Attribute) -> Option<Vec<AttrValue>> {
        let mut values: Vec<Option<AttrValue>> = vec![None; h.params.len()];
        let mut ok = true;
        let mut named = false;
        for (i, arg) in a.args.iter().enumerate() {
            let (index, value) = match &arg.kind {
                ast::ExprKind::Assign { op: None, place, value } => {
                    named = true;
                    match self.named_param(h, place) {
                        Some(index) => (index, value.as_ref()),
                        None => {
                            ok = false;
                            continue;
                        }
                    }
                }
                _ if named => {
                    let d = self
                        .err(arg.span, "a positional argument after a named one")
                        .note("the positional arguments come first, in the order of the parameters")
                        .hint("name this argument too, `name = value`");
                    self.emit(d);
                    ok = false;
                    continue;
                }
                _ if i >= h.params.len() => {
                    let d = self
                        .err(arg.span, format!("`@{}` takes {} arguments", h.name, h.params.len()))
                        .label(h.module, h.span, "declared here")
                        .fix(self.removal("remove the argument", arg.span));
                    self.emit(d);
                    ok = false;
                    continue;
                }
                _ => (i, arg),
            };
            if values[index].is_some() {
                let d = self
                    .err(arg.span, format!("the parameter `{}` is given twice", h.params[index].0))
                    .hint("remove one of the arguments");
                self.emit(d);
                ok = false;
                continue;
            }
            match self.attr_value(value, h.params[index].1) {
                Some(v) => values[index] = Some(v),
                None => {
                    let (param, ty) = (&h.params[index].0, self.ty_str(h.params[index].1));
                    let d = self
                        .err(value.span, format!("`{param}` takes a `{ty}` constant"))
                        .label(h.module, h.span, format!("`@{}` is declared here", h.name))
                        .note("an argument of a helper attribute is a literal: a number, `true`, `'c'`, \"text\", \
                               `none`, `some(..)` or `[..]`")
                        .hint(format!("write a `{ty}` literal"));
                    self.emit(d);
                    ok = false;
                }
            }
        }
        let missing: Vec<&str> = (0..h.params.len())
            .filter(|i| values[*i].is_none() && !matches!(self.types.kind(h.params[*i].1), TyKind::Optional(_)))
            .map(|i| h.params[i].0.as_str())
            .collect();
        if ok && !missing.is_empty() {
            let list: Vec<String> = missing.iter().map(|m| format!("`{m}`")).collect();
            let d = self
                .err(a.span, format!("`@{}` needs {}", h.name, list.join(", ")))
                .label(h.module, h.span, format!("`@{}` is declared here", h.name))
                .note("only the optional parameters (`?T`) may be left out")
                .hint(format!("write e.g. `@{}({} = ..)`", h.name, missing[0]));
            self.emit(d);
            return None;
        }
        ok.then(|| values.into_iter().map(|v| v.unwrap_or(AttrValue::None)).collect())
    }

    /// The parameter `place` names in a named argument `place = value`.
    fn named_param(&mut self, h: &HelperAttr, place: &ast::Expr) -> Option<usize> {
        let name = match &place.kind {
            ast::ExprKind::Path { path, type_args } if path.segments.len() == 1 && type_args.is_empty() => {
                path.segments[0].name.as_str()
            }
            _ => {
                self.error_hint(place.span, "expected the name of a parameter", "write `name = value`");
                return None;
            }
        };
        let found = h.params.iter().position(|(p, _)| p == name);
        if found.is_none() {
            let params: Vec<String> = h.params.iter().map(|(p, _)| format!("`{p}`")).collect();
            let mut d = self
                .err(place.span, format!("`@{}` has no parameter `{name}`", h.name))
                .label(h.module, h.span, format!("`@{}` is declared here", h.name))
                .note(match params.is_empty() {
                    true => "it has no parameters".to_string(),
                    false => format!("its parameters are {}", params.join(", ")),
                });
            if let Some(near) = closest(name, h.params.iter().map(|(p, _)| p.as_str())) {
                d = d.hint(format!("did you mean `{near}`?"));
            }
            self.emit(d);
        }
        found
    }

    /// The constant `e` as a value of type `ty`, if it is one.
    fn attr_value(&self, e: &ast::Expr, ty: TyId) -> Option<AttrValue> {
        use ast::{ExprKind as E, Lit};
        let kind = self.types.kind(ty).clone();
        match (&e.kind, kind) {
            (E::Paren(inner), _) => self.attr_value(inner, ty),
            (E::None, TyKind::Optional(_)) => Some(AttrValue::None),
            (E::Some(inner), TyKind::Optional(t)) => Some(AttrValue::Some(Box::new(self.attr_value(inner, t)?))),
            (_, TyKind::Optional(t)) => Some(AttrValue::Some(Box::new(self.attr_value(e, t)?))),
            (E::Lit(Lit::Int { value, .. }), TyKind::Int(it)) => int_in(*value as i128, it.range()),
            (E::Unary { op: ast::UnOp::Neg, operand }, TyKind::Int(it)) => match &operand.kind {
                E::Lit(Lit::Int { value, .. }) => int_in(-(*value as i128), it.range()),
                _ => None,
            },
            (E::Lit(Lit::Float { value, .. }), TyKind::Float(_)) => Some(AttrValue::Float(*value)),
            (E::Lit(Lit::Int { value, .. }), TyKind::Float(_)) => Some(AttrValue::Float(*value as f64)),
            (E::Lit(Lit::Bool(b)), TyKind::Bool) => Some(AttrValue::Bool(*b)),
            (E::Lit(Lit::Char(c)), TyKind::Char) => Some(AttrValue::Char(*c)),
            (E::Lit(Lit::Str(bytes)), TyKind::Buffer(c)) if c == self.common.char => {
                Some(AttrValue::Text(String::from_utf8_lossy(bytes).into_owned()))
            }
            (E::List(elems), TyKind::Buffer(t)) => {
                elems.iter().map(|x| self.attr_value(x, t)).collect::<Option<Vec<_>>>().map(AttrValue::List)
            }
            _ => None,
        }
    }
}

/// `value` as an integer value, if it lies in `range`.
fn int_in(value: i128, (lo, hi): (i128, i128)) -> Option<AttrValue> {
    (lo..=hi).contains(&value).then_some(AttrValue::Int(value))
}

/// Whether `target` is a place of the language's attribute table that can hold helper attributes too (checked by
/// [`Checker::check_helper_uses`]).
pub(super) fn takes_helpers(target: Option<AttrTarget>) -> bool {
    matches!(target, Some(AttrTarget::Struct | AttrTarget::Enum | AttrTarget::Fn))
}
