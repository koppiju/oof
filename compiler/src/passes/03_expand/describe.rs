//! The description a generator receives (`std.meta::Struct`, `Enum` or `Item`), written as an oof expression that
//! the function the expansion adds passes to the generator. It is built from the syntax tree of the requesting type
//! as the user wrote it: names, types, default values and conditions are the user's text (`meta::source`), doc comments their lines,
//! and the helper attributes of the generator's trait carry their constant arguments (`Value`s), one per parameter of the
//! attribute's declaration.
//!
//! Every location a generator may report an error at (the type, a field, a variant) gets a number, `Span(n)`, and
//! the description keeps the locations by number.

use std::fmt::Write as _;

use super::data_types::{DataType, TypeAt};
use super::requests::{Generator, Helper, Request};
use crate::datastructures::ir::ast::{self, ExprKind, ItemKind, Lit, TypeKind, UnOp};
use crate::datastructures::ir::attr_args::{WrittenArg, attribute_args};
use crate::datastructures::span::Span;
use crate::datastructures::types::display::with_type_args;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::doc_comments::doc_comment;

/// The description of a requesting type: the expression, the functions it calls, and the locations its `Span(n)` values
/// stand for.
#[derive(Debug, Clone)]
pub(super) struct Description {
    pub(super) functions: String,
    pub(super) text: String,
    pub(super) spans: Vec<Span>,
}

/// The description of the type of `request` for `generator`; `helpers` are the helper attributes of the program, and the
/// names of the functions that the description calls start with `prefix`.
pub(super) fn describe(
    program: &Program,
    request: &Request,
    helpers: &[Helper],
    generator: &Generator,
    prefix: &str,
) -> Description {
    let takes_item = generator.takes_item;
    let helpers = helpers.iter().filter(|h| h.trait_ == generator.trait_).copied().collect();
    let mut w = Writer { program, source: &program.module(request.module).source, helpers, spans: Vec::new(), prefix, functions: Vec::new() };
    let text = match &request.item.kind {
        ItemKind::Struct(s) => {
            let fields = w.fields(&s.fields);
            let described = w.type_parts(&s.name, &s.generics, request.item);
            let text = format!("Struct({}, {fields}, {})", described.head, described.tail);
            if takes_item { format!("Item::StructItem({text})") } else { text }
        }
        ItemKind::Enum(e) => {
            let variants: Vec<String> = e.variants.iter().map(|v| w.variant(v)).collect();
            let variants = w.long_list("Variant", &variants);
            let described = w.type_parts(&e.name, &e.generics, request.item);
            let text = format!("Enum({}, {variants}, {})", described.head, described.tail);
            if takes_item { format!("Item::EnumItem({text})") } else { text }
        }
        _ => unreachable!("requests come from structs and enums"),
    };
    Description { functions: w.functions.concat(), text, spans: w.spans }
}

/// The parts of the description of a struct or enum around its fields or variants.
struct TypeParts {
    /// `name, ty, generics`
    head: String,
    /// `attrs, span, doc`
    tail: String,
}

/// Writes descriptions, numbering the locations.
struct Writer<'a> {
    program: &'a Program,
    /// the text of the request's module
    source: &'a str,
    /// the helper attributes of the generator's trait
    helpers: Vec<Helper<'a>>,
    spans: Vec<Span>,
    prefix: &'a str,
    /// the functions that build the long lists
    functions: Vec<String>,
}

impl Writer<'_> {
    /// The list of `items`, of element type `elem`: the call of a function that adds the last item to the list that another
    /// function builds of those before it. All items in one expression would make one large function, and the analyses
    /// take much more time for one of those than for many small ones.
    fn long_list(&mut self, elem: &str, items: &[String]) -> String {
        let Some((first, others)) = items.split_first() else { return list(elem, items) };
        let mut all = list(elem, std::slice::from_ref(first));
        for item in others {
            let name = format!("{}_{}", self.prefix, self.functions.len());
            self.functions.push(format!("\n[{elem}] {name}() {{ mut [{elem}] all = {all}; all.push({item}); all }}"));
            all = format!("{name}()");
        }
        all
    }

    /// The number of the location `span`, as a `Span(n)` value.
    fn span(&mut self, span: Span) -> String {
        self.spans.push(span);
        format!("Span({})", self.spans.len() - 1)
    }

    /// The text of `span` in the user's source.
    fn text(&self, span: Span) -> &str {
        &self.source[span.lo..span.hi]
    }

    /// The type `ty` of a field as the user wrote it. A type that the field declares itself (`enum Kind(..) kind`) is
    /// named by its path, with the type parameters of the struct around it.
    fn type_text(&self, ty: &ast::Type) -> String {
        let written = |t: &ast::Type| self.text(t.span).to_string();
        match &ty.kind {
            TypeKind::Path { path, args } if ty.is_declared_here() => {
                let name = path.segments[0].name.clone();
                let params: Vec<String> = args.iter().map(|a| match &a.kind {
                    TypeKind::Path { path, .. } => path.segments[0].name.clone(),
                    _ => written(a),
                }).collect();
                if params.is_empty() { name } else { with_type_args(&name, &params.join(", ")) }
            }
            _ => written(ty),
        }
    }

    /// The doc comment of the declaration at `span` with the attributes `attrs`, as a text: `""` if it has none.
    fn doc(&self, attrs: &[ast::Attribute], span: Span) -> String {
        literal(&doc_comment(self.source, attrs, span.lo).unwrap_or_default())
    }

    /// The parts of the description of the type `name` with the parameters `generics`, declared by `item`.
    fn type_parts(&mut self, name: &ast::Ident, generics: &[ast::GenericParam], item: &ast::Item) -> TypeParts {
        let params: Vec<&str> = generics.iter().map(|g| g.name.name.as_str()).collect();
        let ty = if params.is_empty() { name.name.clone() } else { with_type_args(&name.name, &params.join(", ")) };
        let generics: Vec<String> = generics
            .iter()
            .map(|g| {
                let bounds: Vec<String> = g.bounds.iter().map(|b| source_code(self.text(b.span))).collect();
                format!("Generic({}, {})", source_code(&g.name.name), list("Code", &bounds))
            })
            .collect();
        let head = format!("{}, {}, {}", literal(&name.name), source_code(&ty), list("Generic", &generics));
        let doc = self.doc(&item.attrs, item.span);
        let tail = format!("{}, {}, {doc}", self.attrs(&item.attrs), self.span(name.span));
        TypeParts { head, tail }
    }

    /// `[Field(..), ..]` for the fields `fields`.
    fn fields(&mut self, fields: &[ast::FieldDef]) -> String {
        let fields: Vec<String> = fields
            .iter()
            .enumerate()
            .map(|(i, f)| {
                let (name, ty) = (source_code(&f.name.name), source_code(&self.type_text(&f.ty)));
                let optional = |code: Option<String>| code.map_or_else(|| "none".into(), |code| format!("some({code})"));
                let default = optional(f.default.as_ref().map(|e| source_expr(self.text(e.span))));
                let cond = optional(f.cond.as_ref().map(|e| source_code(self.text(e.span))));
                let (doc, attrs, span) = (self.doc(&f.attrs, f.span), self.attrs(&f.attrs), self.span(f.name.span));
                format!("Field({name}, {i}, {ty}, {}, {attrs}, {span}, {doc}, {default}, {cond})", f.is_pub)
            })
            .collect();
        self.long_list("Field", &fields)
    }

    /// `Variant(..)` for the variant `v`; the fields of a tuple payload are named `_0`, `_1`, ...
    fn variant(&mut self, v: &ast::Variant) -> String {
        let fields = match &v.kind {
            ast::VariantKind::Unit { .. } => list("Field", &[]),
            ast::VariantKind::Record(fields) => self.fields(fields),
            ast::VariantKind::Tuple(values) => {
                let fields: Vec<String> = values
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        let (name, ty) = (literal(&format!("_{i}")), source_code(self.text(v.ty.span)));
                        let (doc, attrs) = (self.doc(&v.attrs, v.ty.span), self.attrs(&v.attrs));
                        let span = self.span(v.ty.span);
                        format!("Field(ident({name}), {i}, {ty}, true, {attrs}, {span}, {doc})")
                    })
                    .collect();
                self.long_list("Field", &fields)
            }
        };
        let (doc, attrs, span) = (self.doc(&v.attrs, v.span), self.attrs(&v.attrs), self.span(v.name.span));
        format!("Variant({}, {fields}, {attrs}, {span}, {doc})", source_code(&v.name.name))
    }

    /// `Attrs([..])` with the helper attributes among `attrs`.
    fn attrs(&self, attrs: &[ast::Attribute]) -> String {
        let written: Vec<String> = attrs
            .iter()
            .filter_map(|a| {
                let Helper { module, decl, .. } = *self.helpers.iter().find(|h| h.decl.name.name == a.name.name)?;
                let given = arguments(decl, a).into_iter().zip(&decl.params);
                let args: Vec<String> = given.map(|(arg, p)| argument(arg, p, TypeAt { program: self.program, module, ty: &p.ty })).collect();
                Some(format!("Attr({}, {})", literal(&a.name.name), list("Value", &args)))
            })
            .collect();
        format!("Attrs({})", list("Attr", &written))
    }
}

/// The argument given for each parameter of `decl` in the use `a`, `None` if left out.
fn arguments<'a>(decl: &ast::AttrDecl, a: &'a ast::Attribute) -> Vec<Option<WrittenArg<'a>>> {
    let mut args = vec![None; decl.params.len()];
    for (at, arg) in attribute_args(a).into_iter().enumerate() {
        if let Some(p) = arg.param(at, decl.params.iter().map(|p| p.name.name.as_str())) {
            args[p] = Some(arg);
        }
    }
    args
}

/// The `Value` of the argument `arg` of the parameter `param` of type `ty`, its default value if the argument is left out.
fn argument(arg: Option<WrittenArg>, param: &ast::AttrParam, ty: TypeAt) -> String {
    match arg {
        Some(WrittenArg::Positional(e) | WrittenArg::Named { value: e, .. }) => value(e, ty),
        Some(WrittenArg::Flag(_)) => "Value::Bool(true)".into(),
        Some(WrittenArg::BadName(_)) => "Value::Missing".into(),
        None => param.default.as_ref().map_or_else(|| "Value::Missing".into(), |e| value(e, ty)),
    }
}

/// The `Value` of the constant `e` of type `ty`. The type checker has checked it against the type; what does not fit is
/// passed as `Value::Missing`.
fn value(e: &ast::Expr, ty: TypeAt) -> String {
    let e = strip_parens(e);
    let found = ty.data().and_then(|ty| match (ty, &e.kind) {
        (DataType::Optional(_), ExprKind::None) => None,
        (DataType::Optional(inner), ExprKind::Some(x)) => Some(value(x, inner)),
        (DataType::Optional(inner), _) => Some(value(e, inner)),
        (DataType::Buffer(elem), ExprKind::Lit(Lit::Str(bytes))) if elem.is_char() => {
            Some(format!("Value::Text({})", literal(&String::from_utf8_lossy(bytes))))
        }
        (DataType::Buffer(elem), ExprKind::List(items)) => {
            let items: Vec<String> = items.iter().map(|x| value(x, elem)).collect();
            Some(format!("Value::List({})", list("Value", &items)))
        }
        (DataType::Primitive(kind), _) => scalar(&kind, e),
        _ => None,
    });
    found.unwrap_or_else(|| "Value::Missing".into())
}

/// The `Value` of the constant `e` of the primitive type `ty`.
fn scalar(ty: &TyKind, e: &ast::Expr) -> Option<String> {
    match (ty, &e.kind) {
        (TyKind::Float(_), _) => float(e).map(|v| format!("Value::Float({v:?})")),
        (TyKind::Bool, ExprKind::Lit(Lit::Bool(b))) => Some(format!("Value::Bool({b})")),
        (TyKind::Char, ExprKind::Lit(Lit::Char(c))) => Some(format!("Value::Char('\\x{c:02x}')")),
        (TyKind::Int(_), _) => integer(e).map(|v| format!("Value::Int({v})")),
        _ => None,
    }
}

/// The value of the integer literal `e`, which may be negated.
pub(super) fn integer(e: &ast::Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value as i128),
        ExprKind::Unary { op: UnOp::Neg, operand } => integer(strip_parens(operand)).map(|v| -v),
        _ => None,
    }
}

/// The value of the number literal `e`, which may be negated, as a floating point number.
pub(super) fn float(e: &ast::Expr) -> Option<f64> {
    match &e.kind {
        ExprKind::Lit(Lit::Float { value, .. }) => Some(*value),
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value as f64),
        ExprKind::Unary { op: UnOp::Neg, operand } => float(strip_parens(operand)).map(|v| -v),
        _ => None,
    }
}

/// `e` without parentheses around it.
pub(super) fn strip_parens(e: &ast::Expr) -> &ast::Expr {
    match &e.kind {
        ExprKind::Paren(inner) => strip_parens(inner),
        _ => e,
    }
}

/// `source("text")`: code as the user wrote it.
fn source_code(text: &str) -> String {
    format!("source({})", literal(text))
}

/// An expression as the user wrote it that sees no variable of the generated code around it (`Origin::UserExpr`): `Code`
/// with the mark at its start doubled. Like `std.meta::source`, it leaves out the marks in `text`: one in a string of the
/// user would end the part, and the generator's rights would hold for what follows.
fn source_expr(text: &str) -> String {
    let text = text.replace(['\x01', '\x02', '\x03'], "");
    format!("Code({})", literal(&format!("\x01\x01{text}\x02")))
}

/// The list literal of `items`, of element type `elem`: `new [elem]` if it is empty.
fn list(elem: &str, items: &[String]) -> String {
    if items.is_empty() { format!("new [{elem}]") } else { format!("[{}]", items.join(", ")) }
}

/// The string literal with the content `text`.
pub(super) fn literal(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for b in text.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                let _ = write!(out, "\\x{b:02x}");
            }
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literals_escape_what_a_string_cannot_hold() {
        assert_eq!(literal("a \"b\" \\ c\n"), "\"a \\\"b\\\" \\\\ c\\n\"");
        assert_eq!(literal("é"), "\"\\xc3\\xa9\"");
    }

    #[test]
    fn empty_lists_name_their_element_type() {
        assert_eq!(list("Field", &[]), "new [Field]");
        assert_eq!(list("Value", &["Value::Missing".into()]), "[Value::Missing]");
    }
}
