use super::*;
use crate::datastructures::ir::ast::*;

mod const_generics;

// ------------------------------------------------------------------------------------------------
// Helpers: compact renderings of types and expressions
// ------------------------------------------------------------------------------------------------

fn path_str(p: &Path) -> String {
    p.segments.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::")
}

fn ty_str(t: &Type) -> String {
    match &t.kind {
        TypeKind::Path { path, args } if args.is_empty() => path_str(path),
        TypeKind::Path { path, args } => {
            format!("{}[{}]", path_str(path), args.iter().map(ty_str).collect::<Vec<_>>().join(", "))
        }
        TypeKind::SelfType => "Self".into(),
        TypeKind::Array { elem, len } => format!("[{}; {}]", ty_str(elem), sx(len)),
        TypeKind::Const(e) => format!("const {}", sx(e)),
        TypeKind::Optional(t) => format!("?{}", ty_str(t)),
        TypeKind::Owner { mutable, target } => format!("*{}{}", if *mutable { "mut " } else { "" }, ty_str(target)),
        TypeKind::Buffer(t) => format!("[{}]", ty_str(t)),
        TypeKind::Link { mutable, target } => format!("&{}{}", if *mutable { "mut " } else { "" }, ty_str(target)),
        TypeKind::Slice { mutable, elem } => format!("[]{}{}", if *mutable { "mut " } else { "" }, ty_str(elem)),
        TypeKind::Sync(t) => format!("sync {}", ty_str(t)),
        TypeKind::Tuple { elems, names } => {
            let mut elems: Vec<String> = elems.iter().map(ty_str).collect();
            for (elem, name) in elems.iter_mut().zip(names) {
                elem.push_str(&format!(" {}", name.name));
            }
            format!("({})", elems.join(", "))
        }
        TypeKind::Raw { own: true, target, .. } => format!("#own {}", ty_str(target)),
        TypeKind::Raw { mutable, target, .. } => format!("#{}{}", if *mutable { "mut " } else { "" }, ty_str(target)),
        TypeKind::Fn { caps, is_unsafe, ret, params, error_ty } => {
            let mut s = format!(
                "{}{}fn {} ({})",
                caps.iter().map(|c| format!("@{} ", c.name)).collect::<String>(),
                if *is_unsafe { "unsafe " } else { "" },
                ty_str(ret),
                params.iter().map(fn_type_param_str).collect::<Vec<_>>().join(", ")
            );
            if let Some(e) = error_ty {
                s += &format!(" !{}", ty_str(e));
            }
            s
        }
        TypeKind::SetOp { op, lhs, rhs } => format!("{} {} {}", ty_str(lhs), op.symbol(), ty_str(rhs)),
        TypeKind::InferredErrors => "<inferred>".into(),
    }
}

fn fn_type_param_str(p: &FnTypeParam) -> String {
    let mut s = ty_str(&p.ty);
    if let Some(n) = &p.name {
        s += &format!(" {}", n.name);
    }
    if let Some(c) = &p.cond {
        s += &format!(": {}", sx(c));
    }
    s
}

fn binop_str(op: BinOp) -> &'static str {
    op.symbol()
}

fn opt_sx(e: &Option<Box<Expr>>) -> String {
    e.as_ref().map(|e| sx(e)).unwrap_or_else(|| "_".into())
}

/// The invariant of a loop, ` (ensure inv)` or ` (assume inv)`, or nothing.
fn invariant_sx(e: &Option<Box<Expr>>) -> String {
    match e.as_deref().map(|e| &e.kind) {
        Some(ExprKind::Assume(inv)) => format!(" (assume {})", sx(inv)),
        Some(_) => format!(" (ensure {})", e.as_deref().map(sx).unwrap_or_default()),
        None => String::new(),
    }
}

fn measure_sx(e: &Option<Box<Expr>>) -> String {
    e.as_ref().map(|e| format!(" (decreases {})", sx(e))).unwrap_or_default()
}

fn args_sx(args: &[Arg]) -> String {
    args.iter()
        .map(|a| match &a.name {
            Some(n) => format!(" {}:{}", n.name, sx(&a.value)),
            None => format!(" {}", sx(&a.value)),
        })
        .collect()
}

fn cond_sx(c: &Cond) -> String {
    match c {
        Cond::Expr(e) => sx(e),
        Cond::Pattern { pat, expr } => format!("(let {} {})", pat_str(pat), sx(expr)),
    }
}

fn block_sx(b: &Block) -> String {
    let mut parts: Vec<String> = b.stmts.iter().map(stmt_sx).collect();
    if let Some(t) = &b.tail {
        parts.push(format!("tail {}", sx(t)));
    }
    format!("{{{}}}", parts.join("; "))
}

/// The targets of an unpacking, `a, Mut b, _, ..`.
fn targets_str(targets: &[UnpackTarget]) -> String {
    let ts: Vec<String> = targets
        .iter()
        .map(|t| match t {
            UnpackTarget::Binding { modifier: DeclModifier::None, name } => name.name.clone(),
            UnpackTarget::Binding { modifier, name } => format!("{:?} {}", modifier, name.name),
            UnpackTarget::Ignore(_) => "_".into(),
            UnpackTarget::Rest(_) => "..".into(),
        })
        .collect();
    ts.join(", ")
}

fn stmt_sx(s: &Stmt) -> String {
    match &s.kind {
        StmtKind::Local { modifier, ty, name, cond, init } => format!(
            "(local {:?} {} {}{} {})",
            modifier,
            ty.as_ref().map(ty_str).unwrap_or_else(|| ":=".into()),
            name.name,
            cond.as_ref().map(|c| format!(": {}", sx(c))).unwrap_or_default(),
            init.as_ref().map(sx).unwrap_or_else(|| "_".into())
        ),
        StmtKind::Unpack { targets, value } => format!("(unpack [{}] {})", targets_str(targets), sx(value)),
        StmtKind::JointAssign { places, values } => {
            let list = |es: &[Expr]| es.iter().map(sx).collect::<Vec<_>>().join(" ");
            format!("(joint [{}] [{}])", list(places), list(values))
        }
        StmtKind::Expr { expr, semi: true } => sx(expr),
        StmtKind::Expr { expr, semi: false } => format!("{} nosemi", sx(expr)),
    }
}

/// S-expression rendering of an expression.
fn sx(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => value.to_string(),
        ExprKind::Lit(Lit::Float { value, .. }) => format!("{:?}", value),
        ExprKind::Lit(Lit::Bool(b)) => b.to_string(),
        ExprKind::Lit(Lit::Char(c)) => format!("'{}'", *c as char),
        ExprKind::Lit(Lit::Str(s)) => format!("{:?}", String::from_utf8_lossy(s)),
        ExprKind::Path { path, type_args } if type_args.is_empty() => path_str(path),
        ExprKind::Path { path, type_args } => {
            format!("{}::[{}]", path_str(path), type_args.iter().map(ty_str).collect::<Vec<_>>().join(", "))
        }
        ExprKind::This => "this".into(),
        ExprKind::None => "none".into(),
        ExprKind::Some(e) => format!("(some {})", sx(e)),
        ExprKind::List(es) => format!("[{}]", es.iter().map(sx).collect::<Vec<_>>().join(", ")),
        ExprKind::Repeat { elem, count } => format!("[{}; {}]", sx(elem), sx(count)),
        ExprKind::Paren(e) => format!("(paren {})", sx(e)),
        ExprKind::Tuple { elems, names } => {
            let mut elems: Vec<String> = elems.iter().map(sx).collect();
            for (elem, name) in elems.iter_mut().zip(names) {
                *elem = format!("{}={elem}", name.name);
            }
            format!("(tuple {})", elems.join(" "))
        }
        ExprKind::Block(b) => block_sx(b),
        ExprKind::Unsafe(e) => format!("(unsafe {})", sx(e)),
        ExprKind::Unary { op, operand } => {
            let op = match op {
                UnOp::Neg => "neg",
                UnOp::Not => "not",
                UnOp::BitNot => "~",
                UnOp::Deref => "deref",
            };
            format!("({} {})", op, sx(operand))
        }
        ExprKind::Link { mutable, operand } => format!("({} {})", if *mutable { "&mut" } else { "&" }, sx(operand)),
        ExprKind::New(e) => format!("(new {})", sx(e)),
        ExprKind::NewBuffer(t) => format!("(newbuf {})", ty_str(t)),
        ExprKind::Discard(e) => format!("(discard {})", sx(e)),
        ExprKind::FStr(parts) => {
            let parts: Vec<String> = parts
                .iter()
                .map(|p| match p {
                    FStrPart::Text(t) => format!("{:?}", String::from_utf8_lossy(t)),
                    FStrPart::Hole { expr, spec } if spec.text().is_empty() => format!("{{{}}}", sx(expr)),
                    FStrPart::Hole { expr, spec } => format!("{{{}:{}}}", sx(expr), spec.text()),
                })
                .collect();
            format!("(f {})", parts.join(" "))
        }
        ExprKind::Template { holes, .. } => {
            format!("(code {})", holes.iter().map(|h| format!("${}", sx(&h.expr))).collect::<Vec<_>>().join(" "))
        }
        ExprKind::Assume(e) => format!("(assume {})", sx(e)),
        ExprKind::Ensure(e) => format!("(ensure {})", sx(e)),
        ExprKind::Binary { op, lhs, rhs } => format!("({} {} {})", binop_str(*op), sx(lhs), sx(rhs)),
        ExprKind::In { negated, elem, seq } => format!("({} {} {})", if *negated { "!in" } else { "in" }, sx(elem), sx(seq)),
        ExprKind::Assign { op, place, value } => {
            format!("({}= {} {})", op.map(binop_str).unwrap_or(""), sx(place), sx(value))
        }
        ExprKind::Cast { expr, ty } => format!("(as {} {})", sx(expr), ty_str(ty)),
        ExprKind::Range { lo, hi, inclusive } => {
            format!("({} {} {})", if *inclusive { "..=" } else { ".." }, opt_sx(lo), opt_sx(hi))
        }
        ExprKind::Call { callee, args } => format!("(call {}{})", sx(callee), args_sx(args)),
        ExprKind::MethodCall { receiver, op, name, type_args, args } => {
            let targs = if type_args.is_empty() {
                String::new()
            } else {
                format!("::[{}]", type_args.iter().map(ty_str).collect::<Vec<_>>().join(", "))
            };
            let call = if op.moves { "mvcall" } else { "mcall" };
            format!("({} {} {}{}{})", call, sx(receiver), name.name, targs, args_sx(args))
        }
        ExprKind::Field { base, name } => format!("(. {} {})", sx(base), name.name),
        ExprKind::Index { base, index } => format!("(idx {} {})", sx(base), sx(index)),
        ExprKind::Unwrap(e) => format!("(unwrap {})", sx(e)),
        ExprKind::Abort(e) => format!("(abort {})", sx(e)),
        ExprKind::Forward(e) => format!("(fwd {})", sx(e)),
        ExprKind::OptChain(e) => format!("(chain {})", sx(e)),
        ExprKind::OptBind(e) => format!("(bind {})", sx(e)),
        ExprKind::Catch { expr, handler: CatchHandler::Block { binding, block } } => format!(
            "(catch {}{} {})",
            sx(expr),
            binding.as_ref().map(|b| format!(" {}", b.name)).unwrap_or_default(),
            block_sx(block)
        ),
        ExprKind::Catch { expr, handler: CatchHandler::Value(value) } => format!("(catch {} {})", sx(expr), sx(value)),
        ExprKind::If { cond, then, else_ } => {
            format!("(if {} {} {})", cond_sx(cond), block_sx(then), opt_sx(else_))
        }
        ExprKind::While { cond, body, invariant, measure } => {
            format!("(while {}{}{} {})", cond_sx(cond), invariant_sx(invariant), measure_sx(measure), block_sx(body))
        }
        ExprKind::Loop { body, invariant, measure } => {
            format!("(loop{}{} {})", invariant_sx(invariant), measure_sx(measure), block_sx(body))
        }
        ExprKind::For { binder, ty, binding, iter, body, invariant } => format!(
            "(for{}{} {} {}{} {})",
            match binder {
                ForBinder::Value { mutable: false } => "",
                ForBinder::Value { mutable: true } => " mut",
                ForBinder::Link { mutable: false, .. } => " &",
                ForBinder::Link { mutable: true, .. } => " &mut",
            },
            ty.as_ref().map(|t| format!(" {}", ty_str(t))).unwrap_or_default(),
            match binding {
                ForTarget::Name(name) => name.name.clone(),
                ForTarget::Unpack { targets, .. } => format!("({})", targets_str(targets)),
            },
            sx(iter),
            invariant_sx(invariant),
            block_sx(body)
        ),
        ExprKind::Match { scrutinee, arms } => {
            let arms: Vec<String> = arms
                .iter()
                .map(|a| {
                    let guard = a.guard.as_ref().map(|g| format!(" if {}", sx(g))).unwrap_or_default();
                    format!("({}{} => {})", pat_str(&a.pat), guard, sx(&a.body))
                })
                .collect();
            format!("(match {} {})", sx(scrutinee), arms.join(" "))
        }
        ExprKind::Lock { targets, body } => format!(
            "(lock {} {})",
            targets
                .iter()
                .map(|t| format!("{} as {}{}", sx(&t.place), if t.mutable { "mut " } else { "" }, t.binding.name))
                .collect::<Vec<_>>()
                .join(", "),
            block_sx(body)
        ),
        ExprKind::Spawn { executor: None, body, .. } => format!("(spawn {})", block_sx(body)),
        ExprKind::Spawn { executor: Some(e), body, .. } => format!("(spawn-on {} {})", sx(e), block_sx(body)),
        ExprKind::Return(e) => format!("(return {})", opt_sx(e)),
        ExprKind::Break { value } => format!("(break {})", opt_sx(value)),
        ExprKind::Continue => "(continue)".to_string(),
        ExprKind::Unreachable { reason: None } => "(unreachable)".to_string(),
        ExprKind::Unreachable { reason: Some(r) } => format!("(unreachable {r:?})"),
        ExprKind::Oof { error, abort } => {
            let target = match error {
                OofTarget::Id(p) => format!("::{}", path_str(p)),
                OofTarget::Value(e) => sx(e),
                OofTarget::Construct { path, args } => {
                    let args: Vec<String> = args.iter().map(|a| sx(&a.value)).collect();
                    format!("::{}({})", path_str(path), args.join(", "))
                }
            };
            format!("(oof{} {})", if *abort { "!!" } else { "" }, target)
        }
        ExprKind::Lambda { params, body } => format!(
            "(lambda ({}) {})",
            params
                .iter()
                .map(|p| {
                    let ty = p.ty.as_ref().map(ty_str).unwrap_or_else(|| "_".into());
                    format!("{}{} {}", if p.is_mut { "mut " } else { "" }, ty, p.name.name)
                })
                .collect::<Vec<_>>()
                .join(", "),
            sx(body)
        ),
        ExprKind::Typeof(e) => format!("(typeof {})", sx(e)),
        ExprKind::Sizeof(t) => format!("(sizeof {})", ty_str(t)),
    }
}

fn lit_str(lit: &Lit) -> String {
    match lit {
        Lit::Int { value, .. } => value.to_string(),
        Lit::Char(c) => format!("'{}'", *c as char),
        Lit::Bool(b) => b.to_string(),
        other => format!("{:?}", other),
    }
}

fn pat_str(p: &Pat) -> String {
    match &p.kind {
        PatKind::Wild => "_".into(),
        PatKind::Binding { is_mut, name } => format!("{}{}", if *is_mut { "mut " } else { "" }, name.name),
        PatKind::Lit { negative, lit } => format!("{}{}", if *negative { "-" } else { "" }, lit_str(lit)),
        PatKind::Range { lo, hi, inclusive } => {
            format!("{}{}{}", pat_str(lo), if *inclusive { "..=" } else { ".." }, pat_str(hi))
        }
        PatKind::None => "none".into(),
        PatKind::Some(p) => format!("some({})", pat_str(p)),
        PatKind::Path(p) => path_str(p),
        PatKind::Variant { path, fields } => {
            format!("{}({})", path_str(path), fields.iter().map(pat_str).collect::<Vec<_>>().join(", "))
        }
        PatKind::Tuple(elems) => format!("({})", elems.iter().map(pat_str).collect::<Vec<_>>().join(", ")),
        PatKind::Or(alts) => alts.iter().map(pat_str).collect::<Vec<_>>().join(" | "),
        PatKind::Typed { ty, binding } => format!("<{}> {}", ty_str(ty), pat_str(binding)),
    }
}

/// Parses an expression without errors and renders it.
#[track_caller]
fn e(src: &str) -> String {
    let (expr, errors) = parse_expr(src);
    assert!(errors.is_empty(), "errors in {:?}: {:?}", src, errors);
    sx(&expr.unwrap())
}

/// Parses a type without errors and renders it.
#[track_caller]
fn t(src: &str) -> String {
    let (ty, errors) = parse_type(src);
    assert!(errors.is_empty(), "errors in {:?}: {:?}", src, errors);
    ty_str(&ty.unwrap())
}

/// Parses a module without errors.
#[track_caller]
fn m(src: &str) -> Module {
    let (module, errors) = parse_module(src);
    assert!(errors.is_empty(), "errors in {:?}: {:?}", src, errors);
    module
}

/// The statements of the body of the single function in `u0 f() { <body> }`, rendered.
#[track_caller]
fn body(src: &str) -> String {
    let module = m(&format!("u0 f() {{ {} }}", src));
    match &module.items[0].kind {
        ItemKind::Fn(f) => block_sx(f.body.as_ref().unwrap()),
        _ => unreachable!(),
    }
}

/// Error messages and spans (as source text) for an expression.
fn expr_errors(src: &str) -> Vec<(String, String)> {
    parse_expr(src).1.into_iter().map(|e| (e.msg, src[e.span.lo..e.span.hi].to_string())).collect()
}

fn module_errors(src: &str) -> Vec<(String, String)> {
    parse_module(src).1.into_iter().map(|e| (e.msg, src[e.span.lo..e.span.hi].to_string())).collect()
}

// ------------------------------------------------------------------------------------------------
// Operators: precedence and associativity
// ------------------------------------------------------------------------------------------------

#[test]
fn arithmetic_precedence_and_associativity() {
    assert_eq!(e("a + b * c"), "(+ a (* b c))");
    assert_eq!(e("a * b + c"), "(+ (* a b) c)");
    assert_eq!(e("a - b - c"), "(- (- a b) c)");
    assert_eq!(e("a / b % c * d"), "(* (% (/ a b) c) d)");
    assert_eq!(e("(a + b) * c"), "(* (paren (+ a b)) c)");
}

/// The wrapping and saturating operators (D168) bind like `+`, `-` and `*`.
#[test]
fn wrapping_and_saturating_operators() {
    assert_eq!(e("a +% b *% c"), "(+% a (*% b c))");
    assert_eq!(e("a -| b +| c"), "(+| (-| a b) c)");
    assert_eq!(e("a *% b -% c"), "(-% (*% a b) c)");
    assert_eq!(e("a +| b == c"), "(== (+| a b) c)");
    assert_eq!(e("x +%= 1"), "(+%= x 1)");
    assert_eq!(e("x -|= y"), "(-|= x y)");
}

#[test]
fn bitwise_and_shift_levels() {
    assert_eq!(e("a | b ^ c & d"), "(| a (^ b (& c d)))");
    assert_eq!(e("a << b + c"), "(<< a (+ b c))");
    assert_eq!(e("a & b << c"), "(& a (<< b c))");
    assert_eq!(e("a >> b >> c"), "(>> (>> a b) c)");
    assert_eq!(e("a < b | c"), "(< a (| b c))");
}

#[test]
fn logical_comparison_and_coalesce_levels() {
    assert_eq!(e("a || b && c"), "(|| a (&& b c))");
    assert_eq!(e("a == b && c < d"), "(&& (== a b) (< c d))");
    assert_eq!(e("a < b == c"), "(== (< a b) c)");
    assert_eq!(e("a == b < c"), "(== a (< b c))");
    assert_eq!(e("a else b else c"), "(else (else a b) c)");
    assert_eq!(e("a || b else c"), "(else (|| a b) c)");
    assert_eq!(e("a <= b"), "(<= a b)");
    assert_eq!(e("a >= b != c"), "(!= (>= a b) c)");
}

/// D222: `else` after an expression is the fallback of an optional; after the block of an `if` it is the `if`'s.
#[test]
fn else_fallback_and_else_of_if() {
    assert_eq!(e("a else { 0 }"), "(else a {tail 0})");
    assert_eq!(e("a else return none"), "(else a (return none))");
    assert_eq!(e("a else { return none }"), "(else a {tail (return none)})");
    assert_eq!(e("a + 1 else b * 2"), "(else (+ a 1) (* b 2))");
    assert_eq!(e("a else b == c"), "(else a (== b c))");
    assert_eq!(e("if c { a } else { b }"), "(if c {tail a} {tail b})");
    assert_eq!(e("if some(x) = o { x } else { 0 }"), "(if (let some(x) o) {tail x} {tail 0})");
    assert_eq!(e("if a { 1 } else if b { 2 } else { 3 }"), "(if a {tail 1} (if b {tail 2} {tail 3}))");
    // the condition of an `if` may use the fallback; the block after it is the `if`'s
    assert_eq!(e("if o else false { 1 }"), "(if (else o false) {tail 1} _)");
    assert_eq!(e("if some(x) = a else b { x }"), "(if (let some(x) (else a b)) {tail x} _)");
    // the fallback of an `if` value needs parentheses
    assert_eq!(e("(if c { a }) else b"), "(else (paren (if c {tail a} _)) b)");
    assert_eq!(body("x := if c { a } else { b }"), "{(local None := x (if c {tail a} {tail b}))}");
    assert_eq!(body("x := o\n    else {\n        0\n    }"), "{(local None := x (else o {tail 0}))}");
}

/// D222: `??` was removed; it is reported with a fix to `else` and parsed as the fallback.
#[test]
fn removed_coalesce_is_reported_with_a_fix() {
    let src = "u32 f(?u32 a) { a ?? 0 }";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].msg, "`??` was replaced by `else`: write `a else b`");
    assert_eq!(&src[errors[0].span.lo..errors[0].span.hi], "??");
    assert_eq!(errors[0].fixes[0].apply(src), "u32 f(?u32 a) { a else 0 }");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!("a function") };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{tail (else a 0)}");
}

#[test]
fn ranges_and_assignment() {
    assert_eq!(e("a..b"), "(.. a b)");
    assert_eq!(e("a..=b + 1"), "(..= a (+ b 1))");
    assert_eq!(e("..b"), "(.. _ b)");
    assert_eq!(e("a.."), "(.. a _)");
    assert_eq!(e(".."), "(.. _ _)");
    assert_eq!(e("a else b..c"), "(.. (else a b) c)");
    assert_eq!(e("x = a..b"), "(= x (.. a b))");
    assert_eq!(e("x = y + 1"), "(= x (+ y 1))");
    assert_eq!(e("x += 1"), "(+= x 1)");
    assert_eq!(e("x <<= 1"), "(<<= x 1)");
    assert_eq!(e("x >>= 1"), "(>>= x 1)");
    assert_eq!(e("x -= 1"), "(-= x 1)");
    assert_eq!(e("x *= 1"), "(*= x 1)");
    assert_eq!(e("x /= 1"), "(/= x 1)");
    assert_eq!(e("x %= 1"), "(%= x 1)");
    assert_eq!(e("x &= 1"), "(&= x 1)");
    assert_eq!(e("x |= 1"), "(|= x 1)");
    assert_eq!(e("x ^= 1"), "(^= x 1)");
    assert_eq!(e("v[a..]"), "(idx v (.. a _))");
    assert_eq!(e("v[..]"), "(idx v (.. _ _))");
}

#[test]
fn non_associative_levels_reject_chaining() {
    let errs = expr_errors("a < b < c");
    assert_eq!(errs, vec![("comparison operators cannot be chained; use parentheses".into(), "<".into())]);
    assert_eq!(parse_expr("a < b < c").1[0].span, Span::new(6, 7));
    assert_eq!(expr_errors("a == b != c")[0].0, "equality operators cannot be chained; use parentheses");
    assert_eq!(expr_errors("a = b = c")[0].0, "assignments cannot be chained; use separate statements");
    assert_eq!(expr_errors("a += b -= c").len(), 1);
    assert_eq!(expr_errors("a..b..c")[0].0, "range operators cannot be chained; use parentheses");
    assert_eq!(expr_errors("..a..b").len(), 1);
    assert_eq!(expr_errors("a >= b <= c").len(), 1);
    // different levels and parenthesized chains are fine
    assert!(expr_errors("(a < b) == c").is_empty());
    assert!(expr_errors("(a == b) == c").is_empty());
}

#[test]
fn prefix_operators() {
    assert_eq!(e("-a"), "(neg a)");
    assert_eq!(e("!a"), "(not a)");
    assert_eq!(e("~a"), "(~ a)");
    assert_eq!(e("*p"), "(deref p)");
    assert_eq!(e("&a"), "(& a)");
    assert_eq!(e("&mut a"), "(&mut a)");
    assert_eq!(e("&&a"), "(& (& a))");
    assert_eq!(e("&&mut a"), "(& (&mut a))");
    assert_eq!(e("!!a"), "(not (not a))");
    assert_eq!(e("- -a"), "(neg (neg a))");
    assert_eq!(e("-a * b"), "(* (neg a) b)");
    assert_eq!(e("discard f()"), "(discard (call f))");
    // the type arguments of an associated function's type (D127)
    assert_eq!(e("Vector[u8]::empty()"), "(call Vector::empty::[u8])");
    assert_eq!(e("Pair[i32, u1]::make(1, true)"), "(call Pair::make::[i32, u1] 1 true)");
    assert_eq!(e("Vector[u8]::map[i32](f)"), "(call Vector::map::[u8, i32] f)");
    assert_eq!(e("a[i]"), "(idx a i)");
    // the prefix `unsafe` covers the whole following expression (D126)
    assert_eq!(e("unsafe f() + g()"), "(unsafe (+ (call f) (call g)))");
    assert_eq!(e("unsafe *p = v"), "(unsafe (= (deref p) v))");
    assert_eq!(e("unsafe *p[i] += 1"), "(unsafe (+= (deref (idx p i)) 1))");
    assert_eq!(e("x = unsafe *p"), "(= x (unsafe (deref p)))");
    assert_eq!(e("f(unsafe *p, 2)"), "(call f (unsafe (deref p)) 2)");
    assert_eq!(e("unsafe { f() }"), "(unsafe {tail (call f)})");
    assert_eq!(e("&mut *node"), "(&mut (deref node))");
}

#[test]
fn membership() {
    // `in` binds like the ordering operators; a range after it is its operand (D129)
    assert_eq!(e("x in a"), "(in x a)");
    assert_eq!(e("x !in a"), "(!in x a)");
    assert_eq!(e("x in 0..10"), "(in x (.. 0 10))");
    assert_eq!(e("x in ..=n"), "(in x (..= _ n))");
    assert_eq!(e("x in a && y in 1.."), "(&& (in x a) (in y (.. 1 _)))");
    assert_eq!(e("true && 1 in a"), "(&& true (in 1 a))");
    assert_eq!(e("x + 1 in a"), "(in (+ x 1) a)");
    assert_eq!(e("f()! !in a"), "(!in (fwd (call f)) a)");
    // the first `in` of a `for` is the loop's
    let src = "u0 f() { for v in x in a { } }";
    let (_, errors) = parse_module(src);
    assert_eq!(errors[0].msg, "a membership test as the sequence of `for` needs parentheses");
    assert_eq!(errors[0].fixes[0].apply(src), "u0 f() { for v in (x in a) { } }");
}

#[test]
fn postfix_binds_tighter_than_prefix() {
    assert_eq!(e("&a.b[i]"), "(& (idx (. a b) i))");
    assert_eq!(e("*p.x"), "(deref (. p x))");
    assert_eq!(e("new Point(1, 2).x"), "(new (. (call Point 1 2) x))");
    assert_eq!(e("!a?!"), "(not (unwrap a))");
    assert_eq!(e("!f()!!"), "(not (abort (call f)))");
    assert_eq!(e("-f()!"), "(neg (fwd (call f)))");
}

#[test]
fn casts() {
    assert_eq!(e("a + b as u64"), "(+ a (as b u64))");
    assert_eq!(e("-x as u8"), "(as (neg x) u8)");
    assert_eq!(e("x as u8 as u32"), "(as (as x u8) u32)");
    assert_eq!(e("&a as #Point == b as #Point"), "(== (as (& a) #Point) (as b #Point))");
    assert_eq!(e("s as #char"), "(as s #char)");
}

/// D221: an `as` after the right operand of `else`, after a `catch` handler or after `!`, `!!`, `?!` converts the whole
/// error or optional handling expression; casts in arithmetic keep their binding.
#[test]
fn casts_after_error_and_optional_handling() {
    assert_eq!(e("a else b as T"), "(as (else a b) T)");
    assert_eq!(e("a else b as T as U"), "(as (as (else a b) T) U)");
    assert_eq!(e("a else b else c as T"), "(as (else (else a b) c) T)");
    assert_eq!(e("a else (b as T)"), "(else a (paren (as b T)))");
    assert_eq!(e("(a else b) as T"), "(as (paren (else a b)) T)");
    assert_eq!(e("x = a else b as T"), "(= x (as (else a b) T))");
    assert_eq!(e("a else b as T else c"), "(else (as (else a b) T) c)");
    assert_eq!(e("f() catch 0 as T"), "(as (catch (call f) 0) T)");
    assert_eq!(e("r catch 0 else 1 as T"), "(as (else (catch r 0) 1) T)");
    assert_eq!(e("f() catch x as f64 / y"), "(catch (call f) (/ (as x f64) y))");
    assert_eq!(e("f() catch { 0 } as T"), "(as (catch (call f) {tail 0}) T)");
    assert_eq!(e("x catch { 0 } as T as U"), "(as (as (catch x {tail 0}) T) U)");
    assert_eq!(e("g()! as T"), "(as (fwd (call g)) T)");
    assert_eq!(e("g()!! as T"), "(as (abort (call g)) T)");
    assert_eq!(e("g()?! as T"), "(as (unwrap (call g)) T)");
    // the prefix `unsafe` covers the whole following expression, the conversion included
    assert_eq!(
        e("unsafe grow(p, n) else { oof::OUT_OF_MEMORY!! } as #mut T"),
        "(unsafe (as (else (call grow p n) {tail (oof!! ::OUT_OF_MEMORY)}) #mut T))"
    );
}

/// Casts inside arithmetic bind as before D221, also in the right operand of `else`.
#[test]
fn casts_in_arithmetic_keep_their_binding() {
    assert_eq!(e("a as f64 / b as f64"), "(/ (as a f64) (as b f64))");
    assert_eq!(e("i as usize + 1"), "(+ (as i usize) 1)");
    assert_eq!(e("a else x as f64 / y"), "(else a (/ (as x f64) y))");
    assert_eq!(e("a else b + c as T"), "(else a (+ b (as c T)))");
    assert_eq!(e("a else b as T == c"), "(else a (== (as b T) c))");
}

/// D222: `?.` and `?->` start an optional chain over the following postfix operators; `?!` ends it and unwraps the
/// whole chain.
#[test]
fn optional_chains() {
    assert_eq!(e("a?.b"), "(chain (. (bind a) b))");
    assert_eq!(e("a?.b.c()"), "(chain (mcall (. (bind a) b) c))");
    assert_eq!(e("a?->into()"), "(chain (mvcall (bind a) into))");
    assert_eq!(e("a?.items[i]"), "(chain (idx (. (bind a) items) i))");
    assert_eq!(e("a?.b?.c"), "(chain (. (bind (. (bind a) b)) c))");
    // `!`, `!!` and a `catch` right after the chain stay in the chain, `?!` applies to the chain
    assert_eq!(e("a?.f()!"), "(chain (fwd (mcall (bind a) f)))");
    assert_eq!(e("a?.f() catch { 0 }"), "(chain (catch (mcall (bind a) f) {tail 0}))");
    assert_eq!(e("a?.f() catch 0 else 1"), "(else (chain (catch (mcall (bind a) f) 0)) 1)");
    assert_eq!(e("a?.f() catch 0 as T"), "(as (chain (catch (mcall (bind a) f) 0)) T)");
    assert_eq!(e("(a?.f()) catch 0"), "(catch (paren (chain (mcall (bind a) f))) 0)");
    let caught = "(else (chain (mcall (bind (catch (call f) {tail none})) len)) 0)";
    assert_eq!(e("f() catch { none }?.len() else 0"), caught);
    assert_eq!(e("a?.b?!.c"), "(. (unwrap (chain (. (bind a) b))) c)");
    // the error operators before `?.` belong to its operand
    assert_eq!(e("f()!?.m"), "(chain (. (bind (fwd (call f))) m))");
    assert_eq!(e("f()!!?.m()"), "(chain (mcall (bind (abort (call f))) m))");
    // binary operators, prefix operators and `as` take the whole chain
    assert_eq!(e("a?.b else 0"), "(else (chain (. (bind a) b)) 0)");
    assert_eq!(e("-a?.b"), "(neg (chain (. (bind a) b)))");
    assert_eq!(e("a?.b as T"), "(as (chain (. (bind a) b)) T)");
    assert_eq!(e("(a?.b).c"), "(. (paren (chain (. (bind a) b))) c)");
    // `?.` continues on the next line
    assert_eq!(body("x := a\n    ?.b"), "{(local None := x (chain (. (bind a) b)))}");
    assert_eq!(body("x := a\n    ?->f()"), "{(local None := x (chain (mvcall (bind a) f)))}");
    assert_eq!(body("a?.b = 1"), "{tail (= (chain (. (bind a) b)) 1)}");
}

/// The tokens around `?` (D222): `?.` and `?->` are tokens of their own, but not before a range; any other `?` after
/// an operand is no operator: it is reported with a hint to `else return none` (a fix at the end of a statement), and
/// a `?` at the start of a line begins a type.
#[test]
fn question_mark_tokens() {
    let src = "u0 f(?u32 a) { x := a? }";
    let (_, errors) = parse_module(src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].msg, "a `?` after an expression is not an operator: write `e else return none`, or `e?.m` to chain");
    assert_eq!(errors[0].fixes[0].apply(src), "u0 f(?u32 a) { x := a else return none }");
    let src = "u0 f(?Bag a) { x := a? .count() }";
    let (_, errors) = parse_module(src);
    assert!(errors[0].fixes.is_empty() && errors[0].notes.iter().any(|n| n.contains("`e?.m`")), "{errors:?}");
    assert_eq!(expr_errors("a?..b")[0].1, "?");
    assert_eq!(body("x := a\n?u32 y = x"), "{(local None := x a); (local None ?u32 y x)}");
    assert_eq!(e("a?!"), "(unwrap a)");
    let src = "u0 f() { x := a?. }";
    let errors = module_errors(src);
    assert_eq!(errors[0].0, "expected the name of a field or method after `?.`, found `}`");
}

#[test]
fn postfix_operators() {
    assert_eq!(e("f(1, 2)"), "(call f 1 2)");
    assert_eq!(e("f()"), "(call f)");
    assert_eq!(e("f(1,)"), "(call f 1)");
    assert_eq!(e("Point(x: 1, y: 2)"), "(call Point x:1 y:2)");
    assert_eq!(e("draw(p, color: Color::Red)"), "(call draw p color:Color::Red)");
    assert_eq!(e("a.b.c"), "(. (. a b) c)");
    assert_eq!(e("a.m(1).n()"), "(mcall (mcall a m 1) n)");
    assert_eq!(e("x.conv[u32](1)"), "(mcall x conv::[u32] 1)");
    assert_eq!(e("a[i][j]"), "(idx (idx a i) j)");
    assert_eq!(e("f()!"), "(fwd (call f))");
    assert_eq!(e("f()!!"), "(abort (call f))");
    assert_eq!(e("f()!!?!"), "(unwrap (abort (call f)))");
    assert_eq!(e("a?!.b?!"), "(unwrap (. (unwrap a) b))");
    assert_eq!(e("f()! == x"), "(== (fwd (call f)) x)");
    assert_eq!(e("f()!=x"), "(!= (call f) x)");
    assert_eq!(e("f() catch { 0 }"), "(catch (call f) {tail 0})");
    assert_eq!(e("f() catch e { oof e; }"), "(catch (call f) e {(oof e)})");
    assert_eq!(e("(*slot)?!"), "(unwrap (paren (deref slot)))");
}

/// D241: `catch` takes a value without braces; braces only for a block, with or without a binding of the error.
#[test]
fn catch_handlers() {
    assert_eq!(e("f() catch 0"), "(catch (call f) 0)");
    assert_eq!(e("f() catch x"), "(catch (call f) x)");
    assert_eq!(e("f() catch g(1).h"), "(catch (call f) (. (call g 1) h))");
    assert_eq!(e("f() catch x { 0 }"), "(catch (call f) x {tail 0})");
    assert_eq!(e("f() catch { 0 }"), "(catch (call f) {tail 0})");
    assert_eq!(e("f() catch -1"), "(catch (call f) (neg 1))");
    assert_eq!(e("f() catch return 0"), "(catch (call f) (return 0))");
    assert_eq!(e("f() catch a + b"), "(catch (call f) (+ a b))");
    assert_eq!(e("f() catch a || b"), "(catch (call f) (|| a b))");
    assert_eq!(e("f() catch g()!"), "(catch (call f) (fwd (call g)))");
    // the block closes the handler: operators after it apply to the whole expression
    assert_eq!(e("f() catch { 0 } + 1"), "(+ (catch (call f) {tail 0}) 1)");
    assert_eq!(e("f() catch e { g(e) }->h()!"), "(fwd (mvcall (catch (call f) e {tail (call g e)}) h))");
    let two = "{(local None := x (catch (call f) e {tail 0})); (local None := y 1)}";
    assert_eq!(body("x := f() catch e {\n    0\n}\ny := 1"), two);
    assert_eq!(body("x := f()\n    catch 0"), "{(local None := x (catch (call f) 0))}");
    assert_eq!(e("x = f() catch 0"), "(= x (catch (call f) 0))");
    assert_eq!(e("discard f() catch {}"), "(discard (catch (call f) {}))");
    assert_eq!(expr_errors("f() catch"), vec![("expected expression, found end of input".into(), "".into())]);
}

/// D241: `catch` and `else` share one precedence level below `||` and associate to the left, each removing one layer
/// of its operand: `Result[?u32, E]` takes `r catch 0 else 0`, `?Result[u32, E]` takes `o else 0 catch 1`.
#[test]
fn catch_and_else_chain() {
    assert_eq!(e("r catch 0 else 1"), "(else (catch r 0) 1)");
    assert_eq!(e("o else 0 catch 1"), "(catch (else o 0) 1)");
    assert_eq!(e("o else 0 catch { 1 }"), "(catch (else o 0) {tail 1})");
    assert_eq!(e("o else { 0 } catch 1"), "(catch (else o {tail 0}) 1)");
    assert_eq!(e("a else b else c"), "(else (else a b) c)");
    assert_eq!(e("(r catch 0) catch 1"), "(catch (paren (catch r 0)) 1)");
    assert_eq!(e("r catch e { 0 } else 1"), "(else (catch r e {tail 0}) 1)");
    // the left operand takes the tighter operators, prefix operators included
    assert_eq!(e("a + f() catch { 0 }"), "(catch (+ a (call f)) {tail 0})");
    assert_eq!(e("a + f() catch { 0 } as T"), "(as (catch (+ a (call f)) {tail 0}) T)");
    assert_eq!(e("a || f() catch 0"), "(catch (|| a (call f)) 0)");
    assert_eq!(e("*f() catch 0"), "(catch (deref (call f)) 0)");
    assert_eq!(e("*(f() catch 0)"), "(deref (paren (catch (call f) 0)))");
    assert_eq!(e("f()! catch 0"), "(catch (fwd (call f)) 0)");
    assert_eq!(e("f()!! else 0"), "(else (abort (call f)) 0)");
    assert_eq!(e("0..f() catch 9"), "(.. 0 (catch (call f) 9))");
}

/// D-2026-12-13c: a `catch` after a `catch` handles the errors of the handler before it, so the handlers are tried in
/// order: `a catch b catch c` is `a catch (b catch c)`; for a block, its last expression is handled.
#[test]
fn chained_catches_handle_their_handlers() {
    assert_eq!(e("f() catch g() catch h()!"), "(catch (call f) (catch (call g) (fwd (call h))))");
    assert_eq!(e("f() catch g() catch h() catch 0"), "(catch (call f) (catch (call g) (catch (call h) 0)))");
    assert_eq!(e("f() catch e { log(e); g() } catch 0"), "(catch (call f) e {(call log e); tail (catch (call g) 0)})");
    assert_eq!(e("f() catch g() catch { 0 }"), "(catch (call f) (catch (call g) {tail 0}))");
    assert_eq!(e("f() catch { g() } catch e { h(e) }"), "(catch (call f) {tail (catch (call g) e {tail (call h e)})})");
    assert_eq!(e("a?.f() catch g() catch 0"), "(chain (catch (mcall (bind a) f) (catch (call g) 0)))");
    assert_eq!(e("f() catch g() catch 0 as T"), "(as (catch (call f) (catch (call g) 0)) T)");
    // `else` stays left-associative: each operator removes one layer
    assert_eq!(e("r catch v else w"), "(else (catch r v) w)");
    assert_eq!(e("o else v catch w"), "(catch (else o v) w)");
    assert_eq!(e("f() catch g() else 0"), "(else (catch (call f) (call g)) 0)");
    // a block without a last expression cannot fail: the `catch` applies to the whole expression
    assert_eq!(e("f() catch { g(); } catch 0"), "(catch (catch (call f) {(call g)}) 0)");
    // across lines, as in a statement
    assert_eq!(body("x := f()\n    catch g()\n    catch 0"), "{(local None := x (catch (call f) (catch (call g) 0)))}");
}

/// `x->f(..)` moves `x` into `f` (D101); it binds like `.` and chains with it.
#[test]
fn move_calls() {
    assert_eq!(e("p->join()"), "(mvcall p join)");
    assert_eq!(e("a->f(1)->g().h()"), "(mcall (mvcall (mvcall a f 1) g) h)");
    assert_eq!(e("a.b->conv[u32](x)"), "(mvcall (. a b) conv::[u32] x)");
    assert_eq!(e("-a->f()"), "(neg (mvcall a f))");
    let errs = module_errors("u0 f() { p->len }");
    assert_eq!(errs[0], ("expected the arguments of `len` after `->len`".into(), "len".into()));
    let errs = module_errors("u0 f() { p->(1) }");
    assert_eq!(errs[0], ("expected the name of a function after `->`, found `(`".into(), "->".into()));
}

#[test]
fn paths_and_generic_arguments() {
    assert_eq!(e("io::println"), "io::println");
    assert_eq!(e("Color::Red"), "Color::Red");
    assert_eq!(e("Self::zero()"), "(call Self::zero)");
    // a single bracket argument is an index until the type checker knows what the name denotes (D70)
    assert_eq!(e("max[u32](3, 7)"), "(call (idx max u32) 3 7)");
    assert_eq!(e("max[u32]"), "(idx max u32)");
    assert_eq!(e("Pair[u32, u1](1, true)"), "(call Pair::[u32, u1] 1 true)");
    assert_eq!(e("f[?u32](none)"), "(call f::[?u32] none)");
    assert_eq!(e("f[[]u8]"), "f::[[]u8]");
    // a type inside of the argument may be what no expression can be
    assert_eq!(e("f[[?u8]](x)"), "(call f::[[?u8]] x)");
    assert_eq!(e("f[&[]u8, *?T]"), "f::[&[]u8, *?T]");
    assert_eq!(e("f[(u8, [u8], ?u8)]"), "f::[(u8, [u8], ?u8)]");
    assert_eq!(e("a[[b[?u8](x)][0]]"), "(idx a (idx [(call b::[?u8] x)] 0))");
    assert_eq!(expr_errors("a::").len(), 1);
}

#[test]
fn bracket_arguments_of_fields_and_methods() {
    // `x.f[i]` indexes a field, `x.m[T](..)` passes type arguments to a method
    assert_eq!(e("x.f[i]"), "(idx (. x f) i)");
    assert_eq!(e("x.m[u32](1)"), "(mcall x m::[u32] 1)");
    assert_eq!(e("x.m[*Node, &mut T]()"), "(mcall x m::[*Node, &mut T])");
    // `*mut T` is a type only; a single one is a type argument, not an index
    assert_eq!(e("new Pair[*mut Node](a, b)"), "(new (call Pair::[*mut Node] a b))");
    assert_eq!(e("(x.f[i])(1)"), "(call (paren (idx (. x f) i)) 1)");
}

#[test]
fn bracket_arguments_that_are_not_types() {
    // literals and their arithmetic are values given for const parameters (D164), see `tests::const_generics`
    assert_eq!(expr_errors("x.m[1 + 2](3)").len(), 0);
    assert_eq!(expr_errors("a[x.y, 2]").len(), 1);
    // a call with constant arguments is evaluated at compile time (D238), one with other arguments is no value
    assert_eq!(expr_errors("a[1, f(2)]").len(), 0);
    assert_eq!(expr_errors("a[1, f(x.y)]").len(), 1);
    assert_eq!(expr_errors("f()[u8, u1]").len(), 1);
}

#[test]
fn turbofish_is_rejected() {
    let errors = expr_errors("max::[u32](3, 7)");
    assert_eq!(errors.len(), 1);
    assert!(format!("{errors:?}").contains("write `f[T]`"), "{errors:?}");
}

#[test]
fn literals_and_primaries() {
    assert_eq!(e("42"), "42");
    assert_eq!(e("1.5"), "1.5");
    assert_eq!(e("'a'"), "'a'");
    assert_eq!(e("\"hi\""), "\"hi\"");
    assert_eq!(e("true && false"), "(&& true false)");
    assert_eq!(e("[1, 2, 3]"), "[1, 2, 3]");
    assert_eq!(e("[1, 2,]"), "[1, 2]");
    assert_eq!(e("[]"), "[]");
    assert_eq!(e("[0; 64]"), "[0; 64]");
    assert_eq!(e("some(5)"), "(some 5)");
    assert_eq!(e("none"), "none");
    assert_eq!(e("this.n"), "(. this n)");
    assert_eq!(e("typeof(1u8 + 2)"), "(typeof (+ 1 2))");
    assert_eq!(e("sizeof(u64)"), "(sizeof u64)");
    assert_eq!(e("sizeof([u8; 4])"), "(sizeof [u8; 4])");
    let (expr, _) = parse_expr("7u8");
    assert_eq!(
        expr.unwrap().kind,
        ExprKind::Lit(Lit::Int { value: 7, suffix: Some(crate::passes::lexer::IntSuffix::U8) })
    );
}

#[test]
fn new_expressions_and_the_buffer_rule() {
    assert_eq!(e("new Point(1, 2)"), "(new (call Point 1 2))");
    assert_eq!(e("new u32(5)"), "(new (call u32 5))");
    assert_eq!(e("new [u32]"), "(newbuf u32)");
    assert_eq!(e("new [Point]"), "(newbuf Point)");
    assert_eq!(e("new [*Node]"), "(newbuf *Node)");
    assert_eq!(e("new [?*Node]"), "(newbuf ?*Node)");
    assert_eq!(e("new [[]u8]"), "(newbuf []u8)");
    assert_eq!(e("new [[f32; 4]]"), "(newbuf [f32; 4])");
    assert_eq!(e("new [Pair[u32, u1]]"), "(newbuf Pair[u32, u1])");
    assert_eq!(e("new [geo::Point]"), "(newbuf geo::Point)");
    assert_eq!(e("new [fn u32 (u32)]"), "(newbuf fn u32 (u32))");
    assert_eq!(e("new [Self]"), "(newbuf Self)");
    // lists
    assert_eq!(e("new [x]"), "(new [x])");
    assert_eq!(e("new [*p]"), "(new [(deref p)])");
    assert_eq!(e("new [&x]"), "(new [(& x)])");
    assert_eq!(e("new [a, b]"), "(new [a, b])");
    assert_eq!(e("new [A, B]"), "(new [A, B])");
    assert_eq!(e("new [0; n]"), "(new [0; n])");
    assert_eq!(e("new [x; n]"), "(new [x; n])");
    assert_eq!(e("new [Point(1, 2)]"), "(new [(call Point 1 2)])");
    assert_eq!(e("new []"), "(new [])");
    assert_eq!(e("new ([0u8; 64])"), "(new (paren [0; 64]))");
}

#[test]
fn oof_expressions() {
    assert_eq!(e("oof::E"), "(oof ::E)");
    assert_eq!(e("oof::IoErr::DENIED"), "(oof ::IoErr::DENIED)");
    assert_eq!(e("oof::MathErr::DIV_ZERO!!"), "(oof!! ::MathErr::DIV_ZERO)");
    assert_eq!(e("oof::At(1, line: x)"), "(oof ::At(1, x))");
    assert_eq!(e("oof::E::At(1)!!"), "(oof!! ::E::At(1))");
    assert_eq!(e("oof e"), "(oof e)");
    assert_eq!(e("oof e!!"), "(oof!! e)");
    assert_eq!(e("oof a + b!!"), "(oof!! (+ a b))");
    assert_eq!(e("oof f()!!!!"), "(oof!! (abort (call f)))");
    assert_eq!(e("oof x?!!!"), "(oof!! (unwrap x))");
    assert_eq!(e("oof f()!!.x"), "(oof (. (abort (call f)) x))");
    assert_eq!(e("opt else oof::MISSING"), "(else opt (oof ::MISSING))");
    let (expr, _) = parse_expr("oof a + b!!");
    let expr = expr.unwrap();
    assert_eq!(expr.span, Span::new(0, 11));
    let ExprKind::Oof { error: OofTarget::Value(v), .. } = expr.kind else { panic!() };
    assert_eq!(v.span, Span::new(4, 9));
}

#[test]
fn jump_expressions() {
    assert_eq!(e("return"), "(return _)");
    assert_eq!(e("return a + b"), "(return (+ a b))");
    assert_eq!(e("break"), "(break _)");
    assert_eq!(e("break x"), "(break x)");
    assert_eq!(e("continue"), "(continue)");
    assert_eq!(e("opt else return 0"), "(else opt (return 0))");
    assert_eq!(e("list.head else return"), "(else (. list head) (return _))");
}

#[test]
fn lambdas() {
    assert_eq!(e("() => 11"), "(lambda () 11)");
    assert_eq!(e("(a) => a"), "(lambda (_ a) a)");
    assert_eq!(e("(a, b) => a < b"), "(lambda (_ a, _ b) (< a b))");
    assert_eq!(e("(u32 a, mut u32 b,) => a + b"), "(lambda (u32 a, mut u32 b) (+ a b))");
    assert_eq!(e("(mut a, &Item b) => a"), "(lambda (mut _ a, &Item b) a)");
    assert_eq!(e("(fn u32 (u32) f, ?u8 x) => f"), "(lambda (fn u32 (u32) f, ?u8 x) f)");
    assert_eq!(e("() => { log(1); 2 }"), "(lambda () {(call log 1); tail 2})");
    assert_eq!(e("(x) => (y) => x"), "(lambda (_ x) (lambda (_ y) x))");
    // the body extends as far to the right as an expression does
    assert_eq!(e("(a) => a = b + 1"), "(lambda (_ a) (= a (+ b 1)))");
    assert_eq!(e("f((a) => a + 1, 2)"), "(call f (lambda (_ a) (+ a 1)) 2)");
    assert_eq!(e("g(&mut v, (a, b) => a.k < b.k)"), "(call g (&mut v) (lambda (_ a, _ b) (< (. a k) (. b k))))");
    // without `=>` after the matching `)`, parentheses are a parenthesised expression
    assert_eq!(e("(a) + 1"), "(+ (paren a) 1)");
    assert_eq!(e("((a) => a)(1)"), "(call (paren (lambda (_ a) a)) 1)");
    assert_eq!(e("f((a), (b))"), "(call f (paren a) (paren b))");
    assert_eq!(e("(f(a, (b)))"), "(paren (call f a (paren b)))");
}

#[test]
fn lambdas_in_match_arms() {
    assert_eq!(e("match k { p => (x) => x + 1, _ => g }"), "(match k (p => (lambda (_ x) (+ x 1))) (_ => g))");
    // the `=>` after a guard ends the guard; inside brackets, `(..) =>` is a lambda again
    assert_eq!(e("match k { p if (a || b) => 1 }"), "(match k (p if (paren (|| a b)) => 1))");
    assert_eq!(e("match k { p if a && (b) => 1 }"), "(match k (p if (&& a (paren b)) => 1))");
    assert_eq!(e("match k { p if f((a) => a) => 1 }"), "(match k (p if (call f (lambda (_ a) a)) => 1))");
}

/// D-2026-12-22h: `x => e` is the lambda `(x) => e` with one untyped parameter, except where `=>` ends the
/// expression (a guard, the head of `if`/`while`/`for`, a clause before a body `=> e`).
#[test]
fn bare_lambda_parameters() {
    let same = |bare: &str, parens: &str| assert_eq!(e(bare), e(parens), "{bare}");
    same("x => x + 1", "(x) => x + 1");
    same("f(a, x => x + 1)", "f(a, (x) => x + 1)");
    assert_eq!(body("g := x => x * 2\nh()"), body("g := (x) => x * 2\nh()"));
    same("each(&xs, x => total += x)", "each(&xs, (x) => total += x)");
    // chained: the body extends as far as an expression does, so the second arrow starts a lambda in the body
    same("x => y => x + y", "(x) => (y) => x + y");
    same("match k { p => x => x + 1, _ => g }", "match k { p => (x) => x + 1, _ => g }");
    // in a head, `=>` starts the body; inside brackets a bare lambda is one again
    same("if c => x => x else => y", "if c { (x) => x } else { y }");
    same("for v in xs => v", "for v in xs { v }");
    same("while ok => f(x => x)", "while ok { f((x) => x) }");
    same("if f(x => x) => 1 else => 2", "if f((x) => x) { 1 } else { 2 }");
    same("match k { p if a => 1 }", "match k { p if a => 1 }");
    assert_eq!(e("match k { p if a => 1 }"), "(match k (p if a => 1))");
    assert_eq!(fn_bodies("u32 inc(u32 x) ensure inc > x => x + 1"), fn_bodies("u32 inc(u32 x) ensure inc > x { x + 1 }"));
    // the parameter keeps its span
    let src = "f(item => item)";
    let (expr, _) = parse_expr(src);
    let ExprKind::Call { args, .. } = &expr.unwrap().kind else { panic!("a call") };
    let ExprKind::Lambda { params, .. } = &args[0].value.kind else { panic!("a lambda") };
    assert_eq!(&src[params[0].span.lo..params[0].span.hi], "item");
}

#[test]
fn old_fn_lambdas_are_rejected() {
    let hint = "expected expression, found `fn`; lambdas are written `(params) => body`";
    assert_eq!(expr_errors("fn u32 (u32 a) { a }"), [(hint.to_string(), "fn".to_string())]);
    assert_eq!(expr_errors("fn { }")[0].0, hint);
    assert_eq!(module_errors("u0 f() { g(fn { }) }")[0].0, hint);
}

// ------------------------------------------------------------------------------------------------
// Block-like expressions
// ------------------------------------------------------------------------------------------------

#[test]
fn if_expressions_and_conditions() {
    assert_eq!(e("if a { 1 } else { 2 }"), "(if a {tail 1} {tail 2})");
    assert_eq!(e("if a { 1 } else if b { 2 } else { 3 }"), "(if a {tail 1} (if b {tail 2} {tail 3}))");
    assert_eq!(e("if a {}"), "(if a {} _)");
    assert_eq!(e("if x == y {}"), "(if (== x y) {} _)");
    assert_eq!(e("if x { }"), "(if x {} _)");
    assert_eq!(e("if f() catch { false } { }"), "(if (catch (call f) {tail false}) {} _)");
    assert_eq!(e("if some(x) = cache.lookup(k) { }"), "(if (let some(x) (mcall cache lookup k)) {} _)");
    assert_eq!(e("if Shape::Circle(r) = s { }"), "(if (let Shape::Circle(r) s) {} _)");
    assert_eq!(e("if some(mut first) = this.head { }"), "(if (let some(mut first) (. this head)) {} _)");
    assert_eq!(e("if none = x { }"), "(if (let none x) {} _)");
    assert_eq!(e("if x = 5 { }"), "(if (let x 5) {} _)");
    assert_eq!(e("if a.b = 5 { }"), "(if (= (. a b) 5) {} _)");
    assert_eq!(e("if n > 0 && m < 1 { }"), "(if (&& (> n 0) (< m 1)) {} _)");
    assert_eq!(e("if 1..=3 = n { }"), "(if (let 1..=3 n) {} _)");
}

/// D-2026-12-13d: the branch after `else` may be any expression without braces; it extends as far as an expression
/// does. Braces stay required after the conditions, and `else` after the block of an `if` belongs to the `if`.
#[test]
fn else_without_braces() {
    assert_eq!(e("if c { 1 } else 2"), "(if c {tail 1} 2)");
    assert_eq!(e("if c { 1 } else 2 + 3"), "(if c {tail 1} (+ 2 3))");
    assert_eq!(e("if c { 1 } else return x"), "(if c {tail 1} (return x))");
    assert_eq!(e("if c { 1 } else oof::Missing"), "(if c {tail 1} (oof ::Missing))");
    assert_eq!(e("if c { 1 } else if d { 2 } else 3"), "(if c {tail 1} (if d {tail 2} 3))");
    assert_eq!(e("if some(x) = o { x } else 0"), "(if (let some(x) o) {tail x} 0)");
    assert_eq!(e("if c { a } else o else v"), "(if c {tail a} (else o v))");
    assert_eq!(e("if c { a } else f() catch 0"), "(if c {tail a} (catch (call f) 0))");
    assert_eq!(e("x + if c { 1 } else 2"), "(+ x (if c {tail 1} 2))");
    // the block form is unchanged: operators after it continue the expression
    assert_eq!(e("x + if c { 1 } else { 2 } + 3"), "(+ (+ x (if c {tail 1} {tail 2})) 3)");
    // as a statement it ends at the line break or `;`
    assert_eq!(body("x := if c { 1 } else 2\ny()"), "{(local None := x (if c {tail 1} 2)); tail (call y)}");
    assert_eq!(body("if c { a() } else return 1\nb()"), "{(if c {tail (call a)} (return 1)) nosemi; tail (call b)}");
    assert_eq!(body("if c { a() } else b();"), "{(if c {tail (call a)} (call b))}");
    assert_eq!(body("loop { if c { a() } else break }"), "{tail (loop {tail (if c {tail (call a)} (break _))})}");
    assert_eq!(e("match x { 1 => if c { a } else b, _ => d }"), "(match x (1 => (if c {tail a} b)) (_ => d))");
    let errs = module_errors("u0 f() { if c { a() } else b() d() }");
    assert_eq!(errs[0].0, "expected `;` or a line break, found identifier `d`", "{errs:?}");
    let errs = module_errors("u0 f() { match x { 1 => if c { a } else b _ => d } }");
    assert!(!errs.is_empty());
    // braces stay required after the condition
    let (_, errors) = parse_module("u0 f() { if c return 1 }");
    assert_eq!(errors[0].msg, "expected `{` or `=>` after the condition of `if`, found keyword `return`");
    assert_eq!(errors[0].labels[0].1, "the branch of this `if` needs braces or `=>`");
    assert!(errors[0].notes.iter().any(|n| n.contains("only the branch after `else`")), "{errors:?}");
    let (_, errors) = parse_module("u0 f() { x := if c { 1 } else if d 2 else 3 }");
    assert_eq!(errors[0].msg, "expected `{` or `=>` after the condition of `if`, found integer literal");
}

/// The rendered bodies of the functions of the module `src`, in order.
#[track_caller]
fn fn_bodies(src: &str) -> Vec<String> {
    let module = m(src);
    let bodies = module.items.iter().filter_map(|i| match &i.kind {
        ItemKind::Fn(f) => f.body.as_ref().map(block_sx),
        _ => None,
    });
    bodies.collect()
}

/// D-2026-12-22c: `=> expr` is exactly the block `{ expr }` wherever a body follows: the trees are the same.
#[test]
fn arrow_bodies_are_blocks() {
    let same = |arrow: &str, braces: &str| assert_eq!(e(arrow), e(braces), "{arrow}");
    same("if c => 1 else => 2", "if c { 1 } else { 2 }");
    same("if c => 1 else if d => 2 else => 3", "if c { 1 } else if d { 2 } else { 3 }");
    same("if c => 1 else 2", "if c { 1 } else 2");
    same("while c => i += 1", "while c { i += 1 }");
    same("while c ensure i <= 5 => i += 1", "while c ensure i <= 5 { i += 1 }");
    same("while some(x) = it.next() => s += x", "while some(x) = it.next() { s += x }");
    same("for i in 0..n => s += i", "for i in 0..n { s += i }");
    same("for (k, v) in m => s += v", "for (k, v) in m { s += v }");
    same("loop => break", "loop { break }");
    // a dangling `else` belongs to the innermost `if`
    same("if a => if b => x else => y else => z", "if a { if b { x } else { y } } else { z }");
    // inside the branch `if c => a`, `else` is the `if`'s, not `a else b`; elsewhere it is the operator
    same("if c => o else => v", "if c { o } else { v }");
    same("while c => o else v", "while c { o else v }");
    same("if c => (o else v) else => w", "if c { (o else v) } else { w }");
    // a parenthesized condition is no lambda, a lambda in the body is one
    same("if (a || b) => 1 else => 2", "if (a || b) { 1 } else { 2 }");
    same("if c => (x) => x else => (y) => y", "if c { (x) => x } else { (y) => y }");
    same("f((x) => if x => 1 else => 2)", "f((x) => if x { 1 } else { 2 })");
    same("match x { 1 => if c => a else => b, _ => d }", "match x { 1 => if c { a } else { b }, _ => d }");
    same("match x { 1 => while c => a(), _ => d }", "match x { 1 => while c { a() }, _ => d }");
    // function bodies, also after a postcondition, a measure and on methods
    let arrow = "f32 div(f32 a, f32 b) => a / b\nu32 inc(u32 x) ensure inc > x => x + 1\nu32 g(u32 n) decreases n => n\n\
                 impl P { u32 .get() => this.x }";
    let braces = "f32 div(f32 a, f32 b) { a / b }\nu32 inc(u32 x) ensure inc > x { x + 1 }\nu32 g(u32 n) decreases n { n }\n\
                  impl P { u32 .get() { this.x } }";
    assert_eq!(fn_bodies(arrow), fn_bodies(braces));
    assert_eq!(fn_bodies(arrow).len(), 3, "the method is inside the impl");
}

/// A body `=> expr` ends where an expression statement ends: at the line break or `;`.
#[test]
fn arrow_bodies_end_like_expressions() {
    assert_eq!(body("while c => i += 1\ny()"), body("while c { i += 1 }\ny()"));
    assert_eq!(body("if c => a() else => b()\ny()"), "{(if c {tail (call a)} {tail (call b)}) nosemi; tail (call y)}");
    assert_eq!(body("if c => a()\nelse => b()"), body("if c { a() }\nelse { b() }"));
    assert_eq!(body("for i in r => a(i); b()"), body("for i in r { a(i) }; b()"));
    assert_eq!(fn_bodies("u32 f() => 1\nu32 g() => 2;\nu8 main() { 0 }").len(), 3);
    let errs = module_errors("u0 f() { while c => a() b() }");
    assert_eq!(errs[0].0, "expected `;` or a line break, found identifier `b`", "{errs:?}");
    let errs = module_errors("u32 f() => 1 u32 g() => 2");
    assert!(!errs.is_empty());
    let errs = module_errors("u0 f() { if c => }");
    assert!(errs[0].0.starts_with("expected expression"), "{errs:?}");
    // the spans of the expression are its own
    let src = "u32 f(u32 x) => x + 1";
    let module = m(src);
    let ItemKind::Fn(f) = &module.items[0].kind else { unreachable!() };
    let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
    assert_eq!(&src[tail.span.lo..tail.span.hi], "x + 1");
}

#[test]
fn loops() {
    assert_eq!(e("loop { break 1; }"), "(loop {(break 1)})");
    assert_eq!(e("while n > 0 { n -= 1; }"), "(while (> n 0) {(-= n 1)})");
    assert_eq!(e("while some(n) = stack.pop() { }"), "(while (let some(n) (mcall stack pop)) {})");
    assert_eq!(e("for i in 0..n { }"), "(for i (.. 0 n) {})");
    assert_eq!(e("for i in 0.. { }"), "(for i (.. 0 _) {})");
    assert_eq!(e("for x in &a { }"), "(for x (& a) {})");
    assert_eq!(e("for mut x in xs { }"), "(for mut x xs {})");
    assert_eq!(e("for u32 x in xs { }"), "(for u32 x xs {})");
    assert_eq!(e("for &mut *Node n in &mut nodes { }"), "(for &mut *Node n (&mut nodes) {})");
    assert_eq!(e("for mut Point p in ps { }"), "(for mut Point p ps {})");
    // D94: `&x` / `&mut x` link to the elements; `&` followed by a type is a type
    assert_eq!(e("for &x in xs { }"), "(for & x xs {})");
    assert_eq!(e("for &mut x in self.items { }"), "(for &mut x (. self items) {})");
    assert_eq!(e("for &mut Node n in nodes { }"), "(for &mut Node n nodes {})");
}

#[test]
fn match_expressions_and_patterns() {
    assert_eq!(
        e("match *s { Shape::Circle(r) => 3 * r, Shape::Rect(w, h) => w * h, Shape::Empty => 0, }"),
        "(match (deref s) (Shape::Circle(r) => (* 3 r)) (Shape::Rect(w, h) => (* w h)) (Shape::Empty => 0))"
    );
    assert_eq!(
        e("match n { 0 => \"zero\", x if x % 2 == 0 => \"even\", _ => \"odd\" }"),
        "(match n (0 => \"zero\") (x if (== (% x 2) 0) => \"even\") (_ => \"odd\"))"
    );
    // block-like arm bodies need no comma
    assert_eq!(
        e("match x { some(n) => { keep(n) } none => {} }"),
        "(match x (some(n) => {tail (call keep n)}) (none => {}))"
    );
    assert_eq!(e("match x { _ => if c { 1 } else { 2 }, }"), "(match x (_ => (if c {tail 1} {tail 2})))");
    assert_eq!(e("match c { 'a'..='z' => 1, 'A'..='Z' => 2 }"), "(match c ('a'..='z' => 1) ('A'..='Z' => 2))");
    assert_eq!(e("match c { -5..-1 => 1, -7 => 2 }"), "(match c (-5..-1 => 1) (-7 => 2))");
    assert_eq!(e("match c { true => 1, false => 2 }"), "(match c (true => 1) (false => 2))");
    assert_eq!(
        e("match e { IoErr::DENIED | IoErr::BROKEN_PIPE => 1, (x) => 2 }"),
        "(match e (IoErr::DENIED | IoErr::BROKEN_PIPE => 1) (x => 2))"
    );
    // constants, also as the bounds of ranges
    assert_eq!(
        e("match n { codes::DENIED..=i64::MAX => 1, 0..LIMIT => 2, LIMIT..=9 => 3, LIMIT => 4 }"),
        "(match n (codes::DENIED..=i64::MAX => 1) (0..LIMIT => 2) (LIMIT..=9 => 3) (LIMIT => 4))"
    );
    assert_eq!(e("match n { some((LOW..HIGH, _)) => 1 }"), "(match n (some((LOW..HIGH, _)) => 1))");
    assert_eq!(e("match v { Self::V(_, mut y) => y }"), "(match v (Self::V(_, mut y) => y))");
    assert_eq!(e("match v { some(some(x)) => x }"), "(match v (some(some(x)) => x))");
    assert_eq!(e("match v { }"), "(match v )");
    // a variant named without its enum (D116)
    assert_eq!(e("match v { Some(x) => x, None => 0 }"), "(match v (Some(x) => x) (None => 0))");
    assert_eq!(e("match v { _ => return, }"), "(match v (_ => (return _)))");
}

/// D249: type patterns `T name` match the members of error unions; a union type may have `[T]` members.
#[test]
fn type_patterns_and_union_members() {
    assert_eq!(
        e("match e { [char] msg => 1, u32 _ => 2, io::Err mut x => 3, Box[u8] b | u8 c => 4 }"),
        "(match e (<[char]> msg => 1) (<u32> _ => 2) (<io::Err> mut x => 3) (<Box[u8]> b | <u8> c => 4))"
    );
    // a name alone stays a binding, a path alone a variant
    assert_eq!(e("match e { x => 1, E::V => 2 }"), "(match e (x => 1) (E::V => 2))");
    assert_eq!(t("[char] | u32 | E"), "[char] | u32 | E");
    assert_eq!(t("u32 | [u8; 4]"), "u32 | [u8; 4]");
}

#[test]
fn tuples() {
    // types: `(T)` is `T`; a tuple return type of a function type comes before the parameters
    assert_eq!(t("(u32, u1)"), "(u32, u1)");
    assert_eq!(t("(u8)"), "u8");
    assert_eq!(t("((u8, char), [u8], )"), "((u8, char), [u8])");
    assert_eq!(t("?&(u8, u8)"), "?&(u8, u8)");
    assert_eq!(t("fn (u32, u1) (u32)"), "fn (u32, u1) (u32)");
    assert_eq!(t("fn (u32)"), "fn u0 (u32)");
    // values and elements: `t.0.1` is two element accesses
    assert_eq!(e("(1, a)"), "(tuple 1 a)");
    assert_eq!(e("(1, (2, 3),)"), "(tuple 1 (tuple 2 3))");
    assert_eq!(e("(a)"), "(paren a)");
    assert_eq!(e("t.0.1"), "(. (. t 0) 1)");
    assert_eq!(e("t.1 + 0.5"), "(+ (. t 1) 0.5)");
    // patterns, unpacking `for` targets, declarations and functions with tuple types
    assert_eq!(e("match t { (1, _) => a, ((x, y), z) => b }"), "(match t ((1, _) => a) (((x, y), z) => b))");
    assert_eq!(e("for (a, _, mut c) in xs { }"), "(for (a, _, Mut c) xs {})");
    assert_eq!(e("for &(a, b) in xs { }"), "(for & (a, b) xs {})");
    assert_eq!(e("for &mut (a, ..) in xs { }"), "(for &mut (a, ..) xs {})");
    assert_eq!(body("(u8, u1) p = (1, true)"), "{(local None (u8, u1) p (tuple 1 true))}");
    assert_eq!(body("(a + b).f()"), "{tail (mcall (paren (+ a b)) f)}");
    // a `(` on a new line after a field access starts a new statement, not a method call
    assert_eq!(body("x = p.f\n(u8, u1) q = (1, true)"), "{(= x (. p f)) nosemi; (local None (u8, u1) q (tuple 1 true))}");
    let module = m("(u32, u1) divmod(u32 a, u32 b) { (a / b, a % b == 0) }");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(ty_str(&f.sig.ret), "(u32, u1)");
}

#[test]
fn tuple_errors() {
    assert_eq!(expr_errors("(1,)"), vec![("a tuple has at least two elements".into(), "(1,)".into())]);
    assert_eq!(parse_type("()").1[0].msg, "`()` is not a type: the type without values is `u0`");
    assert_eq!(expr_errors("match t { () => 1 }")[0].0, "`()` is not a pattern");
}

#[test]
fn pattern_errors() {
    assert_eq!(expr_errors("match v { 1.5 => 1 }")[0].0, "expected pattern, found floating point literal");
    assert_eq!(expr_errors("match v { -'a' => 1 }")[0].0, "expected integer literal, found character literal");
    let negated = ("a constant in a pattern cannot be negated".to_string(), "-LIMIT".to_string());
    assert_eq!(expr_errors("match v { -LIMIT => 1 }"), [negated]);
    // after an error in one arm, the following arms are still parsed
    let (expr, errors) = parse_expr("match v { 1.5 => 1, y => 2 }");
    assert_eq!(errors.len(), 1);
    let ExprKind::Match { arms, .. } = expr.unwrap().kind else { panic!() };
    assert_eq!(arms.len(), 1);
}

/// D232: `spawn` is a contextual keyword after `thread::` and `.`; the call form evaluates every part but literals,
/// paths and links to named places into hidden locals before the spawn.
#[test]
fn spawn_forms() {
    assert_eq!(e("tp.spawn { 1 }"), "(spawn-on tp {tail 1})");
    assert_eq!(e("thread::spawn f(x, &a.b, 1, a[..])"), "(spawn {tail (call f x (& (. a b)) 1 (idx a (.. _ _)))})");
    assert_eq!(
        e("thread::spawn f(g(x))"),
        "{(local None := spawn#0 (call g x)); tail (spawn {tail (call f spawn#0)})}"
    );
    assert_eq!(e("ts.spawn make().run(y)"), "{(local None := spawn#0 (call make)); tail (spawn-on ts {tail (mcall spawn#0 run y)})}");
    // elsewhere `spawn` is a name
    assert_eq!(e("cmd.spawn()"), "(mcall cmd spawn)");
    assert_eq!(e("process::spawn(a)"), "(call process::spawn a)");
    assert_eq!(e("spawn + 1"), "(+ spawn 1)");
    assert_eq!(expr_errors("thread::spawn x + 1")[0].0, "`spawn` must be followed by a block or a call");
}

/// D232: a bare `spawn` and a `context` block are errors with the fix `thread::spawn`, read as that.
#[test]
fn bare_spawn_and_context_blocks_are_replaced() {
    let src = "u8 main() { f := spawn { 1 }\n f->join() }";
    let errors = parse_module(src).1;
    assert_eq!(errors[0].msg, "`spawn` needs to say what it starts: write `thread::spawn`");
    assert_eq!(errors[0].fixes[0].apply(src), "u8 main() { f := thread::spawn { 1 }\n f->join() }");
    let src = "u8 main() { f := context { 1 }\n f->join() }";
    let errors = parse_module(src).1;
    assert_eq!(errors[0].msg, "`context` blocks are replaced by `thread::spawn { .. }`");
    assert_eq!(errors[0].fixes[0].apply(src), "use std.thread\nu8 main() { f := thread::spawn { 1 }\n f->join() }");
    let src = "use std.thread\nu8 main() { f := context { 1 }\n f->join() }";
    let errors = parse_module(src).1;
    assert_eq!(errors[0].fixes[0].apply(src), "use std.thread\nu8 main() { f := thread::spawn { 1 }\n f->join() }");
}

#[test]
fn lock_context_and_unsafe_blocks() {
    assert_eq!(e("lock buffer as mut v { v.len = 0; }"), "(lock buffer as mut v {(= (. v len) 0)})");
    assert_eq!(e("lock list.head as r { }"), "(lock (. list head) as r {})");
    assert_eq!(e("lock a as x, *b as mut y { }"), "(lock a as x, (deref b) as mut y {})");
    assert_eq!(e("thread::spawn { f() }"), "(spawn {tail (call f)})");
    assert!(!expr_errors("lock a { }").is_empty());
    assert_eq!(e("unsafe { *p }"), "(unsafe {tail (deref p)})");
}

#[test]
fn block_like_expressions_continue_in_operand_position() {
    assert_eq!(e("x + if c { 1 } else { 2 }"), "(+ x (if c {tail 1} {tail 2}))");
    assert_eq!(e("{ 1 } + 2"), "(+ {tail 1} 2)");
}

// ------------------------------------------------------------------------------------------------
// Types
// ------------------------------------------------------------------------------------------------

#[test]
fn types() {
    assert_eq!(t("u32"), "u32");
    assert_eq!(t("geo::Point"), "geo::Point");
    assert_eq!(t("Pair[u32, Vec[u1]]"), "Pair[u32, Vec[u1]]");
    assert_eq!(t("Self"), "Self");
    assert_eq!(t("?*Node"), "?*Node");
    assert_eq!(t("?&mut Node"), "?&mut Node");
    assert_eq!(t("&Point"), "&Point");
    assert_eq!(t("&&Point"), "&&Point");
    assert_eq!(t("[]mut u8"), "[]mut u8");
    assert_eq!(t("[]char"), "[]char");
    assert_eq!(t("[u32]"), "[u32]");
    assert_eq!(t("#u8"), "#u8");
    assert_eq!(t("#mut u8"), "#mut u8");
    assert_eq!(t("[u8; 64]"), "[u8; 64]");
    assert_eq!(t("[[f32; 4]; 4]"), "[[f32; 4]; 4]");
    assert_eq!(t("fn u32 (u32, u32) !MathErr"), "fn u32 (u32, u32) !MathErr");
    assert_eq!(t("fn u32 (u32) !IoErr | ParseErr"), "fn u32 (u32) !IoErr | ParseErr");
    assert_eq!(t("fn u32 (u32) !all"), "fn u32 (u32) !all");
    assert_eq!(t("fn u32 (u32) !empty"), "fn u32 (u32) !empty");
    assert_eq!(t("fn ()"), "fn u0 ()");
    assert_eq!(t("unsafe fn (#char)"), "unsafe fn u0 (#char)");
    assert_eq!(t("?fn u1 (&Item, &Item)"), "?fn u1 (&Item, &Item)");
    assert_eq!(t("[u8; N * 2]"), "[u8; (* N 2)]");
    assert_eq!(t("&sync Node"), "&sync Node");
    assert_eq!(t("*sync Node"), "*sync Node");
    assert_eq!(t("?&sync T"), "?&sync T");
    assert_eq!(t("sync [i32; 4]"), "sync [i32; 4]");
    assert_eq!(t("sync"), "sync");
    assert_eq!(t("Vec[sync]"), "Vec[sync]");
    // capability qualifiers (D170)
    assert_eq!(t("@nowait fn u0 (u8)"), "@nowait fn u0 (u8)");
    assert_eq!(t("@nowait @noalloc unsafe fn (#u8)"), "@nowait @noalloc unsafe fn u0 (#u8)");
    assert_eq!(t("?@nopanic fn u1 (u32)"), "?@nopanic fn u1 (u32)");
}

/// Capability attributes right before `fn` qualify the function type the declaration starts with (D170); other
/// attributes, and capabilities not followed by `fn`, belong to the item.
#[test]
fn capability_qualifiers_of_function_types() {
    let item = only_item("@nowait fn u0 (u8) handler = f");
    assert!(item.attrs.is_empty());
    let ItemKind::Static(s) = item.kind else { panic!() };
    assert_eq!(ty_str(&s.ty), "@nowait fn u0 (u8)");
    let item = only_item("@tls @nopanic fn u0 () cb = f");
    assert_eq!(item.attrs.iter().map(|a| a.name.name.as_str()).collect::<Vec<_>>(), ["tls"]);
    let ItemKind::Fn(f) = only_item("@nowait u0 run(@nowait fn u0 (u8) f, fn () g) { f(1) }").kind else { panic!() };
    assert_eq!(ty_str(&f.sig.params[0].ty), "@nowait fn u0 (u8)");
    assert_eq!(ty_str(&f.sig.params[1].ty), "fn u0 ()");
    let item = only_item("@nowait u0 run() {}");
    assert_eq!(item.attrs[0].name.name, "nowait");
    assert_eq!(body("@noalloc fn u0 () cb = f;"), "{(local None @noalloc fn u0 () cb f)}");
    let ItemKind::Fn(f) = only_item("@nowait (fn u0 ()) pick() { g }").kind else { panic!() };
    assert_eq!(ty_str(&f.sig.ret), "fn u0 ()");
    let errs = module_errors("@nowait(x) u0 run() {}");
    assert_eq!(errs[0].0, "`@nowait` takes no arguments");
    // another attribute before a parameter is an attribute of the parameter (D239), not of its type
    let ItemKind::Fn(f) = only_item("u0 run(@static fn u0 () f) {}").kind else { panic!() };
    assert_eq!(f.sig.params[0].attrs[0].name.name, "static");
    assert_eq!(ty_str(&f.sig.params[0].ty), "fn u0 ()");
}

#[test]
fn bracketed_types_after_sigils() {
    let ty = parse_type("*mut ?*Node").0.unwrap();
    let TypeKind::Owner { mutable: true, target } = &ty.kind else { panic!("{ty:?}") };
    assert!(matches!(&target.kind, TypeKind::Optional(t) if matches!(t.kind, TypeKind::Owner { mutable: false, .. })));
    let ty = parse_type("*[u8; 64]").0.unwrap();
    assert!(matches!(&ty.kind, TypeKind::Owner { target: inner, .. } if matches!(inner.kind, TypeKind::Array { .. })));
    let ty = parse_type("&[u8; 4]").0.unwrap();
    assert!(matches!(&ty.kind, TypeKind::Link { mutable: false, target } if matches!(target.kind, TypeKind::Array { .. })));
    let ty = parse_type("&mut [u8; 4]").0.unwrap();
    assert!(matches!(&ty.kind, TypeKind::Link { mutable: true, .. }));
    let ty = parse_type("[u32]").0.unwrap();
    assert!(matches!(ty.kind, TypeKind::Buffer(_)));
    // the omitted return type of a function type is an empty-span `u0`
    let ty = parse_type("fn ()").0.unwrap();
    let TypeKind::Fn { ret, .. } = ty.kind else { panic!() };
    assert_eq!(ret.span, Span::new(2, 2));
}

#[test]
fn type_errors() {
    let (_, errors) = parse_type("*[u8]");
    assert_eq!(errors[0].msg, "a growable array is written `[T]` (it owns its elements without `*`)");
    assert_eq!(errors[0].span, Span::new(0, 5));
    assert!(parse_type("*[u8; 4]").1.is_empty());
    assert_eq!(parse_type("unsafe u8").1[0].msg, "expected `fn`, found identifier `u8`");
    assert_eq!(parse_type("3").1[0].msg, "expected type, found integer literal");
    assert_eq!(parse_type("u32 x").1[0].msg, "expected end of input, found identifier `x`");
}

#[test]
fn type_spans() {
    let ty = parse_type("?[]mut u8").0.unwrap();
    assert_eq!(ty.span, Span::new(0, 9));
    let TypeKind::Optional(inner) = ty.kind else { panic!() };
    assert_eq!(inner.span, Span::new(1, 9));
}

// ------------------------------------------------------------------------------------------------
// Statements and blocks
// ------------------------------------------------------------------------------------------------

#[test]
fn typed_declarations() {
    assert_eq!(body("u32 x = 1;"), "{(local None u32 x 1)}");
    assert_eq!(body("mut u8 y = 42;"), "{(local Mut u8 y 42)}");
    assert_eq!(body("u32 z;"), "{(local None u32 z _)}");
    assert_eq!(body("&mut Node t = &mut *node;"), "{(local None &mut Node t (&mut (deref node)))}");
    assert_eq!(body("[u32; 3] a = [1, 2, 3];"), "{(local None [u32; 3] a [1, 2, 3])}");
    assert_eq!(body("?*Node n = none;"), "{(local None ?*Node n none)}");
    assert_eq!(body("[char] s = f();"), "{(local None [char] s (call f))}");
    assert_eq!(body("#u8 p = s as #u8;"), "{(local None #u8 p (as s #u8))}");
    assert_eq!(body("Pair[u32, u1] p = Pair(1, true);"), "{(local None Pair[u32, u1] p (call Pair 1 true))}");
    assert_eq!(body("geo::Point p;"), "{(local None geo::Point p _)}");
    assert_eq!(body("fn u0 () hello = () => {};"), "{(local None fn u0 () hello (lambda () {}))}");
    assert_eq!(body("unsafe fn () cb = f;"), "{(local None unsafe fn u0 () cb f)}");
    assert_eq!(body("mut &mut ?*Tree slot = root;"), "{(local Mut &mut ?*Tree slot root)}");
}

/// `T x := e` is a typed declaration with an empty condition: the same as `T x = e`, for every form of type.
#[test]
fn typed_walrus_declarations() {
    for (src, expected) in [
        ("u32 n := 4;", "{(local None u32 n 4)}"),
        ("u32 n := 4\nn", "{(local None u32 n 4); tail n}"),
        ("mut u8 y := 42;", "{(local Mut u8 y 42)}"),
        ("sync u32 x := 3;", "{(local Sync u32 x 3)}"),
        ("?#mut u8 r := unsafe heap::find(16, 4);", "{(local None ?#mut u8 r (unsafe (call heap::find 16 4)))}"),
        ("?*Node n := none;", "{(local None ?*Node n none)}"),
        ("#own u8 p := q;", "{(local None #own u8 p q)}"),
        ("#u8 p := s as #u8;", "{(local None #u8 p (as s #u8))}"),
        ("&mut Node t := &mut *node;", "{(local None &mut Node t (&mut (deref node)))}"),
        ("&&u32 r := &&x;", "{(local None &&u32 r (& (& x)))}"),
        ("[u32; 3] a := [1, 2, 3];", "{(local None [u32; 3] a [1, 2, 3])}"),
        ("[char] s := f();", "{(local None [char] s (call f))}"),
        ("[]u8 b := s[..];", "{(local None []u8 b (idx s (.. _ _)))}"),
        ("*mut Node o := new Node();", "{(local None *mut Node o (new (call Node)))}"),
        ("(u32, u1) t := (1, true);", "{(local None (u32, u1) t (tuple 1 true))}"),
        ("Pair[u32, u1] p := Pair(1, true);", "{(local None Pair[u32, u1] p (call Pair 1 true))}"),
        ("geo::Point p := geo::origin();", "{(local None geo::Point p (call geo::origin))}"),
        ("fn u0 () hello := () => {};", "{(local None fn u0 () hello (lambda () {}))}"),
        ("mut &mut ?*Tree slot := root;", "{(local Mut &mut ?*Tree slot root)}"),
    ] {
        assert_eq!(body(src), expected, "in {src:?}");
        // the same as the declaration with `=`
        let with_eq = src.replacen(":=", "=", 1);
        assert_eq!(body(&with_eq), expected, "in {with_eq:?}");
    }
}

/// `:=` is an empty condition, so it cannot follow a condition.
#[test]
fn typed_walrus_after_a_condition() {
    let src = "u0 f() { u32 x: x > 0 := 4; }";
    let (_, errors) = parse_module(src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].msg, "`:=` after the condition of a declaration");
    assert_eq!(&src[errors[0].span.lo..errors[0].span.hi], ":=");
    assert_eq!(&src[errors[0].labels[0].0.lo..errors[0].labels[0].0.hi], "x > 0");
    assert!(errors[0].notes.iter().any(|n| n.starts_with("hint: write `T x: cond = e`")));
}

#[test]
fn walrus_declarations() {
    assert_eq!(body("x := 3;"), "{(local None := x 3)}");
    assert_eq!(body("mut x := new Point(1, 2);"), "{(local Mut := x (new (call Point 1 2)))}");
    assert_eq!(body("sync x := 3;"), "{(local Sync := x 3)}");
    assert_eq!(body("sync u32 x = 3;"), "{(local Sync u32 x 3)}");
    assert_eq!(body("sync *Node n;"), "{(local Sync *Node n _)}");
    // `sync` is contextual: elsewhere it is an ordinary identifier
    assert_eq!(body("sync;"), "{sync}");
    assert_eq!(body("&sync Node n = x;"), "{(local None &sync Node n x)}");
    assert_eq!(body("sync = 3;"), "{(= sync 3)}");
    assert_eq!(body("sync(1);"), "{(call sync 1)}");
    assert_eq!(body("sync := 1;"), "{(local None := sync 1)}");
}

/// D244: `sync` is the modifier of a shared variable; links and owners to shared storage say with `mut` whether they
/// may write it. `mut sync` declarations and the former spelling `smu` are errors with fixes.
#[test]
fn sync_declarations_links_and_old_spelling() {
    assert_eq!(t("&mut sync Node"), "&mut sync Node");
    assert_eq!(t("*mut sync Node"), "*mut sync Node");
    let fixed = |src: &str| {
        let errors = parse_module(src).1;
        assert_eq!(errors.len(), 1, "{errors:?}");
        errors[0].fixes[0].apply(src)
    };
    assert_eq!(fixed("u0 f() { mut sync i64 n = 0 }"), "u0 f() { sync i64 n = 0 }");
    assert_eq!(fixed("u0 f() { mut sync n := 0 }"), "u0 f() { sync n := 0 }");
    assert_eq!(fixed("mut sync i64 total = 0"), "sync i64 total = 0");
    assert_eq!(fixed("u0 f() { smu i64 n = 0 }"), "u0 f() { sync i64 n = 0 }");
    assert_eq!(fixed("u0 f(&smu i64 c) { }"), "u0 f(&mut sync i64 c) { }");
    assert_eq!(fixed("*smu Acc a = x"), "*mut sync Acc a = x");
    assert_eq!(fixed("smu i64 total = 0"), "sync i64 total = 0");
    // the former spelling still parses as it meant: shared and written through the link
    let (module, _) = parse_module("u0 f(&smu i64 c) { }");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(ty_str(&f.sig.params[0].ty), "&mut sync i64");
    assert_eq!(body("mut sync, b := p;"), "{(unpack [Mut sync, b] p)}");
}

#[test]
fn walrus_unpacking() {
    assert_eq!(body("x, y := p;"), "{(unpack [x, y] p)}");
    assert_eq!(body("mut a, _, c := v;"), "{(unpack [Mut a, _, c] v)}");
    assert_eq!(body("first, .. := p;"), "{(unpack [first, ..] p)}");
    assert_eq!(body(".., mut last := Vec3(4, 5, 6);"), "{(unpack [.., Mut last] (call Vec3 4 5 6))}");
    assert_eq!(body("_, sync b := p;"), "{(unpack [_, Sync b] p)}");
    assert_eq!(body("sync, b := p;"), "{(unpack [sync, b] p)}");
}

#[test]
fn declarations_need_walrus_or_type() {
    // `var` and `unpack` are ordinary identifiers: `:=` covers both
    assert_eq!(body("var := 1; unpack := var;"), "{(local None := var 1); (local None := unpack var)}");
    // with `=`, names separated by commas are the places of a joint assignment
    assert_eq!(body("a, b = p;"), "{(joint [a b] [p])}");
}

#[test]
fn expression_statements_that_look_like_types() {
    assert_eq!(body("*slot = some(x);"), "{(= (deref slot) (some x))}");
    assert_eq!(body("a[i] = 3;"), "{(= (idx a i) 3)}");
    assert_eq!(body("x * y;"), "{(* x y)}");
    assert_eq!(body("foo(x);"), "{(call foo x)}");
    assert_eq!(body("io::println(f\"x = {x:>4}!\");"), "{(call io::println (f \"x = \" {x:>4} \"!\"))}");
    assert_eq!(body("a.b = c;"), "{(= (. a b) c)}");
    assert_eq!(body("&x;"), "{(& x)}");
    assert_eq!(body("[1, 2];"), "{[1, 2]}");
    assert_eq!(body("discard f();"), "{(discard (call f))}");
    assert_eq!(body("assume a.len == 0 && unlinked(x);"), "{(assume (&& (== (. a len) 0) (call unlinked x)))}");
    assert_eq!(body("oof::E;"), "{(oof ::E)}");
    assert_eq!(body("return x;"), "{(return x)}");
    assert_eq!(body("unsafe f();"), "{(unsafe (call f))}");
}

#[test]
fn unreachable_with_and_without_reason() {
    assert_eq!(e("unreachable"), "(unreachable)");
    assert_eq!(e("unreachable(\"only + and -\")"), "(unreachable \"only + and -\")");
    assert!(e("match c { '+' => 1, _ => unreachable(\"no\") }").contains("(unreachable \"no\")"));
    assert_eq!(body("if x { unreachable } else { 1 }"), "{tail (if x {tail (unreachable)} {tail 1})}");
    // on its own line, a parenthesized expression is a statement of its own
    assert_eq!(body("unreachable\n(x)"), "{(unreachable) nosemi; tail (paren x)}");
    // the optimizer hint of `cix.hint` is a function named `unreachable`, declared and called through a path
    assert_eq!(e("hint::unreachable()"), "(call hint::unreachable)");
    assert!(matches!(&m("@intrinsic(\"unreachable\") pub unsafe never unreachable()").items[0].kind, ItemKind::Fn(f) if f.sig.name.name == "unreachable"));
}

#[test]
fn unreachable_rejects_arguments_other_than_a_string_literal() {
    let errs = expr_errors("unreachable()");
    assert_eq!(errs[0].1, "unreachable()");
    assert!(errs[0].0.contains("`unreachable` takes no arguments"), "{errs:?}");
    let errs = expr_errors("unreachable(f\"x {x}\")");
    assert!(errs[0].0.contains("must be a string literal"), "{errs:?}");
    let errs = expr_errors("unreachable(x)");
    assert!(errs[0].0.contains("the reason of `unreachable` (a string literal)"), "{errs:?}");
    // a keyword: no variable or function may be named `unreachable`
    assert!(!module_errors("u0 f() { unreachable := 1 }").is_empty());
}

#[test]
fn block_tails_and_block_like_statements() {
    assert_eq!(body("x * x"), "{tail (* x x)}");
    assert_eq!(body("f();"), "{(call f)}");
    assert_eq!(body("if c { a(); } b()"), "{(if c {(call a)} _) nosemi; tail (call b)}");
    assert_eq!(body("if c { 1 } else { 2 }"), "{tail (if c {tail 1} {tail 2})}");
    assert_eq!(body("loop {}; x"), "{(loop {}); tail x}");
    assert_eq!(body("match x { _ => {} } y"), "{(match x (_ => {})) nosemi; tail y}");
    assert_eq!(body("{ u32 t = f(); t * t }"), "{tail {(local None u32 t (call f)); tail (* t t)}}");
    assert_eq!(body("while c {} for i in xs {} 3"), "{(while c {}) nosemi; (for i xs {}) nosemi; tail 3}");
    assert_eq!(body("unsafe { f(); } g();"), "{(unsafe {(call f)}) nosemi; (call g)}");
    assert_eq!(body("lock b as v {} x"), "{(lock b as v {}) nosemi; tail x}");
    assert_eq!(body("thread::spawn { }\nx"), "{(spawn {}) nosemi; tail x}");
    assert_eq!(body(""), "{}");
    assert_eq!(body("u32 a = { u32 t = f(); t * t };"), "{(local None u32 a {(local None u32 t (call f)); tail (* t t)})}");
}

#[test]
fn statement_errors_and_recovery() {
    // missing `;`: the statement is skipped up to the next `;`, the following statements are parsed
    let (module, errors) = parse_module("u0 f() { a() b(); c(); }");
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].msg, "expected `;` or a line break, found identifier `b`");
    assert_eq!(errors[0].span, Span::new(13, 14));
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(call c)}");

    // an error inside a nested block does not affect the enclosing block
    let (module, errors) = parse_module("u0 f() { if c { x = ; } y(); }");
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].msg, "expected expression, found `;`");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(if c {} _) nosemi; (call y)}");

    // a block that is never closed
    let errs = module_errors("u0 f() { x();");
    assert_eq!(errs, vec![("expected `}`, found end of input".into(), "".into())]);
}

// ------------------------------------------------------------------------------------------------
// Items
// ------------------------------------------------------------------------------------------------

#[test]
fn module_level_asserts_are_static_assertions() {
    // D238: `assert(cond)` between the items, checked at compile time; no item
    let module = m("usize f() { 3 }\nassert(f() == 3)\nu8 main() { 0 }\n");
    assert_eq!(module.items.len(), 2);
    assert_eq!(module.asserts.len(), 1);
    assert!(matches!(module.asserts[0].cond.kind, ExprKind::Binary { .. }));
}

#[test]
fn const_expressions_are_collected_with_their_positions() {
    let module = m("struct S([u8; f(3)] a)\nu8 main() { x := [0; g(2)]\nr := R[h(1)](x)\n0 }\n");
    let found: Vec<_> = super::const_exprs(&module).into_iter().map(|(p, _)| p).collect();
    use super::ConstPosition as P;
    assert_eq!(found, [P::ArrayLen, P::RepeatCount, P::ConstArg]);
}

fn only_item(src: &str) -> Item {
    let mut module = m(src);
    assert_eq!(module.items.len(), 1);
    module.items.remove(0)
}

#[test]
fn functions() {
    let item = only_item("pub unsafe u8 peek[T: Ord + Clone, U](#u8 p, mut u32 n,) !IoErr | all { unsafe *p }");
    assert!(item.is_pub);
    let ItemKind::Fn(f) = item.kind else { panic!() };
    assert!(f.sig.is_unsafe && !f.sig.is_override);
    assert_eq!(ty_str(&f.sig.ret), "u8");
    assert_eq!(f.sig.name.name, "peek");
    assert_eq!(f.sig.generics.len(), 2);
    assert_eq!(f.sig.generics[0].bounds.iter().map(path_str).collect::<Vec<_>>(), vec!["Ord", "Clone"]);
    assert_eq!(f.sig.params.len(), 2);
    assert!(!f.sig.params[0].is_mut && f.sig.params[1].is_mut);
    assert_eq!(ty_str(&f.sig.params[0].ty), "#u8");
    assert_eq!(f.sig.error_ty.as_ref().map(ty_str).as_deref(), Some("IoErr | all"));
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{tail (unsafe (deref p))}");
    assert!(f.sig.receiver.is_none());

    let item = only_item("u8 main() { 0 }");
    assert_eq!(item.span, Span::new(0, 15));
    let ItemKind::Fn(f) = item.kind else { panic!() };
    assert_eq!(f.sig.span, Span::new(0, 9));

    // a function returning a function pointer
    let ItemKind::Fn(f) = only_item("fn u32 (u32) adder() { add }").kind else { panic!() };
    assert_eq!(ty_str(&f.sig.ret), "fn u32 (u32)");
    // `unsafe` at the start is the modifier
    let ItemKind::Fn(f) = only_item("unsafe fn () g();").kind else { panic!() };
    assert!(f.sig.is_unsafe && f.body.is_none());
    assert_eq!(ty_str(&f.sig.ret), "fn u0 ()");
}

#[test]
fn structs_and_fields() {
    let item = only_item("@implicit_discardable @copy pub struct Rgb(pub u8 r, pub u8 g, u8 b,)");
    assert!(item.is_pub);
    assert_eq!(item.attrs.iter().map(|a| a.name.name.as_str()).collect::<Vec<_>>(), vec!["implicit_discardable", "copy"]);
    let ItemKind::Struct(s) = item.kind else { panic!() };
    assert!(s.kind.copy.is_some());
    assert_eq!(s.name.name, "Rgb");
    assert_eq!(s.fields.len(), 3);
    assert!(s.fields[0].is_pub && !s.fields[2].is_pub);
    assert_eq!(s.fields[2].name.name, "b");

    let ItemKind::Struct(s) = only_item("@copy struct Marker()").kind else { panic!() };
    assert!(s.fields.is_empty());
    let ItemKind::Struct(s) = only_item("@copy struct Pair[A, B](A first, B second)").kind else { panic!() };
    assert_eq!(s.generics.iter().map(|g| g.name.name.as_str()).collect::<Vec<_>>(), vec!["A", "B"]);
    assert_eq!(ty_str(&s.fields[0].ty), "A");

    let ItemKind::Struct(s) = only_item("@copy struct Counter(sync i32 hits, pub sync &Node n)").kind else { panic!() };
    let tys: Vec<_> = s.fields.iter().map(|f| ty_str(&f.ty)).collect();
    assert_eq!(tys, vec!["sync i32", "sync &Node"]);

    let ItemKind::Struct(s) = only_item("struct S(@arg(help = \"h\") u32 x, pub u8 y)").kind else { panic!() };
    assert_eq!(s.fields[0].attrs[0].args.len(), 1);
    assert!(s.fields[1].attrs.is_empty());
}

#[test]
fn move_types() {
    let item = only_item("@impl(Clone, Fmt) pub struct List[T]([T] items, pub u32 len)");
    assert!(item.is_pub);
    assert_eq!(item.attrs[0].name.name, "impl");
    assert_eq!(item.attrs[0].args.iter().map(sx).collect::<Vec<_>>(), vec!["Clone", "Fmt"]);
    let ItemKind::Struct(s) = item.kind else { panic!() };
    assert!(s.kind.copy.is_none() && s.kind.linear.is_none());
    assert_eq!((s.name.name.as_str(), s.generics.len(), s.fields.len()), ("List", 1, 2));
    assert_eq!(ty_str(&s.fields[0].ty), "[T]");
    let ItemKind::Enum(e) = only_item("@copy enum Color(Red, Green)").kind else { panic!() };
    assert!(e.kind.copy.is_some());
    let ItemKind::Enum(e) = only_item("@linear enum Mode(Fast, Slow)").kind else { panic!() };
    assert!(e.kind.copy.is_none() && e.kind.linear.is_some());
    let ItemKind::Struct(s) = only_item("@linear pub struct File(i32 fd)").kind else { panic!() };
    assert!(s.kind.linear.is_some());
    let ItemKind::Struct(s) = only_item("@affine struct Ticket(u32 id)").kind else { panic!() };
    assert!(s.kind.affine.is_some() && s.kind.copy.is_none());
    // `copy` and `linear` are contextual keywords: elsewhere they are identifiers
    let ItemKind::Fn(f) = only_item("u32 copy(u32 copy) { copy }").kind else { panic!() };
    assert_eq!(f.sig.name.name, "copy");
    let ItemKind::Fn(f) = only_item("u32 linear(u32 linear) { linear }").kind else { panic!() };
    assert_eq!(f.sig.name.name, "linear");
}

/// D146: the kind of a type is an attribute; `@copy`, `@affine` and `@linear` exclude each other, and the old prefixes are errors
/// whose fix writes the attribute on the line above.
#[test]
fn copy_affine_and_linear_are_attributes() {
    let src = "@copy @linear struct P(i32 x)";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 1);
    assert!(errors[0].msg.starts_with("a type is either `@copy` or `@linear`"), "{}", errors[0].msg);
    assert_eq!(errors[0].labels.len(), 1, "both attributes are labelled");
    let ItemKind::Struct(s) = &module.items[0].kind else { panic!() };
    assert!(s.kind.copy.is_some() && s.kind.linear.is_none());
    for (attrs, msg) in [
        ("@affine @copy", "a type is either `@affine` or `@copy`"),
        ("@linear @affine", "a type is either `@linear` or `@affine`"),
        ("@affine @linear(T)", "a type is either `@affine` or `@linear`"),
    ] {
        let (_, errors) = parse_module(&format!("{attrs}\nstruct P[T](T x)"));
        assert_eq!(errors.iter().map(|e| e.msg.as_str()).collect::<Vec<_>>(), [msg]);
    }
    let src = "pub copy struct P(i32 x)\n  linear enum E(A)";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 2);
    assert!(errors[0].msg.starts_with("`copy struct` is written with the attribute `@copy`"), "{}", errors[0].msg);
    assert_eq!(errors[0].fixes[0].apply(src), "@copy\npub struct P(i32 x)\n  linear enum E(A)");
    assert_eq!(errors[1].fixes[0].apply(src), "pub copy struct P(i32 x)\n  @linear\n  enum E(A)");
    let ItemKind::Enum(e) = &module.items[1].kind else { panic!() };
    assert!(e.kind.linear.is_some(), "the kind is kept, so that checking continues");
}

/// `class` is gone (D82b): it is reported with a fix and parsed as `struct`, so that checking continues.
#[test]
fn class_is_reported_and_parsed_as_struct() {
    let src = "pub class Node(i32 v)";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 1);
    assert!(errors[0].msg.starts_with("`class` is gone: write `struct`"), "{}", errors[0].msg);
    let fixed: Vec<String> = errors[0].fixes.iter().map(|f| f.apply(src)).collect();
    assert_eq!(fixed, vec!["pub struct Node(i32 v)", "@linear\npub struct Node(i32 v)"]);
    let ItemKind::Struct(s) = &module.items[0].kind else { panic!() };
    assert_eq!((s.name.name.as_str(), s.kind.copy), ("Node", None));
    let (module, errors) = parse_module("copy class P(i32 x)");
    assert_eq!(errors.len(), 2, "the prefix `copy` and `class`");
    // a copy type cannot be linear
    assert_eq!(errors[1].fixes.len(), 1);
    let ItemKind::Struct(s) = &module.items[0].kind else { panic!() };
    assert!(s.kind.copy.is_some());
    // `class` stays reserved
    let errs = module_errors("u0 f(u32 class) {}");
    assert!(!errs.is_empty());
}

#[test]
fn enums() {
    let ItemKind::Enum(en) = only_item("pub enum H(Ok = 200, NotFound, Circle(f32, ?*H), Rect(f32 w, f32 h),)").kind else {
        panic!()
    };
    assert_eq!(en.variants.len(), 4);
    assert!(matches!(&en.variants[0].kind, VariantKind::Unit { discriminant: Some(_) }));
    assert!(matches!(&en.variants[1].kind, VariantKind::Unit { discriminant: None }));
    assert!(matches!(&en.variants[2].kind, VariantKind::Tuple(ts) if ts.len() == 2));
    assert!(matches!(&en.variants[3].kind, VariantKind::Record(fs) if fs.len() == 2));
    let ItemKind::Enum(en) = only_item("enum List[T](Cons(T, ?*List[T]), Nil)").kind else { panic!() };
    assert_eq!(en.generics.len(), 1);
    // helper attributes of generators (D239), checked by the type checker
    let ItemKind::Enum(en) = only_item("@copy enum E(@x A, @y(1) B)").kind else { panic!() };
    assert_eq!(en.variants[1].attrs[0].name.name, "y");
    let ItemKind::Enum(en) = only_item("enum E(A(@x [char], @nowait fn u0 ()), B(@y(1) @z u32 n))").kind else { panic!() };
    let VariantKind::Tuple(values) = &en.variants[0].kind else { panic!() };
    let names = |attrs: &[Attribute]| attrs.iter().map(|a| a.name.name.clone()).collect::<Vec<_>>();
    assert_eq!((names(&values[0].attrs), names(&values[1].attrs)), (vec!["x".to_string()], vec![]));
    assert!(matches!(&values[1].ty.kind, TypeKind::Fn { caps, .. } if caps.len() == 1), "`@nowait` belongs to the type");
    let VariantKind::Record(fields) = &en.variants[1].kind else { panic!() };
    assert_eq!(names(&fields[0].attrs), ["y", "z"]);
}

/// D96: the brace form of a variant list is an error at both braces, but the enum is still parsed (with all variants)
/// so that later items are checked.
#[test]
fn enum_variants_in_braces() {
    let src = "@copy enum Color { Red, Rgb(u8 r, u8 g, u8 b) }\nu8 main() { 0 }";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 1);
    let error = &errors[0];
    assert_eq!(error.msg, "enum variants are listed in parentheses: `enum Foo(A, B)`");
    assert_eq!(&src[error.span.lo..error.span.hi], "{");
    assert_eq!(&src[error.labels[0].0.lo..error.labels[0].0.hi], "}");
    assert_eq!(error.fixes[0].title, "replace `{` by `(` and `}` by `)`");
    assert_eq!(error.fixes[0].apply(src), "@copy enum Color ( Red, Rgb(u8 r, u8 g, u8 b) )\nu8 main() { 0 }");
    let ItemKind::Enum(en) = &module.items[0].kind else { panic!() };
    assert_eq!(en.variants.len(), 2);
    assert_eq!(module.items.len(), 2);
}

/// `errset` declarations were removed (D228): an error with a fix that rewrites them, and the item is parsed as
/// what replaces it, so that checking continues.
#[test]
fn errset_declarations_are_removed() {
    let src = "pub errset IoErr ( NotFound, Denied, )\nu8 main() { 0 }";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].msg, "`errset` declarations were removed: declare an enum or a union enum");
    assert_eq!(errors[0].fixes[0].apply(src), "@copy pub enum IoErr ( NotFound, Denied, )\nu8 main() { 0 }");
    let ItemKind::Enum(e) = &module.items[0].kind else { panic!() };
    assert!(module.items[0].is_pub && e.kind.copy.is_some() && e.variants.len() == 2);
    let src = "errset App = IoErr | geo::ParseErr;\nu8 main() { 0 }";
    let (module, errors) = parse_module(src);
    assert_eq!(errors[0].fixes[0].apply(src), "enum App = IoErr | geo::ParseErr;\nu8 main() { 0 }");
    let ItemKind::UnionEnum(a) = &module.items[0].kind else { panic!() };
    assert_eq!((a.name.name.as_str(), ty_str(&a.target).as_str()), ("App", "IoErr | geo::ParseErr"));
    // `errset` is an ordinary name otherwise
    let ItemKind::Fn(f) = only_item("u32 errset(u32 errset) { errset }").kind else { panic!() };
    assert_eq!(f.sig.name.name, "errset");
}

#[test]
/// Global variables are written `[mut | sync] T name = value`, without a keyword (D75).
fn globals() {
    let item = only_item("@tls mut ?*Cache cache = none;");
    assert_eq!(item.attrs[0].name.name, "tls");
    let ItemKind::Static(s) = item.kind else { panic!() };
    assert_eq!(s.modifier, DeclModifier::Mut);
    assert_eq!(ty_str(&s.ty), "?*Cache");
    assert_eq!(s.name.name, "cache");
    assert_eq!(sx(&s.value), "none");
    let ItemKind::Static(s) = only_item("[u8; 2] M = [0x7f, 'E' as u8];").kind else { panic!() };
    assert_eq!(s.modifier, DeclModifier::None);
    assert_eq!(sx(&s.value), "[127, (as 'E' u8)]");
    let ItemKind::Static(s) = only_item("sync i32 hits = 0").kind else { panic!() };
    assert_eq!(s.modifier, DeclModifier::Sync);
    assert_eq!(ty_str(&s.ty), "i32");
    let ItemKind::Static(s) = only_item("&sync Node n = x").kind else { panic!() };
    assert_eq!((s.modifier, ty_str(&s.ty)), (DeclModifier::None, "&sync Node".to_string()));
    // `T name := value` is `T name = value`
    let ItemKind::Static(s) = only_item("mut ?#own u8 block := none;").kind else { panic!() };
    assert_eq!((s.modifier, ty_str(&s.ty), sx(&s.value)), (DeclModifier::Mut, "?#own u8".to_string(), "none".into()));
    let ItemKind::Static(s) = only_item("u32 MAX := 10").kind else { panic!() };
    assert_eq!((ty_str(&s.ty), s.name.name.as_str()), ("u32".to_string(), "MAX"));
    // the token after the name tells a global from a function
    let module = m("pub u32 MAX = 10\nu32 max() { MAX }\nT id[T](T x) { x }\nfn i32 (i32) F = g\n[u8] B := f()");
    let kinds: Vec<_> = module.items.iter().map(|i| matches!(i.kind, ItemKind::Static(_))).collect();
    assert_eq!(kinds, vec![true, false, false, true, true]);
    assert!(module.items[0].is_pub);
    let errs = module_errors("static u32 MAX = 10");
    assert_eq!(errs, vec![("global variables are declared without `static`: write `u32 MAX = 10`".into(), "static".into())]);
    let (_, errors) = parse_module("static mut u32 n = 1");
    assert_eq!(errors[0].fixes[0].apply("static mut u32 n = 1"), "mut u32 n = 1");
}

#[test]
fn traits_and_impls() {
    let ItemKind::Trait(tr) =
        only_item("pub trait Shape { f64 .area(); u1 .larger(&Self o) { true } unsafe u0 mut.f() !E; }").kind
    else {
        panic!()
    };
    assert_eq!(tr.items.len(), 3);
    let ItemKind::Fn(f) = &tr.items[0].kind else { panic!() };
    assert_eq!(f.sig.receiver, Some(Receiver { mutable: false }));
    assert!(f.body.is_none());
    let ItemKind::Fn(f) = &tr.items[2].kind else { panic!() };
    assert_eq!(f.sig.receiver, Some(Receiver { mutable: true }));
    assert!(f.sig.is_unsafe);

    let item = only_item("@static impl Shape for Sq { override u1 .larger(&Self o) { false } }");
    let ItemKind::Impl(im) = item.kind else { panic!() };
    assert_eq!(path_str(im.trait_.as_ref().unwrap()), "Shape");
    assert_eq!(ty_str(&im.self_ty), "Sq");
    let ItemKind::Fn(f) = &im.items[0].kind else { panic!() };
    assert!(f.sig.is_override);

    let ItemKind::Impl(im) =
        only_item("impl Counter { pub Counter zero() { Counter(0) } pub u0 mut.add(u32 d) { this.n += d; } }").kind
    else {
        panic!()
    };
    assert!(im.trait_.is_none() && im.generics.is_empty());
    assert!(im.items[0].is_pub);
    let ItemKind::Fn(f) = &im.items[1].kind else { panic!() };
    assert_eq!(f.sig.name.name, "add");

    // the type parameters are introduced in the header, bounds at their first occurrence (D122)
    let ItemKind::Impl(im) = only_item("impl Pair[T: Ord + Clone, T] { }").kind else { panic!() };
    assert!(im.generics.is_empty());
    assert_eq!(im.header_bounds.len(), 1);
    assert_eq!((im.header_bounds[0].name.name.as_str(), im.header_bounds[0].bounds.len()), ("T", 2));
    assert_eq!(ty_str(&im.self_ty), "Pair[T, T]");
    // also at the payload of an optional
    let ItemKind::Impl(im) = only_item("impl Eq for ?T: Eq { }").kind else { panic!() };
    assert_eq!((im.header_bounds[0].name.name.as_str(), ty_str(&im.self_ty)), ("T", "?T".to_string()));
    let bound_at_owner = &module_errors("impl Eq for Box[*T: Eq] { }")[0].0;
    assert_eq!(bound_at_owner, "bounds can only be written after the name of a type parameter");
    let ItemKind::Impl(im) = only_item("impl [u8; 4] { }").kind else { panic!() };
    assert!(im.generics.is_empty());
    assert_eq!(ty_str(&im.self_ty), "[u8; 4]");

    assert_eq!(module_errors("pub impl X {}")[0], ("`pub` is not permitted on `impl` and `extern` blocks".into(), "pub".into()));
    assert_eq!(module_errors("impl &X for Y {}")[0].0, "expected a trait name before `for`");
}

#[test]
fn f_strings() {
    assert_eq!(e("f\"a{x + 1}b{{c}}{y:08.2}\""), "(f \"a\" {(+ x 1)} \"b{c}\" {y:08.2})");
    assert_eq!(e("f\"{f(\"s\")!!} {a::b}\""), "(f {(abort (call f \"s\"))} \" \" {a::b})");
    assert_eq!(e("f\"{p in 0..2}\""), "(f {(in p (.. 0 2))})");
    let errors = |src: &str| parse_expr(src).1.into_iter().map(|e| e.msg).collect::<Vec<_>>();
    assert_eq!(errors("f\"a}\""), vec!["a single `}` in an f-string must be doubled"]);
    assert_eq!(errors("f\"{x\""), vec!["unterminated hole in an f-string"]);
    assert_eq!(errors("f\"{}\""), vec!["a hole in an f-string needs an expression"]);
    assert!(errors("f\"{x:q}\"")[0].starts_with("invalid format specification: unknown format `q`"));
}

#[test]
fn f_string_holes_hold_ordinary_literals() {
    // the owner's spelling with escaped quotes and the plain one parse alike
    assert_eq!(e(r#"f"{u32::parse("17")!!}""#), "(f {(abort (call u32::parse \"17\"))})");
    assert_eq!(e(r#"f"{u32::parse(\"17\")!!}""#), "(f {(abort (call u32::parse \"17\"))})");
    assert_eq!(e(r#"f"{m.get("k")?!}""#), e(r#"f"{m.get(\"k\")?!}""#));
    assert_eq!(e(r#"f"{a("}") + "{"}""#), "(f {(+ (call a \"}\") \"{\")})");
    assert_eq!(e(r#"f"<{f"{x}"}>""#), "(f \"<\" {(f {x})} \">\")");
    assert_eq!(e(r#"f"{if c { "a" } else { "b" }:>3}""#), e(r#"f"{if c { \"a\" } else { \"b\" }:>3}""#));
}

#[test]
fn malformed_f_strings_are_reported_at_the_f_string() {
    // never as an unclosed delimiter at the end of the input: the f-string ends on its line
    for (src, msg) in [
        ("u0 f() {\n p(f\"{x\")\n q()\n}\n", "unterminated hole in an f-string"),
        ("u0 f() {\n p(f\"{g(\"a)}\")\n q()\n}\n", "unterminated hole in an f-string"),
        ("u0 f() {\n p(f\"{a(\\\"x)}\")\n q()\n}\n", "unterminated string literal in a hole of an f-string"),
        ("u0 f() {\n p(f\"a}\")\n q()\n}\n", "a single `}` in an f-string must be doubled"),
        ("u0 f() {\n p(f\"{x\n q()\n}\n", "unterminated hole in an f-string"),
    ] {
        let (module, errors) = parse_module(src);
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        assert_eq!(errors[0].msg, msg);
        let at = &src[errors[0].span.lo..errors[0].span.hi];
        let in_fstring = errors[0].span.lo > 13 && ["{", "}", "\\\""].contains(&at);
        assert!(in_fstring, "{src}: the error is in the f-string, at {at}");
        assert_eq!(&src[errors[0].labels[0].0.lo..errors[0].labels[0].0.hi], "f\"");
        let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
        assert!(block_sx(f.body.as_ref().unwrap()).contains("(call q)"), "{src}: parsing resumes on the next line");
    }
}

#[test]
fn owning_raw_pointer_types() {
    assert_eq!(t("#own u8"), "#own u8");
    assert_eq!(t("#own"), "#own");    // a raw pointer to a type named `own`
    assert_eq!(parse_type("#own mut u8").1[0].msg, "an owning raw pointer is always mutable: write `#own T`");
}

#[test]
fn impl_parameter_lists_are_removed() {
    let src = "impl[T: Ord, U] Pair[T, *U] { }";
    let (module, errors) = parse_module(src);
    assert_eq!(errors[0].msg, "`impl[..]` was removed: an impl introduces its type parameters in its header");
    assert_eq!(errors[0].fixes[0].apply(src), "impl Pair[T: Ord, *U] { }");
    // kept for recovery
    let ItemKind::Impl(im) = &module.items[0].kind else { panic!() };
    assert_eq!(im.generics.len(), 2);
    // a parameter that does not occur in the header: no mechanical fix
    assert!(parse_module("impl[T] S { }").1[0].fixes.is_empty());
}

#[test]
fn extern_blocks() {
    let ItemKind::Extern(ex) = only_item("extern \"C\" { pub usize strlen(#char s); u0 free(#mut u8 p); }").kind
    else {
        panic!()
    };
    assert_eq!(ex.abi, "C");
    assert_eq!(ex.items.len(), 2);
    assert!(ex.items[0].is_pub);
    assert_eq!(module_errors("extern C {}")[0].0, "expected ABI string, found identifier `C`");
}

#[test]
fn use_declarations() {
    let ItemKind::Use(u) = only_item("use std.io;").kind else { panic!() };
    assert!(!u.relative);
    assert_eq!(u.module.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(), vec!["std", "io"]);
    assert_eq!(u.tree, UseTree::Module { alias: None });

    let ItemKind::Use(u) = only_item("use std.time as clock;").kind else { panic!() };
    assert!(matches!(u.tree, UseTree::Module { alias: Some(ref a) } if a.name == "clock"));

    let ItemKind::Use(u) = only_item("use .util.base64::*;").kind else { panic!() };
    assert!(u.relative);
    assert_eq!(u.module.len(), 2);
    assert_eq!(u.tree, UseTree::Glob);

    let ItemKind::Use(u) = only_item("use std.io::{ println as say, readln, };").kind else { panic!() };
    let UseTree::Items(entries) = u.tree else { panic!() };
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0].alias.as_ref().unwrap().name, "say");

    let item = only_item("pub use .log::write;");
    assert!(item.is_pub);
    let ItemKind::Use(u) = item.kind else { panic!() };
    assert!(matches!(u.tree, UseTree::Items(ref es) if es.len() == 1 && es[0].alias.is_none()));

    let ItemKind::Use(u) = only_item("use .lexer::{ LexerErr::Kind as K, Lexer };").kind else { panic!() };
    let UseTree::Items(entries) = u.tree else { panic!() };
    assert_eq!((entries[0].item_name().as_str(), entries[0].bound().name.as_str()), ("LexerErr::Kind", "K"));
    assert_eq!((entries[1].item_name().as_str(), entries[1].bound().name.as_str()), ("Lexer", "Lexer"));
}

#[test]
fn ext_declarations() {
    let ItemKind::Ext(ExtItem::Entries { module, entries, .. }) = only_item("ext std.time::Instant as Stamp;").kind
    else {
        panic!()
    };
    assert_eq!(module.len(), 2);
    assert_eq!(entries[0].name.name, "Instant");
    assert_eq!(entries[0].alias.as_ref().unwrap().name, "Stamp");

    let item = only_item("@implicit pub ext .io::{ Path, @explicit File as Log };");
    assert!(item.is_pub);
    assert_eq!(item.attrs[0].name.name, "implicit");
    let ItemKind::Ext(ExtItem::Entries { relative, entries, .. }) = item.kind else { panic!() };
    assert!(relative);
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[1].attrs[0].name.name, "explicit");

    // any type expression, with parameters after the name
    let ItemKind::Ext(ExtItem::Type(n)) = only_item("ext u64 as Meters;").kind else { panic!() };
    assert_eq!((ty_str(&n.target).as_str(), n.name.name.as_str()), ("u64", "Meters"));
    let ItemKind::Ext(ExtItem::Type(n)) = only_item("ext [T] as Stack[T: Copy]").kind else { panic!() };
    assert_eq!(ty_str(&n.target), "[T]");
    assert_eq!(n.generics[0].name.name, "T");
    assert_eq!(n.generics[0].bounds.len(), 1);
}

/// Enum set types (D228): `&` binds tighter than `|`, both are left-associative, prefixes bind tighter than
/// both, parentheses group; after `as` a set type needs parentheses.
#[test]
fn enum_set_types() {
    let shape = |src: &str| {
        fn walk(t: &Type) -> String {
            match &t.kind {
                TypeKind::SetOp { op, lhs, rhs } => format!("({} {} {})", walk(lhs), op.symbol(), walk(rhs)),
                _ => ty_str(t),
            }
        }
        let (ty, errors) = parse_type(src);
        assert!(errors.is_empty(), "errors in {src:?}: {errors:?}");
        walk(&ty.unwrap())
    };
    assert_eq!(shape("A | B & C"), "(A | (B & C))");
    assert_eq!(shape("A & B | C | D"), "(((A & B) | C) | D)");
    assert_eq!(shape("(A | B) & C"), "((A | B) & C)");
    assert_eq!(shape("?A | b::B"), "(?A | b::B)");
    assert_eq!(shape("Result[u8, A | B]"), "Result[u8, A | B]");
    assert_eq!(t("fn u32 (u32) !A & B"), "fn u32 (u32) !A & B");
    // `as` takes no set type: these stay arithmetic
    assert_eq!(e("x as u8 | y"), "(| (as x u8) y)");
    assert_eq!(e("x as u32 & mask"), "(& (as x u32) mask)");
    assert_eq!(e("x as (A | B)"), "(as x A | B)");
    // a typed declaration, and an expression statement that only starts like one
    let ItemKind::Fn(f) = only_item("u8 main() { A | B e = x; a | b; 0 }").kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(local None A | B e x); (| a b); tail 0}");
    let ItemKind::Alias(n) = only_item("pub use FsErr | NetErr as IoErr").kind else { panic!() };
    assert_eq!((ty_str(&n.target).as_str(), n.name.name.as_str()), ("FsErr | NetErr", "IoErr"));
}

#[test]
fn union_enums() {
    let item = only_item("pub enum IoErr = FsErr | io::NetErr | ConsoleErr");
    assert!(item.is_pub);
    let ItemKind::UnionEnum(n) = item.kind else { panic!() };
    assert_eq!((ty_str(&n.target).as_str(), n.name.name.as_str()), ("FsErr | io::NetErr | ConsoleErr", "IoErr"));
    // a type on the next line is no list of type arguments of the last member
    let ItemKind::UnionEnum(n) = only_item("enum E = A | B[u8]").kind else { panic!() };
    assert_eq!(ty_str(&n.target), "A | B[u8]");
    let ItemKind::Fn(f) = m("enum E = A | B\n[]char f() { \"\" }").items[1].kind.clone() else { panic!() };
    assert_eq!(f.sig.name.name, "f");
    assert!(matches!(only_item("enum E(A, B)").kind, ItemKind::Enum(_)));
}

#[test]
fn type_aliases() {
    let item = only_item("pub use [[f64]] as Matrix");
    assert!(item.is_pub);
    let ItemKind::Alias(n) = item.kind else { panic!() };
    assert_eq!((ty_str(&n.target).as_str(), n.name.name.as_str()), ("[[f64]]", "Matrix"));
    let ItemKind::Alias(n) = only_item("use fn u0 (&mut Event) as Callback").kind else { panic!() };
    assert!(matches!(n.target.kind, TypeKind::Fn { .. }));
    let ItemKind::Alias(n) = only_item("use Pair[A, B] as Both[A, B]").kind else { panic!() };
    assert_eq!(n.generics.len(), 2);
    // a path through a module binding is a type, a dotted path a module
    assert!(matches!(only_item("use io::File as F").kind, ItemKind::Alias(_)));
    assert!(matches!(only_item("use std.io as F").kind, ItemKind::Use(_)));
    let errors = module_errors("use [char]");
    assert_eq!(errors[0].0, "expected `as` and a name after the type of `use`");
}

#[test]
fn the_old_keyword_extend_is_renamed() {
    for src in ["extend u64 as Meters", "pub extend std.time::Instant as Stamp", "@implicit extend .io::{ Path }"] {
        let (module, errors) = parse_module(src);
        assert_eq!(errors.len(), 1, "{src}");
        assert_eq!(errors[0].msg, "the keyword `extend` is spelled `ext`");
        assert_eq!(errors[0].fixes[0].apply(src), src.replace("extend", "ext"));
        // parsed as the renamed item
        assert!(matches!(module.items[0].kind, ItemKind::Ext(_)), "{src}");
    }
    // elsewhere `extend` is an ordinary identifier
    assert!(parse_module("u0 extend(u32 x) { }\nu32 g() { extend := 1; extend }").1.is_empty());
}

#[test]
fn attributes() {
    let module = m("@!static @!foo(1, a::b, \"s\")\n@test u0 t() {}");
    assert_eq!(module.attrs.len(), 2);
    assert_eq!(module.attrs[1].args.len(), 3);
    assert_eq!(sx(&module.attrs[1].args[1]), "a::b");
    assert_eq!(module.attrs[0].span, Span::new(0, 8));
    assert_eq!(module.items[0].attrs[0].name.name, "test");
    // items include their attributes in their span
    assert_eq!(module.items[0].span.lo, 29);

    let errs = module_errors("u0 a() {}\n@!static u0 b() {}");
    assert_eq!(errs, vec![("inner attributes `@!` are only allowed at the start of a module".into(), "@!static".into())]);
}

/// D239: `code { .. }` is a template with holes `$(e)` and `$name`; its content is kept as written.
#[test]
fn templates() {
    let src = "u0 f() {\n x := code { impl T for $(s.ty) { u32 n() => $n } }\n}";
    let module = m(src);
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    let StmtKind::Local { init: Some(value), .. } = &f.body.as_ref().unwrap().stmts[0].kind else { panic!() };
    assert_eq!(sx(value), "(code $(. s ty) $n)");
    let ExprKind::Template { content, holes } = &value.kind else { panic!("a template") };
    assert_eq!(&src[content.lo..content.hi], " impl T for $(s.ty) { u32 n() => $n } ");
    assert_eq!(&src[holes[0].span.lo..holes[0].span.hi], "$(s.ty)");
    // `code` stays a name: before a match body, in conditions, on its own
    assert_eq!(body("match code { _ => {} }"), "{tail (match code (_ => {}))}");
    assert!(body("if code { }").contains("(if code"));
    assert!(body("code + 1").contains("(+ code 1)"));
    assert_eq!(module_errors("u0 f() { code { $ } }")[0].0, "expected a hole after `$`");
    assert!(module_errors("u0 f() { code { u32 x").iter().any(|e| e.0 == "the template is not closed"));
}

/// D239: `attr(targets) for Trait name(params)` declares a helper attribute; `attr` stays an ordinary name elsewhere.
#[test]
fn attribute_declarations() {
    // D239: the declaration also declares the record of the arguments, a struct named like the attribute
    let mut module = m("pub attr(field, struct, fn) for clap::Parser arg(?char short, [char] help,)");
    assert_eq!(module.items.len(), 2);
    let ItemKind::Struct(record) = module.items.remove(1).kind else { panic!("the record of the arguments") };
    assert_eq!(record.name.name, "arg");
    let item = module.items.remove(0);
    assert!(item.is_pub);
    let ItemKind::Attr(a) = item.kind else { panic!("an attribute declaration") };
    let targets: Vec<&str> = a.targets.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(targets, ["field", "struct", "fn"]);
    assert_eq!(a.traits[0].segments.len(), 2);
    assert_eq!(a.name.name, "arg");
    let params: Vec<String> = a.params.iter().map(|p| format!("{} {}", ty_str(&p.ty), p.name.name)).collect();
    assert_eq!(params, ["?char short", "[char] help"]);
    let ItemKind::Attr(a) = m("attr(param) for P hidden()").items.remove(0).kind else { panic!() };
    assert!(a.params.is_empty());
    assert!(matches!(only_item("u32 attr(u32 x) { x }").kind, ItemKind::Fn(_)));
    assert!(!module_errors("attr(field) P x()").is_empty(), "`for` is required");
}

#[test]
fn item_errors_and_recovery() {
    // errors in several items: each is reported and the remaining items are parsed
    let src = "u32 f(u32 a { a }\n@copy struct S(u32)\nu32 X = ;\nu32 g() { 1 }\n@copy enum E(A)";
    let (module, errors) = parse_module(src);
    let msgs: Vec<_> = errors.iter().map(|e| (e.msg.as_str(), &src[e.span.lo..e.span.hi])).collect();
    assert_eq!(
        msgs,
        vec![
            ("expected `)`, found `{`", "{"),
            ("expected identifier, found `)`", ")"),
            ("expected expression, found `;`", ";"),
        ]
    );
    let names: Vec<_> = module
        .items
        .iter()
        .map(|i| match &i.kind {
            ItemKind::Fn(f) => f.sig.name.name.clone(),
            ItemKind::Enum(e) => e.name.name.clone(),
            _ => "?".into(),
        })
        .collect();
    assert_eq!(names, vec!["g", "E"]);

    // statements at module level, stray closing braces
    let (module, errors) = parse_module("x = 1;\n}\nu0 ok() {}");
    assert_eq!(errors.len(), 2);
    assert_eq!(module.items.len(), 1);

    // error inside an impl member: the other members survive
    let (module, errors) = parse_module("impl X { u0 a( {} u0 b() {} }\nu0 c() {}");
    assert_eq!(errors.len(), 1);
    assert_eq!(module.items.len(), 2);
    let ItemKind::Impl(im) = &module.items[0].kind else { panic!() };
    assert_eq!(im.items.len(), 1);
}

#[test]
fn lexer_errors_are_reported() {
    let (module, errors) = parse_module("u0 f() { x = 1 ` 2; }\nu0 g() {}");
    assert_eq!((errors[0].msg.as_str(), errors[0].span), ("unexpected character", Span::new(15, 16)));
    assert!(errors[0].notes[0].starts_with("hint: remove it"), "{:?}", errors[0].notes);
    // the invalid token itself produces no second error
    assert_eq!(errors.len(), 1, "{:?}", errors);
    assert_eq!(module.items.len(), 2);
    let errs = parse_module("u0 f() { \"open }").1;
    assert!(errs.iter().any(|e| e.msg == "unterminated string literal"));
}

// ------------------------------------------------------------------------------------------------
// Node ids
// ------------------------------------------------------------------------------------------------

/// All node ids in the Debug rendering, in order of appearance (pre-order, since Debug prints fields in order and
/// ids are the first field of every node).
fn ids_in_order(debug: &str) -> Vec<u32> {
    debug
        .match_indices("NodeId(")
        .map(|(i, _)| {
            let rest = &debug[i + 7..];
            rest[..rest.find(')').unwrap()].parse().unwrap()
        })
        .collect()
}

#[test]
fn node_ids_are_assigned_in_pre_order() {
    let (expr, _) = parse_expr("a + b * c");
    let expr = expr.unwrap();
    assert_eq!(expr.id, NodeId(0));
    let ExprKind::Binary { lhs, rhs, .. } = &expr.kind else { panic!() };
    assert_eq!(lhs.id, NodeId(1));
    assert_eq!(rhs.id, NodeId(2));
    let ExprKind::Binary { lhs, rhs, .. } = &rhs.kind else { panic!() };
    assert_eq!((lhs.id, rhs.id), (NodeId(3), NodeId(4)));

    for src in [
        include_str!("testdata/tour.oof"),
        include_str!("testdata/dlist.oof"),
        include_str!("testdata/tree.oof"),
    ] {
        let (module, _) = parse_module(src);
        let ids = ids_in_order(&format!("{:?}", module));
        assert!(!ids.is_empty());
        assert_eq!(ids, (0..ids.len() as u32).collect::<Vec<_>>());
    }
}

// ------------------------------------------------------------------------------------------------
// Example programs
// ------------------------------------------------------------------------------------------------

#[test]
fn example_programs_parse_without_errors() {
    for (name, src) in [
        ("dlist.oof", include_str!("testdata/dlist.oof")),
        ("tree.oof", include_str!("testdata/tree.oof")),
        ("tour.oof", include_str!("testdata/tour.oof")),
    ] {
        let (module, errors) = parse_module(src);
        assert!(errors.is_empty(), "{}: {:?}", name, errors);
        assert!(!module.items.is_empty());
    }
}

#[test]
fn dlist_structure() {
    let module = m(include_str!("testdata/dlist.oof"));
    // use, Node, List, impl List, main
    assert_eq!(module.items.len(), 5);
    let ItemKind::Impl(im) = &module.items[3].kind else { panic!() };
    assert_eq!(im.items.len(), 4);
    let ItemKind::Fn(push) = &im.items[1].kind else { panic!() };
    assert_eq!(push.sig.receiver, Some(Receiver { mutable: true }));
    let body = push.body.as_ref().unwrap();
    assert_eq!(stmt_sx(&body.stmts[0]), "(local None *mut Node node (new (call Node value none (. this tail))))");
    assert_eq!(stmt_sx(&body.stmts[1]), "(local None &mut Node new_tail (&mut (deref node)))");
}

// ------------------------------------------------------------------------------------------------
// Robustness: the parser must never panic
// ------------------------------------------------------------------------------------------------

const SOUP: &[&str] = &[
    "u32", "x", "Foo", "_", "sync", "(", ")", "[", "]", "{", "}", ";", ",", ".", "..", "..=", "::", ":", ":=", "=",
    "==", "<", ">", "+", "-", "*", "&", "&&", "|", "||", "!", "!!", "?", "??", "?!", "#", "@", "@!", "=>", "'l", "1",
    "2.5", "'c'", "\"s\"", "if", "else", "while", "loop", "for", "in", "match", "with", "unsafe", "fn", "new",
    "return", "break", "continue", "oof", "catch", "as", "mut", "var", "unpack", "struct", "class", "enum", "errset",
    "lock", "context", "\n", "\n", "\n", "// c\n",
    "static", "trait", "impl", "extern", "use", "ext", "pub", "override", "some", "none", "this", "Self",
    "typeof", "sizeof", "discard", "assume", "true", "all", "$",
];

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize
    }
}

#[test]
fn random_token_soup_does_not_panic() {
    let mut rng = Lcg(0x5eed);
    for _ in 0..3000 {
        let len = rng.next() % 60;
        let src: Vec<&str> = (0..len).map(|_| SOUP[rng.next() % SOUP.len()]).collect();
        let src = src.join(" ");
        let _ = parse_module(&src);
        let _ = parse_expr(&src);
        let _ = parse_type(&src);
        // also inside a function body, where statements are parsed
        let _ = parse_module(&format!("u0 f() {{ {} }}", src));
    }
}

#[test]
fn truncated_and_mutated_programs_do_not_panic() {
    let mut rng = Lcg(42);
    for src in [include_str!("testdata/tour.oof"), include_str!("testdata/dlist.oof"), include_str!("testdata/tree.oof")]
    {
        let boundaries: Vec<usize> = (0..=src.len()).filter(|&i| src.is_char_boundary(i)).collect();
        for &end in boundaries.iter().step_by(7) {
            let (_, errors) = parse_module(&src[..end]);
            // a prefix of a valid program is either valid or produces an error, never a panic
            let _ = errors;
        }
        // delete a random token-sized chunk
        for _ in 0..200 {
            let a = boundaries[rng.next() % boundaries.len()];
            let b = (a + rng.next() % 12).min(src.len());
            if src.is_char_boundary(b) {
                let mutated = format!("{}{}", &src[..a], &src[b..]);
                let _ = parse_module(&mutated);
            }
        }
    }
}

#[test]
fn deeply_nested_input_is_rejected_without_overflow() {
    let n = 20_000;
    let cases = [
        "(".repeat(n),
        format!("{}x{}", "(".repeat(n), ")".repeat(n)),
        "[".repeat(n),
        "-".repeat(n) + "x",
        "&".repeat(n) + "x",
        format!("x{}", ".f".repeat(n)),
        format!("x{}", "()".repeat(n)),
        format!("x{}", " + x".repeat(n)),
        format!("x{}", " else x".repeat(n)),
        format!("if x {{}}{}", " else if x {}".repeat(n)),
        "?".repeat(n) + "u8",
        "{".repeat(n),
        format!("match x {{ {} => 1 }}", "some(".repeat(n)),
        format!("fn {}", "fn ".repeat(n)),
        "() => ".repeat(n) + "x",
        "new ".repeat(n) + "x",
    ];
    for src in &cases {
        let (_, errors) = parse_expr(src);
        assert!(!errors.is_empty());
        let _ = parse_type(src);
        let (_, errors) = parse_module(&format!("u0 f() {{ {}; }}", src));
        assert!(!errors.is_empty());
    }
    // moderately nested input is fine
    let src = format!("{}x{}", "(".repeat(50), ")".repeat(50));
    assert!(parse_expr(&src).1.is_empty());
}

/// Parsing on parallel threads runs on parser stacks too, so deeply nested input is rejected there without overflow.
#[test]
fn parser_threads_have_parser_stacks() {
    let sources = ["u0 f() {}".to_string(), format!("u0 g() {{ {}; }}", "(".repeat(20_000))];
    let errors = std::sync::Mutex::new(Vec::new());
    on_parser_threads(&sources, |src| errors.lock().unwrap().push(parse_module(src).1.len()));
    let mut errors = errors.into_inner().unwrap();
    errors.sort();
    assert_eq!(errors[0], 0);
    assert!(errors[1] > 0);
}

// ------------------------------------------------------------------------------------------------
// Optional semicolons (line breaks end statements)
// ------------------------------------------------------------------------------------------------

#[test]
fn program_without_semicolons() {
    let src = "@copy struct Point(i32 x, i32 y)
i32 main() {
    p := Point(23, 54)
    x, y := p
    mut r := 0
    if x > 0 {
        r = 89
    }
    r
}
";
    let module = m(src);
    assert_eq!(module.items.len(), 2);
    let ItemKind::Fn(f) = &module.items[1].kind else { panic!() };
    assert_eq!(
        block_sx(f.body.as_ref().unwrap()),
        "{(local None := p (call Point 23 54)); (unpack [x, y] p); (local Mut := r 0); \
         (if (> x 0) {tail (= r 89)} _) nosemi; tail r}"
    );
}

#[test]
fn line_breaks_end_statements_only_where_the_next_line_can_start_one() {
    // method chains continue on the next line
    assert_eq!(body("x := a\n  .f()\n  .g(1)\nx"), "{(local None := x (mcall (mcall a f) g 1)); tail x}");
    // `-`, `*`, `&`, `(`, `[`, `!` start new statements
    assert_eq!(body("a\n-b"), "{a nosemi; tail (neg b)}");
    assert_eq!(body("f\n(x)"), "{f nosemi; tail (paren x)}");
    assert_eq!(body("a\n*p = 1"), "{a nosemi; tail (= (deref p) 1)}");
    assert_eq!(body("a\n[1, 2]"), "{a nosemi; tail [1, 2]}");
    assert_eq!(body("a\n&b"), "{a nosemi; tail (& b)}");
    assert_eq!(body("f()\n!b"), "{(call f) nosemi; tail (not b)}");
    // also after the type of `as` and after an error variant
    assert_eq!(body("w := k as f64\n[]usize c = d"), "{(local None := w (as k f64)); (local None []usize c d)}");
    assert_eq!(body("x := y as Foo\n[1]"), "{(local None := x (as y Foo)); tail [1]}");
    assert_eq!(
        body("x := f() catch return oof::Bad\n(x, x)"),
        "{(local None := x (catch (call f) (return (oof ::Bad)))); tail (tuple x x)}"
    );
    // other operators continue the previous line, also when the line ends with an operator
    assert_eq!(body("x := a else\n b"), "{(local None := x (else a b))}");
    assert_eq!(body("x := a\n else b"), "{(local None := x (else a b))}");
    assert_eq!(body("x := a\n + b\n == c"), "{(local None := x (== (+ a b) c))}");
    assert_eq!(body("a\n = 3"), "{tail (= a 3)}");
    assert_eq!(body("x := a +\n -b"), "{(local None := x (+ a (neg b)))}");
    assert_eq!(body("x := f()\n!!"), "{(local None := x (abort (call f)))}");
    assert_eq!(body("x := o\n?!"), "{(local None := x (unwrap o))}");
    assert_eq!(body("x := f()\n catch { 0 }"), "{(local None := x (catch (call f) {tail 0}))}");
    assert_eq!(body("x := y\n as u8"), "{(local None := x (as y u8))}");
    // `else` on the next line joins the `if`
    assert_eq!(body("if c {}\nelse {}"), "{tail (if c {} {})}");
    // inside parentheses and brackets line breaks are insignificant
    assert_eq!(body("f(a\n-b,\n(c))"), "{tail (call f (- a b) (paren c))}");
    assert_eq!(body("x := [a\n-b]"), "{(local None := x [(- a b)])}");
    assert_eq!(body("x := (a\n*b)"), "{(local None := x (paren (* a b)))}");
    // but blocks inside brackets make them significant again
    assert_eq!(body("f(() => { a\n-b })"), "{tail (call f (lambda () {a nosemi; tail (neg b)}))}");
    // jump operands must start on the same line
    assert_eq!(body("if c { return\n}"), "{tail (if c {tail (return _)} _)}");
    assert_eq!(body("loop { break\nf() }"), "{tail (loop {(break _) nosemi; tail (call f)})}");
    // two expressions on one line still need `;`
    assert_eq!(module_errors("u0 f() { a() b }")[0].0, "expected `;` or a line break, found identifier `b`");
}

#[test]
fn semicolons_remain_valid_and_are_recorded() {
    assert_eq!(body("f();\ng()"), "{(call f); tail (call g)}");
    assert_eq!(body("f()\ng();"), "{(call f) nosemi; (call g)}");
    // a `;`-terminated last expression is not the tail
    let module = m("i32 f() { 1; }");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    let b = f.body.as_ref().unwrap();
    assert!(b.tail.is_none());
    assert!(matches!(b.stmts[0].kind, StmtKind::Expr { semi: true, .. }));
    let module = m("i32 f() { if c { 1 } else { 2 }; }");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert!(f.body.as_ref().unwrap().tail.is_none());
}

#[test]
fn declarations_end_at_line_breaks() {
    assert_eq!(body("i32 x\nx = 3"), "{(local None i32 x _); tail (= x 3)}");
    assert_eq!(body("mut *Node n\nn = f()"), "{(local Mut *Node n _); tail (= n (call f))}");
    assert_eq!(body("i32 x = 1\ni32 y = x"), "{(local None i32 x 1); (local None i32 y x)}");
    assert_eq!(body("{ i32 x }"), "{tail {(local None i32 x _)}}");
    // a name on the next line is not part of a declaration
    assert_eq!(body("a\nb = 3"), "{a nosemi; tail (= b 3)}");
    assert_eq!(body("Foo\nbar()"), "{Foo nosemi; tail (call bar)}");
}

#[test]
fn items_without_semicolons() {
    let src = "@!static
use std.io
use std.io::{ println as say }
ext u64 as Meters
use IoErr | ParseErr as App
i32 X = 3
u32 Y = X
  + 1
trait T {
    u0 .f()
    u0 .g() !E
    u0 .h() { }
}
extern \"C\" {
    usize strlen(#char s)
}
u0 main() {}
";
    let module = m(src);
    assert_eq!(module.items.len(), 9);
    let ItemKind::Static(st) = &module.items[5].kind else { panic!() };
    assert_eq!(sx(&st.value), "(+ X 1)");
    let ItemKind::Trait(tr) = &module.items[6].kind else { panic!() };
    assert_eq!(tr.items.len(), 3);
    let ItemKind::Extern(ex) = &module.items[7].kind else { panic!() };
    assert_eq!(ex.items.len(), 1);
    // two items on one line still need `;`
    assert_eq!(module_errors("use a.b use c")[0].0, "expected `;` or a line break, found keyword `use`");
}

#[test]
fn recovery_stops_at_line_breaks() {
    let (module, errors) = parse_module("u0 f() {\n x := )\n y := 2\n y\n}");
    assert_eq!(errors.len(), 1, "{:?}", errors);
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(local None := y 2); tail y}");
}

/// The names of the functions of a module and of the members of its impls, in order.
fn fn_names(module: &Module) -> Vec<String> {
    let mut names = Vec::new();
    for item in &module.items {
        match &item.kind {
            ItemKind::Fn(f) => names.push(f.sig.name.name.clone()),
            ItemKind::Impl(imp) => names.extend(imp.items.iter().filter_map(|m| match &m.kind {
                ItemKind::Fn(f) => Some(f.sig.name.name.clone()),
                _ => None,
            })),
            _ => {}
        }
    }
    names
}

#[test]
fn unclosed_blocks_end_before_the_next_item() {
    // half-written code: the blocks of `f` and its `if` are not closed; `g` and `S` stay items of their own
    let src = "u0 f() {\n    if x {\n        y()\n\nu32 g(u32 a) {\n    a\n}\n@copy struct S(u32 v)\n";
    let (module, errors) = parse_module(src);
    let msgs: Vec<_> = errors.iter().map(|e| (e.msg.as_str(), &src[e.span.lo..e.span.hi])).collect();
    let expected = "expected `}` to close this block before the next item";
    assert_eq!(msgs, vec![(expected, "{"), (expected, "{")]);
    assert_eq!(errors[0].span.lo, src.find('{').unwrap());
    let next_item = src.find("u32 g").unwrap();
    assert_eq!(errors[0].labels.iter().map(|(span, _)| span.lo).collect::<Vec<_>>(), vec![next_item]);
    assert!(errors[0].notes.iter().any(|n| n.starts_with("hint: ")));
    assert_eq!(fn_names(&module), vec!["f", "g"]);
    assert_eq!(module.items.len(), 3);
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(if x {(call y) nosemi} _) nosemi}");

    // methods: the next member at the indentation of the unclosed one, and items with attributes and keywords
    let (module, errors) = parse_module("impl S {\n    u0 mut.a() {\n        x()\n    u0 .b() {}\n}\n@test\nu0 c() {}");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(fn_names(&module), vec!["a", "b", "c"]);
    let (module, errors) = parse_module("u0 f() {\n  x()\nuse std.io\npub u0 g[T](T t) {}");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(fn_names(&module), vec!["f", "g"]);

    // a field access being typed: the return type of the next item is not its field name
    let src = "u0 f(P p) {\n    q := p.\n\nu32 g() { 1 }\n";
    let msgs: Vec<_> = parse_module(src).1.into_iter().map(|e| (e.msg, src[e.span.lo..e.span.hi].to_string())).collect();
    assert_eq!(
        msgs,
        vec![
            ("expected `}` to close this block before the next item".into(), "{".into()),
            ("expected a field or method name after `.`, found the next item".into(), ".".into()),
        ]
    );
    assert_eq!(fn_names(&parse_module(src).0), vec!["f", "g"]);
}

/// Half-written code keeps what it can be checked by (and completed in): the receiver of a `.` without a name, and
/// a function cut off by the end of the file.
#[test]
fn half_written_members_and_blocks_at_the_end_of_the_file_are_kept() {
    let src = "u0 f(P p) {\n    q := p.\n    r := p.\n}\n";
    let (module, errors) = parse_module(src);
    let msgs: Vec<&str> = errors.iter().map(|e| e.msg.as_str()).collect();
    let expected = "expected the name of a field or method after `.`, found";
    assert_eq!(msgs, vec![format!("{expected} the next statement"), format!("{expected} `}}`")]);
    assert!(errors.iter().all(|e| e.notes.iter().any(|n| n.starts_with("hint: "))));
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(local None := q p); (local None := r p)}");

    let (module, errors) = parse_module("u0 f() {\n    if x {\n        y()\n");
    assert_eq!(errors.len(), 1, "one error for both unclosed blocks: {errors:?}");
    assert_eq!(errors[0].msg, "expected `}`, found end of input");
    assert_eq!(fn_names(&module), vec!["f"]);
}

#[test]
fn statements_that_look_like_items_stay_in_the_block() {
    // indented further than the item, or not a function header: statements of the block
    let (module, errors) = parse_module("u0 f() {\n  u32 g(x)\n}\nu0 h() {\nu32 x = 1\nfoo(x)\nv.push(x)\n}");
    assert!(errors.iter().all(|e| !e.msg.contains("close this block")), "{errors:?}");
    assert_eq!(fn_names(&module), vec!["f", "h"]);
    let ItemKind::Fn(h) = &module.items[1].kind else { panic!() };
    assert_eq!(block_sx(h.body.as_ref().unwrap()), "{(local None u32 x 1); (call foo x) nosemi; tail (mcall v push x)}");
}

#[test]
fn empty_and_all_are_identifiers() {
    assert_eq!(e("List::empty()"), "(call List::empty)");
    assert_eq!(e("all + empty"), "(+ all empty)");
    let ItemKind::Fn(f) = only_item("u32 f() !all { 0 }").kind else { panic!() };
    assert_eq!(f.sig.error_ty.as_ref().map(ty_str).as_deref(), Some("all"));
}

#[test]
fn attribute_names_may_be_keywords() {
    let module = m("@!static\n@static @test @override u0 f() {}");
    assert_eq!(module.attrs[0].name.name, "static");
    assert_eq!(
        module.items[0].attrs.iter().map(|a| a.name.name.as_str()).collect::<Vec<_>>(),
        vec!["static", "test", "override"]
    );
}

/// A missing closing delimiter names the delimiter that is still open, and the expected token as the fix.
#[test]
fn unexpected_tokens_name_the_open_delimiter() {
    let src = "u0 f() { g(1, 2 }";
    let (_, errors) = parse_module(src);
    let e = &errors[0];
    assert!(e.msg.starts_with("expected"), "{e:?}");
    assert_eq!(e.labels, vec![(Span::new(10, 11), "the `(` opened here is not closed yet".to_string())]);
    assert!(e.notes[0].starts_with("hint: write"), "{:?}", e.notes);
}

// ------------------------------------------------------------------------------------------------
// Conditions (D86, D148)
// ------------------------------------------------------------------------------------------------

#[test]
fn parameter_conditions() {
    let ItemKind::Fn(f) = only_item("f32 div(f32 a, f32 b: b != 0 && b != a) { a / b }").kind else { panic!() };
    assert!(f.sig.params[0].cond.is_none());
    assert_eq!(sx(f.sig.params[1].cond.as_ref().unwrap()), "(&& (!= b 0) (!= b a))");
    let ItemKind::Fn(f) = only_item("u32 at([]u32 xs, usize i: i < xs.len, mut u8 n: n > 0)").kind else { panic!() };
    assert_eq!(sx(f.sig.params[1].cond.as_ref().unwrap()), "(< i (. xs len))");
    assert!(f.sig.params[2].is_mut && f.sig.params[2].cond.is_some());
}

#[test]
fn function_types_with_named_parameters_and_conditions() {
    assert_eq!(t("fn u32 (u32 a, u32 b: b != 0)"), "fn u32 (u32 a, u32 b: (!= b 0))");
    assert_eq!(t("fn u0 (u8, &mut u8 x)"), "fn u0 (u8, &mut u8 x)");
}

#[test]
fn variable_conditions() {
    assert_eq!(body("u32 x: x > 10 = 20;"), "{(local None u32 x: (> x 10) 20)}");
    assert_eq!(body("mut y: y > 3 = 4;"), "{(local Mut := y: (> y 3) 4)}");
    assert_eq!(body("sync u32 n: n > 10 = 20;"), "{(local Sync u32 n: (> n 10) 20)}");
    assert_eq!(body("u32 z: z < 4;"), "{(local None u32 z: (< z 4) _)}");
    // the condition ends before `=`: assignments are no conditions
    assert_eq!(body("x: x == 1 = 1;"), "{(local None := x: (== x 1) 1)}");
}

#[test]
fn global_conditions() {
    let ItemKind::Static(s) = only_item("u32 limit: limit > 10 = 20").kind else { panic!() };
    assert_eq!(sx(s.cond.as_ref().unwrap()), "(> limit 10)");
    let ItemKind::Static(s) = only_item("sync u32 n: n > 10 = 20").kind else { panic!() };
    assert_eq!((s.modifier, s.cond.is_some()), (DeclModifier::Sync, true));
}

/// `T[] x` (as in C or Java) names the whole element type and is still parsed as a declaration.
#[test]
fn brackets_after_a_type() {
    let src = "u0 f() {\n    []char[] inputs = [\"a\"]\n}";
    let (module, errors) = parse_module(src);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let e = &errors[0];
    assert_eq!(e.msg, "`[]` after a type: array types are written with the brackets first");
    assert_eq!(&src[e.span.lo..e.span.hi], "[]");
    assert_eq!(e.labels.iter().map(|(s, m)| (&src[s.lo..s.hi], m.as_str())).collect::<Vec<_>>(), [("[]char", "the element type `[]char`")]);
    assert!(e.notes.contains(&"hint: write `[[]char; N]` with the number of elements, or `[[]char]`".to_string()));
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!() };
    assert_eq!(block_sx(f.body.as_ref().unwrap()), "{(local None []char inputs [\"a\"])}");
    assert_eq!(module_errors("u32[] x = 1").len(), 1);
}

#[test]
fn joint_assignments() {
    assert_eq!(body("a, b = b, a"), "{(joint [a b] [b a])}");
    assert_eq!(body("p.x, p.y = 1, 2"), "{(joint [(. p x) (. p y)] [1 2])}");
    assert_eq!(body("a, xs[i] = 1, 2"), "{(joint [a (idx xs i)] [1 2])}");
    assert_eq!(body("a, *l = 1, 2"), "{(joint [a (deref l)] [1 2])}");
    // an unpacking declares with `:=`
    assert_eq!(body("a, b := t"), "{(unpack [a, b] t)}");
}

#[test]
fn postconditions_follow_the_signature() {
    let module = m("u32 max(u32 a, u32 b) ensure max >= a && max >= b { a }\nu32 f() !E ensure f > 0\n");
    let posts: Vec<String> = module
        .items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Fn(f) => f.sig.ensure.as_deref().map(sx),
            _ => None,
        })
        .collect();
    assert_eq!(posts, vec!["(&& (>= max a) (>= max b))", "(> f 0)"]);
}

/// `ensure c` is also a statement, and `ensure inv` after the head of a loop its invariant (D215).
#[test]
fn ensure_statements_and_loop_invariants() {
    assert_eq!(body("ensure x > 0\n x"), "{(ensure (> x 0)) nosemi; tail x}");
    assert_eq!(body("while i < n ensure i <= n { i += 1 }"), "{tail (while (< i n) (ensure (<= i n)) {tail (+= i 1)})}");
    assert_eq!(body("loop ensure a && b { }"), "{tail (loop (ensure (&& a b)) {})}");
    assert_eq!(body("for i in 0..n ensure s <= i { }"), "{tail (for i (.. 0 n) (ensure (<= s i)) {})}");
    assert_eq!(body("for (a, b) in ps ensure k > 0 { }"), "{tail (for (a, b) ps (ensure (> k 0)) {})}");
    // without `ensure`, a loop has no invariant
    assert_eq!(body("while c { }"), "{tail (while c {})}");
}

/// `assume` stands wherever `ensure` can: after a signature and after the head of a loop (D-2026-12-21j). The clause
/// is the condition wrapped in an `assume` expression.
#[test]
fn assume_clauses_follow_signatures_and_loop_heads() {
    let module = m("u32 day(u32 n) assume day <= 366 { n }\n");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!("a function") };
    assert_eq!(f.sig.ensure.as_deref().map(sx).as_deref(), Some("(assume (<= day 366))"));
    assert_eq!(body("while i < n assume i <= n { i += 1 }"), "{tail (while (< i n) (assume (<= i n)) {tail (+= i 1)})}");
    assert_eq!(body("loop assume a { }"), "{tail (loop (assume a) {})}");
    assert_eq!(body("for i in 0..n assume s <= i { }"), "{tail (for i (.. 0 n) (assume (<= s i)) {})}");
}

/// `decreases e` after the head of a loop (and its invariant) or after a function's signature is a measure; elsewhere
/// `decreases` is an ordinary name.
#[test]
fn measures_follow_loop_heads_and_signatures() {
    assert_eq!(body("while lo < hi decreases hi - lo { }"), "{tail (while (< lo hi) (decreases (- hi lo)) {})}");
    let both = "{tail (while (< i n) (ensure (<= i n)) (decreases (- n i)) {})}";
    assert_eq!(body("while i < n ensure i <= n decreases n - i { }"), both);
    assert_eq!(body("loop decreases k { }"), "{tail (loop (decreases k) {})}");
    assert_eq!(body("decreases := 1\n decreases"), "{(local None := decreases 1); tail decreases}");
    let module = m("u64 f(u64 n) ensure f <= n decreases n { n }\n");
    let ItemKind::Fn(f) = &module.items[0].kind else { panic!("a function") };
    assert_eq!(f.sig.decreases.as_deref().map(sx).as_deref(), Some("n"));
}

/// The names of the items of the module `src`, which has no syntax errors.
fn item_names(src: &str) -> Vec<String> {
    let name = |item: &Item| match &item.kind {
        ItemKind::Struct(s) => s.name.name.clone(),
        ItemKind::Enum(e) => e.name.name.clone(),
        _ => "?".into(),
    };
    m(src).items.iter().map(name).collect()
}

#[test]
fn types_declared_inside_a_struct_are_items_named_by_their_path() {
    let src = "struct A(struct B(enum C(X) c, struct D(u32 n) d) b, enum E(Y) e)\nstruct F(u32 n)";
    assert_eq!(item_names(src), ["A", "A::B", "A::B::C", "A::B::D", "A::E", "F"]);
}

#[test]
fn a_nested_declaration_has_the_attributes_and_visibility_written_before_it() {
    let src = "struct Err(\n    @copy\n    @name(\"kind\")\n    pub enum Kind(\n        BAD,\n        EOF\n    ) kind,\n    pub usize at\n)";
    let items = m(src).items;
    let (ItemKind::Struct(outer), ItemKind::Enum(kind)) = (&items[0].kind, &items[1].kind) else { panic!("{items:#?}") };
    let names = |attrs: &[Attribute]| -> Vec<String> { attrs.iter().map(|a| a.name.name.clone()).collect() };
    // `@copy` belongs to the type; an attribute that the language does not know may be a generator's, for the field
    assert_eq!((names(&items[1].attrs), names(&outer.fields[0].attrs)), (vec!["copy".into()], vec!["name".into()]));
    assert!(items[1].is_pub && outer.fields[0].is_pub && kind.kind.copy.is_some());
    // the item starts with its first attribute, like at the top level, and its name is where it is written
    let text = |s: Span| &src[s.lo..s.hi];
    assert!(text(items[1].span).starts_with("@copy") && text(items[1].span).ends_with(')'));
    assert_eq!((text(kind.name.span), text(outer.fields[0].span)), ("Kind", "pub enum Kind"));
}

#[test]
fn a_nested_type_has_the_type_parameters_of_its_struct() {
    let items = m("struct Tree[K, V: Ord](struct Node(K key, V value) root)").items;
    let ItemKind::Struct(node) = &items[1].kind else { panic!("{items:#?}") };
    let params: Vec<(&str, usize)> = node.generics.iter().map(|g| (g.name.name.as_str(), g.bounds.len())).collect();
    assert_eq!(params, [("K", 0), ("V", 1)]);
}

/// The search for names in a type starts at every bracket, but parses nothing twice for each of them.
#[test]
fn nested_array_types_in_brackets_take_no_exponential_time() {
    let nested = (0..60).fold("0".to_string(), |inner, _| format!("a[[x; {inner}]]"));
    let (_, errors) = parse_module(&format!("u8 main() {{ {nested} }}"));
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn the_holes_of_f_strings_are_parsed_on_their_own() {
    // the same tokens at the same positions of holes, of nested f-strings and of the file mean different things
    let holes = ["a[(i)]", "f[(u8 a, u32 b)](1)", "a[(i + 1) - 1]", "f[[(u8 a, u8 b); 3]](1)"];
    let alone = holes.map(e);
    for (i, first) in holes.iter().enumerate() {
        for (k, second) in holes.iter().enumerate() {
            let both = e(&format!(r#"f"{{{first}}}{{{second}}}""#));
            assert!(both.contains(&alone[i]) && both.contains(&alone[k]), "{both}");
            let nested = e(&format!(r#"f"{{{first}}}{{f"{{{second}}}"}}{{{first}}}""#));
            assert!(nested.contains(&alone[i]) && nested.contains(&alone[k]), "{nested}");
        }
        // the tokens of the file before and after the f-string
        let file = body(&format!(r#"{first}; f"{{{first}}}"; {first}"#));
        assert_eq!(file.matches(&alone[i]).count(), 3, "{file}");
    }
}

#[test]
fn tuples_with_names() {
    assert_eq!(t("(u32 x, [u8] y,)"), "(u32 x, [u8] y)");
    // the result of a function type with names, and its parameters
    assert_eq!(t("fn (u32 q, u32 r) (u32 a, u32 b)"), "fn (u32 q, u32 r) (u32 a, u32 b)");
    assert_eq!(e("(x: 1, y: a + 2)"), "(tuple x=1 y=(+ a 2))");
    assert_eq!(e("f((x: 1, y: 2), z: 3)"), "(call f (tuple x=1 y=2) z:3)");
    // declarations, values and lambdas at the start of a statement
    assert_eq!(body("(u32 x, u32 y) p = (1, 2)"), "{(local None (u32 x, u32 y) p (tuple 1 2))}");
    assert_eq!(body("(a, b)"), "{tail (tuple a b)}");
    assert_eq!(body("(x: a, y: b)"), "{tail (tuple x=a y=b)}");
    assert!(body("(u32 x, u32 y) => x + y").starts_with("{tail (lambda"));
    // type arguments
    assert_eq!(e("f[(u32 x, u32 y)](1)"), "(call f::[(u32 x, u32 y)] 1)");
    assert_eq!(e("f[[(u32 x, u32 y)]](1)"), "(call f::[[(u32 x, u32 y)]] 1)");
    assert_eq!(fn_bodies("(u32 q, u32 r) divide(u32 a) { (a, a) }"), ["{tail (tuple a a)}"]);
}

#[test]
fn errors_in_the_names_of_tuples() {
    let errors = |src: &str| module_errors(&format!("u0 f() {{ {src} }}"));
    let error = |msg: &str, at: &str| vec![(msg.to_string(), at.to_string())];
    assert_eq!(errors("(u32 x, u32) p = q"), error("only some elements of the tuple have names", "u32"));
    assert_eq!(errors("p := (x: 1, 2)"), error("only some elements of the tuple have names", "2"));
    assert_eq!(errors("(u32 x, u32 x) p = q"), error("two elements of the tuple have the same name", "x"));
    assert_eq!(errors("(u32 x) p = q"), error("a tuple has at least two elements", "(u32 x)"));
    assert_eq!(errors("p := (x: 1)"), error("a tuple has at least two elements", "(x: 1)"));
}
