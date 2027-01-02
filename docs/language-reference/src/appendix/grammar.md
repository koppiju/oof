# Appendix: Grammar

This page collects the grammar of the whole language, as the compiler reads it. The [notation](../notation.md) is the
same as in the other chapters. The chapters explain what the constructs mean and which further rules apply. For example,
the grammar allows a constant in a trait, but the language does not.

## Lexical structure

See [Lexical structure](../lexical/index.md).

```ebnf
identifier     = ( letter | "_" ) { letter | digit | "_" } ;       // not a keyword
letter         = "a" .. "z" | "A" .. "Z" ;
digit          = "0" .. "9" ;

keyword        = "as" | "assume" | "break" | "catch" | "class" | "context" | "continue" | "discard" | "else"
               | "ensure" | "enum" | "ext" | "extern" | "false" | "fn" | "for" | "if" | "impl" | "in" | "lock"
               | "loop" | "match" | "mut" | "new" | "none" | "oof" | "override" | "pub" | "return" | "Self"
               | "sizeof" | "some" | "static" | "struct" | "this" | "trait" | "true" | "typeof" | "unreachable"
               | "unsafe" | "use" | "while" ;      // "class", "context" and "static" are reserved

line_comment   = "//" { any character except line feed } ;
block_comment  = "/*" { any character } "*/" ;     // may contain other block comments

literal        = int_literal | float_literal | char_literal | string_literal | f_string | "true" | "false" ;
int_literal    = ( dec_digits | "0x" hex_digits | "0b" bin_digits | "0o" oct_digits ) [ int_suffix ] ;
dec_digits     = digit { digit | "_" } ;
hex_digits     = hex_digit { hex_digit | "_" } ;
hex_digit      = digit | "a" .. "f" | "A" .. "F" ;
bin_digits     = ( "0" | "1" ) { "0" | "1" | "_" } ;
oct_digits     = ( "0" .. "7" ) { "0" .. "7" | "_" } ;
int_suffix     = "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" ;
float_literal  = dec_digits "." dec_digits [ exponent ] [ float_suffix ]
               | dec_digits exponent [ float_suffix ]
               | dec_digits float_suffix ;
exponent       = ( "e" | "E" ) [ "+" | "-" ] dec_digits ;
float_suffix   = "f32" | "f64" ;
char_literal   = "'" ( ascii character except "'", "\" and line feed | escape ) "'" ;
string_literal = '"' { utf-8 character except '"', "\" and line feed | escape } '"'
               | "r" { "#" } '"' { utf-8 character except line feed } '"' { "#" }     // the same number of "#"
               | '"""' line break { line } '"""'                  // the lines hold characters and escapes
               | "r" { "#" } '"""' line break { line } '"""' { "#" } ;    // without escapes
f_string       = 'f"' { f_char } '"'
               | 'f"""' line break { line } '"""' ;               // the lines hold `f_char`
f_char         = utf-8 character except '"', "\", "{", "}" and line feed | escape | "{{" | "}}" | hole ;
hole           = "{" expression [ ":" format_spec ] "}" ;     // `\"` in the expression stands for `"`
format_spec    = [ [ ascii character ] ( "<" | ">" | "^" ) ] [ "#" ] [ "0" ] [ dec_digits ] [ "." dec_digits ]
                 [ "x" | "X" | "o" | "b" ]
               | "trace" ;
escape         = "\n" | "\r" | "\t" | "\0" | "\\" | "\'" | "\"" | "\x" hex_digit hex_digit ;

terminator     = ";" | line break ;
```

`sync`, `own`, `spawn`, `code`, `attr`, `assert` and `decreases` have a meaning only at the places where the rules below
name them. Elsewhere they are ordinary identifiers.

Punctuation (the longest match counts):

```ebnf
punctuation    = "+%=" | "-%=" | "*%=" | "+|=" | "-|=" | "<<=" | ">>=" | "..=" | "?->"
               | "+%" | "-%" | "*%" | "+|" | "-|" | "==" | "!=" | "<=" | ">=" | "&&" | "||" | "<<" | ">>"
               | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^="
               | "::" | ":=" | ".." | "=>" | "->" | "!!" | "?!" | "?."
               | "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "~" | "!" | "=" | "<" | ">"
               | "." | "," | ";" | ":" | "@" | "$" | "#" | "?" | "(" | ")" | "[" | "]" | "{" | "}" ;
```

[Statement termination](../expr/blocks.md#statement-termination) says when a line break ends a statement. Before a
closing `}` and at the end of the file, the terminator may be left out.

## Modules and items

See [Modules and items](../items/index.md) and its sections.

```ebnf
module          = { inner_attribute } { item | static_assert } ;
static_assert   = "assert" "(" expression ")" ;               // checked at compile time
item            = { attribute } [ "pub" ] item_kind ;
item_kind       = use_decl | ext_decl | struct_decl | enum_decl | union_enum_decl | attr_decl
                | function_decl | global_decl | trait_decl | impl_decl | extern_block ;

attribute       = "@" attr_name [ attr_args ] ;
inner_attribute = "@" "!" attr_name [ attr_args ] ;
attr_name       = identifier | keyword ;
attr_args       = "(" [ expression { "," expression } [ "," ] ] ")" ;

path            = ( identifier | "Self" ) { "::" identifier } ;

// use and ext                                                (Modules and use, ext)
use_decl        = "use" module_path [ "as" identifier ] terminator
                | "use" module_path "::" ( "*" | entries ) terminator
                | "use" named_type terminator ;
ext_decl        = "ext" module_path "::" entries terminator
                | "ext" named_type terminator ;
module_path     = [ "." ] identifier { "." identifier } ;     // starts with ".", "src", "std", "sal", "cix" or "dep"
entries         = entry | "{" [ entry { "," entry } [ "," ] ] "}" ;
entry           = { attribute } identifier { "::" identifier } [ "as" identifier ] ;
named_type      = type "as" identifier [ generic_params ] ;

// type declarations                                          (Structs, Enums)
struct_decl     = "struct" identifier [ generic_params ] "(" [ field { "," field } [ "," ] ] ")" ;
field           = { attribute } [ "pub" ] ( type | nested_type ) identifier [ condition ] [ default_value ] ;
nested_type     = ( "struct" | "enum" ) identifier "(" .. ")" ;                  // as above, without type parameters
enum_decl       = "enum" identifier [ generic_params ] "(" [ variant { "," variant } [ "," ] ] ")" ;
variant         = { attribute } identifier [ "=" const_expr ]                    // without a payload
                | { attribute } identifier "(" [ type { "," type } [ "," ] ] ")"
                | { attribute } identifier "(" payload_field { "," payload_field } [ "," ] ")" ;
payload_field   = type identifier [ default_value ] ;
union_enum_decl = "enum" identifier "=" union_member { "|" union_member } terminator ;
union_member    = path [ type_args ] ;

// functions                                                  (Functions, Conditions, Termination)
function_decl   = [ "override" ] [ "unsafe" ] type fn_name [ generic_params ] "(" [ params ] ")" [ error_clause ]
                  [ ensure_clause ] [ decreases_clause ] ( body | terminator ) ;
fn_name         = identifier                                   // function without a receiver
                | "." identifier                               // method that reads its receiver
                | "mut" "." identifier ;                       // method that changes its receiver
body            = block | "=>" expression ;                    // `=> e` is the block `{ e }`
params          = param { "," param } [ "," ] ;
param           = { attribute } [ "mut" ] type identifier [ condition ] [ default_value ] ;
default_value   = "=" expression ;
condition       = ":" range_expr ;
error_clause    = "!" type ;
ensure_clause   = ( "ensure" | "assume" ) expression ;         // postcondition, or invariant of a loop
decreases_clause = "decreases" expression ;                    // measure of a recursion or a loop
generic_params  = "[" [ generic_param { "," generic_param } [ "," ] ] "]" ;
generic_param   = identifier [ ":" bounds ]                    // type parameter
                | type identifier [ condition ] ;              // const parameter: `usize N`
bounds          = path { "+" path } ;

// global variables                                           (Global variables)
global_decl     = [ "mut" | "sync" ] type identifier ( [ condition ] "=" | ":=" ) const_expr terminator ;
const_expr      = expression ;                                 // restricted, see Constant expressions

// traits and impls                                           (Traits and implementations)
trait_decl      = "trait" identifier [ generic_params ] [ ":" supertrait { "+" supertrait } ] "{" { member } "}" ;
supertrait      = path [ type_args ] ;
impl_decl       = "impl" [ path [ type_args ] "for" ] type "{" { member } "}" ;     // bounds: see below
member          = { attribute } [ "pub" ] ( function_decl | global_decl ) ;          // only an `impl` has constants

// foreign functions                                          (extern)
extern_block    = "extern" string_literal "{" { member } "}" ;

// own attributes                                             (Annotations)
attr_decl       = "attr" "(" [ attr_target { "," attr_target } [ "," ] ] ")" "for" path { "," path } identifier
                  "(" [ attr_param { "," attr_param } [ "," ] ] ")" ;
attr_param      = type identifier [ "=" expression ] ;
attr_target     = identifier | keyword ;                       // `struct`, `field`, ...
```

The header of an `impl` introduces its type parameters itself. Where a parameter occurs there, its bounds may follow:
`impl Stack[T: Eq + Hash]`, `impl []T: Eq` ([Generic impls](../types/generics.md#generic-impls)).

## Statements and blocks

See [Blocks and declarations](../expr/blocks.md) and [Statements](../expr/index.md#statements).

```ebnf
block           = "{" { statement terminator } [ statement ] "}" ;   // no terminator is needed after a closing `}`
statement       = declaration | unpacking | joint_assign | expression ;
declaration     = [ modifier ] type identifier [ condition ] [ "=" expression ]
                | [ modifier ] [ type ] identifier ":=" expression
                | [ modifier ] identifier condition "=" expression ;
modifier        = "mut" | "sync" ;
unpacking       = unpack_target "," unpack_target { "," unpack_target } ":=" expression ;
unpack_target   = [ modifier ] identifier | "_" | ".." ;
joint_assign    = range_expr "," range_expr { "," range_expr } "=" range_expr { "," range_expr } ;
```

## Expressions

See [Expressions and statements](../expr/index.md), and [Operators](../expr/operators.md) for the table of precedences.

```ebnf
expression      = range_expr [ assign_op range_expr ] ;
assign_op       = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                | "+%=" | "-%=" | "*%=" | "+|=" | "-|=" ;
range_expr      = [ coalesce ] ( ".." | "..=" ) [ coalesce ] | coalesce ;
coalesce        = or_expr { "else" or_expr | "catch" catch_handler } ;
catch_handler   = [ identifier ] block { postfix_op }          // the operators apply to the whole expression
                | or_expr ;
or_expr         = and_expr { "||" and_expr } ;
and_expr        = eq_expr { "&&" eq_expr } ;
eq_expr         = ord_expr [ ( "==" | "!=" ) ord_expr ] ;
ord_expr        = bitor [ ( "<" | "<=" | ">" | ">=" ) bitor | ( "in" | "!" "in" ) in_operand ] ;
in_operand      = bitor | [ bitor ] ( ".." | "..=" ) [ bitor ] ;
bitor           = bitxor { "|" bitxor } ;
bitxor          = bitand { "^" bitand } ;
bitand          = shift { "&" shift } ;
shift           = additive { ( "<<" | ">>" ) additive } ;
additive        = mult { ( "+" | "-" | "+%" | "-%" | "+|" | "-|" ) mult } ;
mult            = cast { ( "*" | "/" | "%" | "*%" ) cast } ;
cast            = prefix { "as" unary_type } ;
prefix          = ( "-" | "!" | "~" | "&" [ "mut" ] | "*" | "new" ) prefix
                | "new" "[" type "]"                            // empty growable array
                | "discard" coalesce
                | "unsafe" expression
                | postfix ;
postfix         = primary_expr { postfix_op } ;
postfix_op      = call_args
                | bracket_args                                  // index or type arguments
                | bracket_args "::" identifier                  // `Vector[u8]::empty`
                | "." int_literal                               // element of a tuple (or by name: `.x`)
                | ( "." | "?." ) identifier [ bracket_args ] [ call_args ]
                | ( "->" | "?->" ) identifier [ bracket_args ] call_args
                | "." "spawn" spawn_body                        // task of an executor
                | "!" | "!!" | "?!" ;
call_args       = "(" [ argument { "," argument } [ "," ] ] ")" ;
argument        = [ identifier ":" ] expression ;
bracket_args    = "[" [ bracket_arg { "," bracket_arg } [ "," ] ] "]" ;
bracket_arg     = expression | type ;

primary_expr    = literal
                | "none" | "some" "(" expression ")"
                | path
                | "this"
                | "(" expression ")"
                | "(" expression "," expression { "," expression } [ "," ] ")"                // tuple
                | "(" named_elem "," named_elem { "," named_elem } [ "," ] ")"                // tuple with names
                | list_literal
                | "typeof" "(" expression ")" | "sizeof" "(" type ")"
                | lambda
                | "thread" "::" "spawn" spawn_body
                | template
                | oof_expr
                | "unreachable" [ "(" string_literal ")" ]
                | block_like
                | jump_expr ;
named_elem      = identifier ":" expression ;
list_literal    = "[" [ expression { "," expression } [ "," ] ] "]"
                | "[" expression ";" expression "]" ;
lambda          = "(" [ lambda_param { "," lambda_param } [ "," ] ] ")" "=>" expression
                | identifier "=>" expression ;
lambda_param    = [ "mut" ] [ type ] identifier ;
spawn_body      = block | prefix ;                              // the second form must be a call
template        = "code" "{" { any token | "$" identifier | "$" "(" expression ")" } "}" ;
oof_expr        = "oof" "::" path [ call_args ] [ "!!" ]
                | "oof" expression [ "!!" ] ;
jump_expr       = "assume" expression
                | "ensure" expression
                | "return" [ expression ]
                | "break" [ expression ]
                | "continue" ;

block_like      = block | "unsafe" block | if_expr | loop_expr | while_expr | for_expr | match_expr | lock_block ;
if_expr         = "if" test body [ "else" ( if_expr | body | expression ) ] ;
test            = expression | pattern "=" expression ;
loop_expr       = "loop" [ ensure_clause ] [ decreases_clause ] body ;
while_expr      = "while" test [ ensure_clause ] [ decreases_clause ] body ;
for_expr        = "for" for_target "in" expression [ ensure_clause ] body ;
for_target      = [ "mut" | "&" [ "mut" ] ] [ type ] identifier
                | [ "&" [ "mut" ] ] "(" unpack_target { "," unpack_target } [ "," ] ")" ;
match_expr      = "match" expression "{" { match_arm } "}" ;
match_arm       = pattern [ "if" expression ] "=>" ( expression "," | block_like [ "," ] ) ;
lock_block      = "lock" lock_target { "," lock_target } block ;
lock_target     = prefix "as" [ "mut" | "frame" ] identifier ;  // the first part must be a place; `frame` is no keyword
```

What the rules do not show:

- Assignments, ranges, and the comparison operators of one level cannot be chained: `a < b < c` is an error.
- `else` and `catch` group to the left, but a `catch` after a `catch` handles the errors of the handler before it.
  If the right side of `else` or `catch` ends with `as T`, the conversion applies to the whole expression.
- An `else` in the body `=> e` of an `if` belongs to the `if`.
- In the condition of `if`, `while` and `match` arms, in the sequence of `for`, and in the clauses `ensure`, `assume` and
  `decreases`, a `=>` ends the expression, so a lambda needs parentheses there.
- A `(` whose matching `)` is followed by `=>` starts a lambda.
- The operand of `return`, `break`, `oof`, `assume`, `ensure` and `unsafe` reaches as far to the right as possible. A
  `!!` directly after the operand of `oof` belongs to `oof`.
- `new [X]` is an empty growable array if `X` is written like a type (a primitive type, or a name with a capital
  letter), and a list with one element otherwise.
- The comma after the last arm of a `match` may be left out.

## Patterns

See [Pattern matching](../expr/match.md).

```ebnf
pattern         = alternative { "|" alternative } ;
alternative     = "_"
                | [ "mut" ] identifier                                   // binds the value, or a variant or constant
                | literal_pat | string_literal
                | range_bound ( ".." | "..=" ) range_bound
                | "none"
                | "some" "(" pattern ")"
                | path [ "(" [ pattern { "," pattern } [ "," ] ] ")" ]   // variant or constant
                | unary_type ( [ "mut" ] identifier | "_" )              // type: a member of an error union
                | "(" pattern "," pattern { "," pattern } [ "," ] ")"    // tuple
                | "(" pattern ")" ;
literal_pat     = [ "-" ] int_literal | char_literal | "true" | "false" ;
range_bound     = literal_pat | path ;                                   // the path of a constant
```

A single name is a variant if the matched enum has a variant of this name, and a
[constant](../expr/match.md#constants) if a global variable has this name. Otherwise it binds the value.

## Types

See [Types](../types/index.md).

```ebnf
type            = intersection_ty { "|" intersection_ty } ;              // enum sets
intersection_ty = unary_type { "&" unary_type } ;
unary_type      = path [ type_args [ "::" path ] ]                       // `Tree[u32]::Node`: a type inside a struct
                | "Self"
                | "[" type ";" const_expr "]"                            // array
                | "[" type "]"                                           // growable array
                | "[" "]" [ "mut" ] type                                 // slice
                | "?" unary_type                                         // optional
                | "*" [ "mut" ] unary_type                               // owner
                | "&" [ "mut" ] unary_type                               // link
                | "#" [ "mut" | "own" ] unary_type                       // raw pointer
                | "sync" unary_type                                      // shared storage: `&sync T`
                | fn_type
                | "(" type "," type { "," type } [ "," ] ")"             // tuple
                | "(" type identifier "," type identifier { "," type identifier } [ "," ] ")"    // tuple with names
                | "(" type ")" ;
fn_type         = { "@" capability } [ "unsafe" ] "fn" [ type ]
                  "(" [ fn_type_param { "," fn_type_param } [ "," ] ] ")" [ error_clause ] ;
fn_type_param   = type [ identifier [ condition ] ] ;
capability      = "nowait" | "nopanic" | "noalloc" | "pure" | "halts" ;
type_args       = "[" type_arg { "," type_arg } [ "," ] "]" ;
type_arg        = type | expression ;                                    // an expression for a const parameter
```
