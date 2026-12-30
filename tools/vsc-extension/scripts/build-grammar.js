#!/usr/bin/env node
// Generates syntaxes/oof.tmLanguage.json, the TextMate grammar of oof.
//
// The grammar is written here instead of in the JSON file because several rules embed the same regular expressions
// (above all the one for types, which is recursive); this script composes them once. Run it after every change:
//
//     node scripts/build-grammar.js
//
// The token set follows the compiler: the keywords of the lexer (compiler/src/passes/01_lexer), the contextual words
// of the parser (`sync`, `spawn`), and the productions in docs/language-reference/src/appendix/grammar.md.
// The regular expressions use Oniguruma syntax (the engine of VS Code): `\g<ty>` calls the named group `ty`.
// Required as a module (test/grammar.test.js), the script exports the grammar instead of writing it.

'use strict';

const fs = require('fs');
const path = require('path');

/** Joins words into a regex alternation. */
const alt = (words) => words.join('|');

// ---------------------------------------------------------------------------------------------------------------------
// Token sets

/** All reserved words of the lexer. */
const KEYWORDS = [
    'as', 'assume', 'break', 'catch', 'class', 'context', 'continue', 'discard', 'else', 'ensure', 'enum', 'ext', 'extern',
    'false', 'fn', 'for', 'if', 'impl', 'in', 'lock', 'loop', 'match', 'mut', 'new', 'none', 'oof',
    'override', 'pub', 'return', 'Self', 'sizeof', 'some', 'static', 'struct', 'this', 'trait', 'true', 'typeof',
    'unsafe', 'use', 'while',
];
/** Words that cannot start a type or name a binding: the keywords except `Self`, plus the modifier `sync`. */
const NOT_A_NAME = alt(KEYWORDS.filter((k) => k !== 'Self').concat(['sync']));
/** The predeclared primitive types, as `PRIMITIVE_TYPE_NAMES` of the compiler lists them (a test compares the two). */
const PRIMITIVES = alt(['u0', 'u1', 'char', 'u8', 'u16', 'u32', 'u64', 'usize', 'i8', 'i16', 'i32', 'i64', 'isize',
    'f32', 'f64', 'never']);
/** The suffixes of integer literals. */
const INT_SUFFIX = 'u8|u16|u32|u64|usize|i8|i16|i32|i64|isize';
/** The intrinsic functions of the prelude (`unlocked` is also written without parentheses). */
const BUILTINS = alt(['replace', 'swap', 'unlinked', 'owns', 'unviewed']);

/**
 * The scope of the modifier `pub`: a storage modifier that themes colour like enum members (light blue in
 * Dark Modern), the innermost scope deciding the colour. The language server's `visibilityModifier` semantic
 * tokens map to the same scope (package.json).
 */
const shownModifier = (word) => `storage.modifier.${word}.oof variable.other.enummember.oof`;

// ---------------------------------------------------------------------------------------------------------------------
// Regex fragments

const IDENT = '[A-Za-z_]\\w*';
/** An identifier that is not a keyword (a binding or function name). */
const NAME = `(?!(?:${NOT_A_NAME})\\b)${IDENT}`;
/** A `::` path, e.g. `ParseErr::EMPTY` or `std::Thing`. */
const PATH = `${IDENT}(?:\\s*::\\s*${IDENT})*`;
/** A path naming an error type in an error clause, also as an operand of an enum set (`!ParseErr | RangeErr`). */
const ERROR_TYPE = `(?!(?:${NOT_A_NAME})\\b)${PATH}`;
/** The prelude's types of error handling (D228), highlighted like built-in types. */
const RESULT_TYPES = alt(['Result', 'Fallible', 'FromError']);

/**
 * A type, as the named capture group `ty` (it calls itself for nested types). It covers named types with type
 * arguments (`Future[i32]`), `Self`, the prefixes `?` `*` `&` `#` (each optionally `mut`/`sync`), `[]T` / `[]mut T`,
 * `sync T`, growable and fixed arrays `[T]` / `[T; N]`, function pointers `[unsafe] fn T (T, ..) !E`, and tuples
 * `(T, U, ..)` (0.0.9).
 */
const TYPE = '(?<ty>'
    + '(?:[?*&#]\\s*(?:(?:mut|sync|own)\\b\\s*)?|\\[\\s*\\]\\s*(?:mut\\b\\s*)?|sync\\s+)*'
    + '(?:'
    + '\\[\\s*\\g<ty>\\s*(?:;[^\\[\\]]*)?\\]'
    + `|(?:unsafe\\s+)?fn\\b\\s*(?:(?!\\()\\g<ty>\\s*|\\g<ty>\\s*(?=\\())?\\(\\s*(?:\\g<ty>\\s*(?:,\\s*\\g<ty>\\s*)*,?)?\\s*\\)`
    + `(?:\\s*!\\s*${ERROR_TYPE}(?:\\s*\\|\\s*${ERROR_TYPE})*)?`
    + `|(?!(?:${NOT_A_NAME})\\b)${PATH}(?:\\[\\s*\\g<ty>\\s*(?:,\\s*\\g<ty>\\s*)*,?\\s*\\])?`
    + '|\\(\\s*\\g<ty>\\s*(?:,\\s*\\g<ty>\\s*)+,?\\s*\\)'
    + '))';
/** Lookahead: the text clearly starts a type (not a lowercase value), used where values may stand too. */
const TYPE_AHEAD = `(?=[?*&#\\[]|(?:${PRIMITIVES}|Self|fn|unsafe\\s+fn)\\b|[A-Z])`;
/** Lookahead after a declared name: the declaration ends (initializer, separator, block end, `in`, comment). */
const BINDING_END = '(?=\\s*(?:[,;)}]|=(?!=)|:(?!:)|\\bin\\b|//|/\\*|$))';

/** Applies the `types` rules to a captured type. */
const typeCapture = { patterns: [{ include: '#types' }] };

// ---------------------------------------------------------------------------------------------------------------------
// Rules

/** The rule of a string literal of the kind `kind` between the patterns `begin` and `end`. */
const string = (kind, begin, end, patterns) => ({
    name: `string.quoted.${kind}.oof`,
    begin,
    beginCaptures: { 0: { name: 'punctuation.definition.string.begin.oof' } },
    end,
    endCaptures: { 0: { name: 'punctuation.definition.string.end.oof' } },
    patterns,
});

/**
 * The rule of a raw string of the kind `kind`: `r` in the colour of the `f` of f-strings, then text without escapes. `end`
 * names the `#` after the `r` as `\\3`.
 */
const rawString = (kind, quotes, end) => ({
    begin: `\\b(r)(${quotes})`,
    beginCaptures: {
        1: { name: 'storage.modifier.raw.oof' },
        2: { name: `string.quoted.${kind}.raw.oof punctuation.definition.string.begin.oof` },
    },
    end,
    endCaptures: { 0: { name: `string.quoted.${kind}.raw.oof punctuation.definition.string.end.oof` } },
    contentName: `string.quoted.${kind}.raw.oof`,
});

/** The rule of an f-string of the kind `kind` between the patterns `quotes` and `end` (see `fstrings`). */
const fstring = (kind, quotes, end) => ({
    begin: `\\b(f)(${quotes})`,
    beginCaptures: {
        1: { name: 'storage.modifier.format.oof' },
        2: { name: `string.quoted.${kind}.format.oof punctuation.definition.string.begin.oof` },
    },
    end,
    endCaptures: { 0: { name: `string.quoted.${kind}.format.oof punctuation.definition.string.end.oof` } },
    patterns: [{ include: '#fstring-content' }],
});

const repository = {
    comments: {
        patterns: [
            {
                name: 'comment.line.documentation.oof',
                begin: '///',
                beginCaptures: { 0: { name: 'punctuation.definition.comment.oof' } },
                end: '$',
                patterns: [{ include: '#todo' }],
            },
            {
                name: 'comment.line.double-slash.oof',
                begin: '//',
                beginCaptures: { 0: { name: 'punctuation.definition.comment.oof' } },
                end: '$',
                patterns: [{ include: '#todo' }],
            },
            { include: '#block-comment' },
        ],
    },
    'block-comment': {
        name: 'comment.block.oof',
        begin: '/\\*',
        end: '\\*/',
        captures: { 0: { name: 'punctuation.definition.comment.oof' } },
        patterns: [{ include: '#block-comment' }, { include: '#todo' }],
    },
    todo: { name: 'keyword.other.todo.oof', match: '\\b(?:TODO|FIXME|XXX|NOTE)\\b' },

    strings: {
        patterns: [
            // `r".."`, `r#".."#`: no escapes; `r#"""` starts a text over several lines only at the end of its line
            rawString('triple', '"""|(#+)"""(?=\\s*$)', '"""\\3'),
            rawString('double', '(#*)"', '"\\3|$'),
            string('triple', '"""', '"""', [{ include: '#escapes' }]),
            string('double', '"', '"|$', [{ include: '#escapes' }]),
        ],
    },
    // f-strings (0.0.7): `{{` and `}}` are braces, a hole `{expr}` / `{expr:spec}` is code
    // The prefix `f` is a modifier of the literal, coloured like `mut`; the rest is a string: the string scope covers
    // the quotes, the text and the escapes of an f-string, but not its holes: a name in a hole would take the colour
    // of the string in themes that colour no plain names.
    fstrings: { patterns: [fstring('triple', '"""', '"""'), fstring('double', '"', '"|$')] },
    'fstring-content': {
        patterns: [
            { name: 'string.quoted.double.format.oof', match: '[^{}"\\\\]+' },
            // a quote that does not end the text (`"""`)
            { name: 'string.quoted.double.format.oof', match: '"' },
            { include: '#escapes' },
            { name: 'string.quoted.double.format.oof constant.character.escape.brace.oof', match: '\\{\\{|\\}\\}' },
            {
                name: 'meta.embedded.line.oof',
                contentName: 'source.oof',
                begin: '\\{',
                beginCaptures: { 0: { name: 'punctuation.section.embedded.begin.oof' } },
                // the format specification after `:` closes the hole together with the `}`
                end: '(:(?!:)[^}"]*)?(\\})',
                endCaptures: {
                    1: { name: 'constant.other.placeholder.oof' },
                    2: { name: 'punctuation.section.embedded.end.oof' },
                },
                // the hole is code: string literals in it are written as usual (`{f("s")}`) or with escaped quotes
                // (`{f(\\"s\\")}`); names that no other rule of the grammar scopes are variables here
                patterns: [
                    { include: '#hole-escaped-strings' },
                    { include: '$self' },
                    { name: 'variable.other.readwrite.oof', match: '\\b[A-Za-z_][A-Za-z0-9_]*\\b' },
                ],
            },
        ],
    },
    // `\"..\"` in a hole of an f-string: a string literal whose quotes are escaped like in the f-string's text; a
    // plain `"` is the end of the f-string
    'hole-escaped-strings': {
        name: 'string.quoted.double.oof',
        begin: '\\\\"',
        beginCaptures: { 0: { name: 'punctuation.definition.string.begin.oof' } },
        end: '\\\\"|(?=")|$',
        endCaptures: { 0: { name: 'punctuation.definition.string.end.oof' } },
        patterns: [{ include: '#escapes' }],
    },
    escapes: {
        patterns: [
            { name: 'constant.character.escape.oof', match: '\\\\(?:[nrt0\\\\\'"]|x[0-9a-fA-F]{2})' },
            { name: 'invalid.illegal.escape.oof', match: '\\\\.' },
        ],
    },
    chars: {
        patterns: [
            {
                name: 'string.quoted.single.oof',
                match: '(\')(?:[^\\\\\'\\n]|(\\\\(?:[nrt0\\\\\'"]|x[0-9a-fA-F]{2})))(\')',
                captures: {
                    1: { name: 'punctuation.definition.string.begin.oof' },
                    2: { name: 'constant.character.escape.oof' },
                    3: { name: 'punctuation.definition.string.end.oof' },
                },
            },
            // oof has no loop labels: `'outer` is an error
            { name: 'invalid.illegal.label.oof', match: `'${IDENT}\\b(?!')` },
        ],
    },

    attributes: {
        // `@tls`, `@impl(Clone, Fmt)`, and inner attributes for the whole module: `@!strict`; the attribute with
        // its arguments is one token (also `impl` in `@impl` is no keyword here), coloured as an attribute name
        match: `@!?${IDENT}(?:\\([^)]*\\))?`,
        name: 'meta.attribute.oof entity.other.attribute-name.oof',
    },

    'function-definition': {
        // `[attrs] [pub] [override] [unsafe] T name[G](params)`, methods `T .name(` and `T mut.name(`
        name: 'meta.function.definition.oof',
        begin: '(?:^|(?<=[{;]))\\s*'
            + `((?:@!?${IDENT}(?:\\([^)]*\\))?\\s+|(?:pub|override|unsafe)\\s+)*)`
            + `${TYPE}\\s+(?:(mut)\\s*)?(?:(\\.)\\s*)?(${NAME})\\s*(\\[[^\\]]*\\])?\\s*(\\()`,
        beginCaptures: {
            1: { patterns: [{ include: '#attributes' }, { include: '#keywords' }] },
            2: typeCapture,
            3: { name: 'storage.modifier.mut.oof' },
            4: { name: 'punctuation.accessor.oof' },
            5: { name: 'entity.name.function.oof' },
            6: typeCapture,
            7: { name: 'punctuation.section.parameters.begin.oof' },
        },
        end: '\\)',
        endCaptures: { 0: { name: 'punctuation.section.parameters.end.oof' } },
        patterns: [{ include: '#comments' }, { include: '#parameter' }, { include: '#parens' }, { include: '$self' }],
    },
    parameter: {
        // `[mut] T name`, also with a condition: `T name: cond` (D86)
        match: `(?:\\b(mut)\\s+)?${TYPE}\\s+(${NAME})\\b(?=\\s*(?:[,)]|:(?!:)|//|/\\*|$))`,
        captures: {
            1: { name: 'storage.modifier.mut.oof' },
            2: typeCapture,
            3: { name: 'variable.parameter.oof' },
        },
    },
    parens: {
        begin: '\\(',
        end: '\\)',
        patterns: [{ include: '$self' }],
    },

    'type-declaration': {
        patterns: [
            {
                match: `\\b(struct|enum|trait)\\s+(${IDENT})`,
                captures: {
                    1: { name: 'storage.type.$1.oof' },
                    2: { name: 'entity.name.type.$1.oof' },
                },
            },
        ],
    },

    import: {
        // `use std.io`, `use .sibling::{a, b as c}`, `ext std.time::Instant as Stamp`
        match: `\\b(use|ext)\\s+(\\.${IDENT}(?:\\.${IDENT})*|${IDENT}(?:\\.${IDENT})+)`,
        captures: {
            1: { name: 'keyword.control.import.oof' },
            2: { patterns: [{ name: 'punctuation.accessor.oof', match: '\\.' },
                // the folders before the module
                { name: 'entity.name.namespace.folder.oof', match: `${IDENT}(?=\\.)` },
                { name: 'entity.name.namespace.oof', match: IDENT }] },
        },
    },

    'error-clause': {
        // `!ParseErr | RangeErr` after the parameters of a function
        match: `(?<=\\))\\s*(!)\\s*(${ERROR_TYPE}(?:\\s*\\|\\s*${ERROR_TYPE})*)`,
        captures: {
            1: { name: 'keyword.operator.error.oof' },
            2: typeCapture,
        },
    },

    'typed-binding': {
        // declarations, fields and typed lambda parameters: `?&mut Node cur = ..`, `i32 x,`, `(u32 v) => ..`
        match: `(?<![\\w.])${TYPE}\\s+(${NAME})\\b${BINDING_END}`,
        captures: {
            1: typeCapture,
            2: { name: 'variable.other.declaration.oof' },
        },
    },

    'catch-binding': {
        // `catch e { .. }` binds the error to `e`; `catch x` without a block is a value (D241)
        match: `\\b(catch)\\s+(${NAME})(?=\\s*\\{)`,
        captures: {
            1: { name: 'keyword.control.exception.oof' },
            2: { name: 'variable.other.declaration.oof' },
        },
    },

    'type-expressions': {
        patterns: [
            {
                // casts: `x as u32`, `p as #char`
                match: `\\b(as)\\s+${TYPE_AHEAD}${TYPE}`,
                captures: { 1: { name: 'storage.modifier.as.oof' }, 2: typeCapture },
            },
            {
                // empty growable arrays: `new [*mut Node]` (not list literals such as `new [&b; 3]`)
                match: `\\b(new)\\s*(?=\\[\\s*(?:${TYPE_AHEAD.slice(3, -1)}))(?=\\[(?:[^\\[\\];]|\\[[^\\[\\]]*\\])*\\])${TYPE}(?=\\s*(?:[)\\]},;]|//|$))`,
                captures: { 1: { name: 'keyword.operator.new.oof' }, 2: typeCapture },
            },
            {
                match: `\\b(sizeof)\\s*(\\()\\s*${TYPE}\\s*(\\))`,
                captures: {
                    1: { name: 'keyword.operator.sizeof.oof' },
                    2: { name: 'punctuation.parenthesis.begin.oof' },
                    3: typeCapture,
                    4: { name: 'punctuation.parenthesis.end.oof' },
                },
            },
        ],
    },

    numbers: {
        patterns: [
            {
                name: 'constant.numeric.float.oof',
                match: '\\b\\d[\\d_]*(?:\\.\\d[\\d_]*(?:[eE][+-]?\\d[\\d_]*)?|[eE][+-]?\\d[\\d_]*)(f32|f64)?\\b',
                captures: { 1: { name: 'entity.name.type.numeric.oof' } },
            },
            {
                name: 'constant.numeric.float.oof',
                match: '\\b\\d[\\d_]*(f32|f64)\\b',
                captures: { 1: { name: 'entity.name.type.numeric.oof' } },
            },
            {
                name: 'constant.numeric.integer.hexadecimal.oof',
                match: `\\b0x[0-9a-fA-F_]+(${INT_SUFFIX})?\\b`,
                captures: { 1: { name: 'entity.name.type.numeric.oof' } },
            },
            {
                name: 'constant.numeric.integer.octal.oof',
                match: `\\b0o[0-7_]+(${INT_SUFFIX})?\\b`,
                captures: { 1: { name: 'entity.name.type.numeric.oof' } },
            },
            {
                name: 'constant.numeric.integer.binary.oof',
                match: `\\b0b[01_]+(${INT_SUFFIX})?\\b`,
                captures: { 1: { name: 'entity.name.type.numeric.oof' } },
            },
            {
                name: 'constant.numeric.integer.decimal.oof',
                match: `\\b\\d[\\d_]*(${INT_SUFFIX})?\\b`,
                captures: { 1: { name: 'entity.name.type.numeric.oof' } },
            },
        ],
    },

    keywords: {
        patterns: [
            { name: 'keyword.control.conditional.oof', match: '\\b(?:if|else|match)\\b' },
            { name: 'keyword.control.loop.oof', match: '\\b(?:while|for|loop|in)\\b' },
            { name: 'keyword.control.flow.oof', match: '\\b(?:return|break|continue)\\b' },
            { name: 'keyword.control.exception.oof', match: '\\b(?:oof|catch)\\b' },
            { name: 'keyword.control.assume.oof', match: '\\bassume\\b' },
            // the postcondition after a signature (D214)
            { name: 'keyword.control.assume.oof', match: '\\bensure\\b' },
            { name: 'keyword.control.concurrency.oof', match: '\\block\\b' },
            // contextual: `spawn` after `thread::` or `.`, before a block or a call (D232)
            { name: 'keyword.control.concurrency.oof', match: '(?:(?<=::)|(?<=\\.))spawn\\b(?=[ \\t]*[{A-Za-z_])' },
            { name: 'keyword.control.import.oof', match: '\\b(?:use|ext)\\b' },
            // `discard` has the colour of control flow (0.0.7)
            { name: 'keyword.control.discard.oof', match: '\\bdiscard\\b' },
            // `unsafe` has the colour of control flow (D126)
            { name: 'keyword.control.unsafe.oof', match: '\\bunsafe\\b' },
            { name: 'storage.type.$0.oof', match: '\\b(?:struct|enum|trait|impl|extern)\\b' },
            { name: 'storage.type.function.oof', match: '\\bfn\\b' },
            { name: 'storage.modifier.$0.oof', match: '\\b(?:mut|override)\\b' },
            { name: shownModifier('pub'), match: '\\bpub\\b' },
            // contextual: `sync` in declarations and types
            { name: 'storage.modifier.sync.oof', match: '\\bsync\\b(?=\\s+[A-Za-z_?*&#\\[])' },
            // `as` has the colour of modifiers such as `mut` (0.0.7)
            { name: 'storage.modifier.as.oof', match: '\\bas\\b' },
            { name: 'keyword.operator.new.oof', match: '\\bnew\\b' },
            { name: 'keyword.operator.$0.oof', match: '\\b(?:typeof|sizeof)\\b' },
            { name: 'constant.language.boolean.oof', match: '\\b(?:true|false)\\b' },
            { name: 'constant.language.$0.oof', match: '\\b(?:none|some)\\b' },
            // the variants of the prelude's `Result` (D228), written without their enum
            { name: 'support.constant.result.oof', match: '\\b(?:Ok|Err)\\b(?=\\s*\\()' },
            { name: 'variable.language.this.oof', match: '\\bthis\\b' },
            { name: 'entity.name.type.self.oof', match: '\\bSelf\\b' },
            // reserved without meaning: `class` (replaced by `struct`, 0.0.5), `static` (0.0.2) and `context`
            // (replaced by `thread::spawn`, D232)
            { name: 'invalid.illegal.reserved.oof', match: '\\b(?:class|static|context)\\b' },
        ],
    },

    builtins: {
        patterns: [
            { name: 'support.function.builtin.oof', match: `\\b(?:${BUILTINS})(?=\\s*\\()` },
            { name: 'support.function.builtin.oof', match: '\\bunlocked\\b' },
        ],
    },

    calls: {
        patterns: [
            {
                // methods `x.len()`, move calls `p->join()`, also with type arguments `x.f[T]()`
                match: `(?:(\\.)|(->))\\s*(${IDENT})(?=\\s*(?:\\[[^\\]]*\\])?\\s*\\()`,
                captures: {
                    1: { name: 'punctuation.accessor.oof' },
                    2: { name: 'keyword.operator.move.oof' },
                    3: { name: 'entity.name.function.member.oof' },
                },
            },
            {
                name: 'entity.name.function.call.oof',
                match: `\\b(?!(?:${NOT_A_NAME})\\b)[a-z_]\\w*(?=\\s*(?:\\[[^\\]]*\\])?\\s*\\()`,
            },
        ],
    },

    fields: {
        // `p.x`, tuple-like `t.0`
        match: `(\\.)\\s*(${IDENT}|\\d+)\\b`,
        captures: {
            1: { name: 'punctuation.accessor.oof' },
            2: { name: 'variable.other.member.oof' },
        },
    },

    namespaces: {
        match: `\\b(?!(?:${NOT_A_NAME})\\b)([a-z_]\\w*)\\s*(?=::)`,
        captures: { 1: { name: 'entity.name.namespace.oof' } },
    },

    'type-names': {
        patterns: [
            { name: 'support.type.primitive.oof', match: `\\b(?:${PRIMITIVES})\\b` },
            { name: 'support.type.result.oof', match: `\\b(?:${RESULT_TYPES})\\b` },
            // constants (and the variants of some error enums) are written in capitals: `EMPTY`, `HITS`
            { name: 'constant.other.oof', match: '\\b(?:[A-Z]{2}|[A-Z][A-Z0-9]*_)[A-Z0-9_]*\\b' },
            { name: 'entity.name.type.oof', match: '\\b[A-Z]\\w*\\b' },
        ],
    },

    /** Rules inside a type (applied to the captures of the type regex). */
    types: {
        patterns: [
            { include: '#comments' },
            { name: 'storage.modifier.$0.oof', match: '\\b(?:mut|sync)\\b' },
            { name: 'storage.modifier.own.oof', match: '(?<=#)\\s*own\\b' },
            { name: 'keyword.control.unsafe.oof', match: '\\bunsafe\\b' },
            { name: 'storage.type.function.oof', match: '\\bfn\\b' },
            { name: 'entity.name.type.self.oof', match: '\\bSelf\\b' },
            { name: 'support.type.primitive.oof', match: `\\b(?:${PRIMITIVES})\\b` },
            { name: 'support.type.result.oof', match: `\\b(?:${RESULT_TYPES})\\b` },
            { name: 'entity.name.namespace.oof', match: `\\b${IDENT}(?=\\s*::)` },
            { name: 'entity.name.type.oof', match: `\\b${IDENT}\\b` },
            { include: '#numbers' },
            { name: 'keyword.operator.type.optional.oof', match: '\\?' },
            { name: 'keyword.operator.type.owner.oof', match: '\\*' },
            { name: 'keyword.operator.type.link.oof', match: '&' },
            { name: 'keyword.operator.type.pointer.oof', match: '#' },
            { name: 'keyword.operator.error.oof', match: '!' },
            { name: 'keyword.operator.set.oof', match: '\\|' },
            { name: 'keyword.operator.bound.oof', match: '\\+' },
            { name: 'punctuation.separator.namespace.oof', match: '::' },
            { name: 'punctuation.separator.bound.oof', match: ':' },
            { name: 'punctuation.separator.oof', match: '[,;]' },
            { name: 'punctuation.bracket.oof', match: '[\\[\\]()]' },
        ],
    },

    operators: {
        patterns: [
            // optional chaining (D222): `?.` (not before a second `.`: `e?..b` is a range) and `?->`
            { name: 'keyword.operator.optional.chain.oof', match: '\\?\\.(?!\\.)|\\?->' },
            { name: 'keyword.operator.move.oof', match: '->' },
            { name: 'keyword.operator.arrow.oof', match: '=>' },
            // wrapping and saturating arithmetic (D168): `+% -% *% +| -|` and their compound assignments
            { name: 'keyword.operator.assignment.compound.oof', match: '[-+*]%=|[-+]\\|=' },
            { name: 'keyword.operator.arithmetic.wrapping.oof', match: '[-+*]%' },
            { name: 'keyword.operator.arithmetic.saturating.oof', match: '[-+]\\|(?!\\|)' },
            { name: 'keyword.operator.assignment.compound.oof', match: '<<=|>>=|[-+*/%&|^]=' },
            { name: 'keyword.operator.range.oof', match: '\\.\\.=?' },
            { name: 'punctuation.separator.namespace.oof', match: '::' },
            { name: 'keyword.operator.assignment.declaration.oof', match: ':=' },
            { name: 'keyword.operator.error.oof', match: '!!|\\?!' },
            { name: 'keyword.operator.bitwise.shift.oof', match: '<<|>>' },
            { name: 'keyword.operator.comparison.oof', match: '==|!=|<=|>=|<|>' },
            { name: 'keyword.operator.logical.oof', match: '&&|\\|\\|' },
            // prefix `&` (link) and `*` (dereference): directly before an operand and not after a value
            { name: 'keyword.operator.link.oof', match: '(?<![\\w)\\]])&(?=[\\w*(\\[&])' },
            { name: 'keyword.operator.dereference.oof', match: '(?<![\\w)\\]])\\*(?=[\\w*(\\[&])' },
            // postfix `!` forwards an error: `parse(s)!`
            { name: 'keyword.operator.error.oof', match: '(?<=[\\w)\\]])!(?!=)' },
            { name: 'keyword.operator.logical.oof', match: '!(?!=)' },
            { name: 'keyword.operator.arithmetic.oof', match: '[-+*/%]' },
            { name: 'keyword.operator.bitwise.oof', match: '[&|^~]' },
            { name: 'keyword.operator.assignment.oof', match: '=' },
            { name: 'keyword.operator.optional.oof', match: '\\?' },
            { name: 'keyword.operator.type.pointer.oof', match: '#' },
        ],
    },

    punctuation: {
        patterns: [
            { name: 'punctuation.terminator.statement.oof', match: ';' },
            { name: 'punctuation.separator.comma.oof', match: ',' },
            { name: 'punctuation.separator.colon.oof', match: ':' },
            { name: 'punctuation.accessor.oof', match: '\\.' },
            { name: 'punctuation.bracket.curly.oof', match: '[{}]' },
            { name: 'punctuation.bracket.round.oof', match: '[()]' },
            { name: 'punctuation.bracket.square.oof', match: '[\\[\\]]' },
        ],
    },
};

/** Top-level rules; when two match at the same position, the earlier one wins. */
const patterns = [
    'comments', 'fstrings', 'strings', 'chars', 'function-definition', 'attributes', 'type-declaration', 'import', 'error-clause',
    'typed-binding', 'catch-binding', 'type-expressions', 'numbers', 'keywords', 'builtins', 'calls', 'namespaces',
    'type-names', 'fields', 'operators', 'punctuation',
].map((rule) => ({ include: `#${rule}` }));

const grammar = {
    $schema: 'https://raw.githubusercontent.com/martinring/tmlanguage/master/tmlanguage.json',
    name: 'oof',
    scopeName: 'source.oof',
    comment: 'Generated by scripts/build-grammar.js; edit that file instead.',
    patterns,
    repository,
};

/** The generated file. */
const OUT = path.join(__dirname, '..', 'syntaxes', 'oof.tmLanguage.json');
/** The text of the generated file. */
const text = () => JSON.stringify(grammar, null, 2) + '\n';

if (require.main === module) {
    fs.writeFileSync(OUT, text());
} else {
    module.exports = { grammar, OUT, text };
}
