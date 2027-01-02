"""Writes `liboof_regex_table.oof`: patterns, texts and the matches that Python's `re` finds, with the groups.

    python3 liboof_regex_table.py > liboof_regex_table.oof

The searches go on after a match as in `std.regex`: a match of no characters right after another match does not count (in
Python, it does). Left out is what differs otherwise: `$` in front of a line feed at the end of the text, a repeated character
outside ASCII, whose last byte alone Python repeats, and the last, empty round of a repetition, which Python stores in a
group.
"""

import re

CASES = [
    # letters, `.` and escapes
    ("", ["", "ab"]),
    ("a", ["", "a", "ba", "aaa", "A"]),
    ("abc", ["abc", "xabcabcx", "ab", "ababc"]),
    ("a.c", ["abc", "a\nc", "ac", "a.c a-c"]),
    (r"a\.c", ["abc", "a.c"]),
    (r"\*\+\?\(\)\[\]\{\}\|\^\$\\", ["*+?()[]{}|^$\\"]),
    (r"\x41\x7a", ["Az", "az"]),
    (r"\t\n\r\f\v", ["\t\n\r\x0c\x0b"]),
    ("a]b}", ["a]b}"]),
    ("é", ["é", "cafés", "e"]),
    ("(?:é)+", ["ééé", "é"]),
    # classes
    ("[abc]", ["a", "xbx", "d"]),
    ("[a-c0-2]+", ["abc012", "d3", "xa0y"]),
    ("[^a-c]+", ["abcxyzabc", "\n", "abc"]),
    ("[]a]+", ["]a]", "b"]),
    ("[^]a]+", ["]ab"]),
    ("[a-]+", ["a-a", "b-"]),
    ("[-a]+", ["a-a", "b-"]),
    (r"[\]\-\\]+", ["]-\\"]),
    (r"[\d.]+", ["1.25", "a1.b"]),
    (r"[^\s,]+", ["a, b c"]),
    (r"[\w-]+", ["well-known word"]),
    (r"[\x00-\x1f]", ["a\tb"]),
    ("[.*+?]", ["a.b", "+", "x"]),
    (r"\d+", ["a12b345", "none", "007"]),
    (r"\D+", ["a12b", "12"]),
    (r"\w+", ["one two_3", "-", "éa"]),
    (r"\W+", ["one, two", "a"]),
    (r"\s+", ["a \t\n b", "ab"]),
    (r"\S+", [" ab  cd ", "  "]),
    # repetitions
    ("a*", ["", "aaa", "baac"]),
    ("a+", ["", "aaa", "baac"]),
    ("a?", ["", "aa", "ba"]),
    ("ab*c", ["ac", "abc", "abbbc", "abb"]),
    ("a{3}", ["aa", "aaa", "aaaaaaa"]),
    ("a{2,}", ["a", "aa", "aaaaa"]),
    ("a{1,3}", ["aaaaa", "b"]),
    ("a{0,2}b", ["b", "ab", "aaab"]),
    ("a{0}b", ["ab"]),
    ("(?:ab){2}", ["abab", "aab"]),
    ("a*?", ["aa"]),
    ("a+?", ["aaa"]),
    ("a??b", ["ab", "b"]),
    ("a{1,3}?", ["aaaa"]),
    ("a{2,}?b", ["aaaab"]),
    ("<.*>", ["<a><b>"]),
    ("<.*?>", ["<a><b>"]),
    ("a.*b", ["axbxb", "ax\nb"]),
    ("(a+)(a+)", ["aaaa"]),
    ("(a+?)(a+)", ["aaaa"]),
    ("(a*)(a*)", ["aaa"]),
    ("(a|ab)(c|bcd)(d*)", ["abcd"]),
    # repetitions of what can match nothing
    ('"(?:.*?)+"', ['"a" and "b"', '""']),
    ('"(?:.*?)*"', ['"a" and "b"', '""']),
    ('"(?:.*?){2,}"', ['"a" and "b"']),
    ('"(?:.*)+?"', ['"a" and "b"']),
    ("x(?:a*?)+b", ["xaab", "xb"]),
    ("(?:a??)*b", ["aab"]),
    ("(?:a?b??)*c", ["ababc", "abab"]),
    ("(?:a*b*)*c", ["abbac"]),
    ("(?:a|b*?)+c", ["abbac"]),
    ("(?:(?:a*?)+,)+", ["a,aa,,b,"]),
    # texts that every match contains
    ("[a-z]+@[a-z]+", ["a.b@c.d, x@y", "@a", "a@"]),
    ("(?m)^.*links.*$", ["a\nmy links are\nlink\nlinks"]),
    ("[a-z]*xyz", ["abxyzxyz ab\nxy xyz"]),
    (r"\s+to\b", ["back\n\n to a tool to"]),
    ("(?:ab)+cd|cd", ["ababcd cd"]),
    ("[0-9](?:abc)?d", ["1abcd 2d 3abc"]),
    ("[0-9](?:abc)*d", ["1abcabcd 2d"]),
    ("[0-9](?:abc)+d", ["1abcabcd 2d"]),
    ("[0-9](?:abc|d)e", ["1abce 2de"]),
    # alternatives
    ("a|b", ["ab", "c"]),
    ("a|ab", ["ab"]),
    ("ab|a", ["ab", "a"]),
    ("cat|dog|bird", ["a dog, a cat, a bird", "cow"]),
    ("|a", ["a"]),
    ("a|", ["ab"]),
    ("(?:a|b)*c", ["ababc", "c", "abd"]),
    ("(a|b|cd)*e", ["abcde", "e"]),
    ("x(?:a||b)y", ["xy", "xay", "xby"]),
    # groups
    ("(a)(b)?", ["a", "ab"]),
    ("(a)|(b)", ["ab"]),
    ("((a)(b(c)))", ["abc"]),
    ("(?:(a)|b)+", ["ab", "ba"]),
    ("(a)*", ["aa", "b"]),
    ("(ab?)*", ["abaab"]),
    (r"(?P<year>\d{4})-(?P<month>\d\d)", ["on 2027-01 and 2028-12", "27-01"]),
    (r"(\w+)@(\w+)\.(com|org)", ["ada@oof.org, bob@x.com", "a@b.c"]),
    (r"(\w+)\s*=\s*(\w+)?", ["a = 1", "b="]),
    ("(a(b)?)+", ["aba"]),
    ("(?:(a)|(b)|(c))+", ["abc"]),
    ("()", ["ab"]),
    ("(|a)(|b)", ["ab"]),
    # places
    ("^a", ["aa", "ba", "b\na"]),
    ("a$", ["aa", "ab"]),
    ("^$", ["", "a"]),
    ("^", ["ab"]),
    ("$", ["ab"]),
    ("^abc$", ["abc", "abcabc"]),
    (r"\bcat\b", ["cat", "a cat.", "concat", "cats"]),
    (r"\b", ["ab cd", " "]),
    (r"\B", ["abc", ""]),
    (r"\Bat\B", ["cats", "at"]),
    (r"\Aa", ["aa", "b\na"]),
    ("(?:^|,)([^,]*)", ["a,b,,c", ""]),
    ("a^b", ["ab"]),
    # flags
    ("(?i)abc", ["ABC aBc", "xyz"]),
    ("(?i)[a-c]+", ["AbCd"]),
    ("(?i)[^a]", ["A", "b"]),
    (r"(?i)\x41", ["a"]),
    ("(?i)é", ["é", "É"]),
    ("(?i:a)b", ["Ab", "AB"]),
    ("(?i:a(?-i:b)c)", ["AbC", "ABC"]),
    ("(?m)^a", ["a\na\nba"]),
    ("(?m)a$", ["a\na\nab"]),
    ("(?m)^$", ["a\n\nb"]),
    ("(?m)^.*$", ["one\ntwo"]),
    ("(?s)a.b", ["a\nb"]),
    ("(?s).+", ["a\nb"]),
    ("(?s:.)a.", ["\na\n", "\nab"]),
    ("(?ims)^A.B$", ["x\na\nb"]),
    # what makes a search that tries one way after the other slow
    ("(?:a*)*b", ["aaaaaaaa", "aab"]),
    ("(?:a|a)*b", ["aaaaaaaa", "aab"]),
    ("(?:a?){6}a{6}", ["aaaaaa"]),
    ("(?:a+)+$", ["aaaaaab"]),
    # patterns from programs
    (r"[A-Za-z_]\w*|\d+|[-+*/=]", ["x1 = y + 42"]),
    (r"\d{1,3}(?:\.\d{1,3}){3}", ["at 192.168.1.20:80", "1.2.3"]),
    (r'"(?:[^"\\]|\\.)*"', [r'say "a \"b\"" now', '"open']),
    (r"-?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?", ["-1.5e-3 2 .5"]),
    (r"#[0-9a-fA-F]{6}\b", ["#ffcc00 #ffcc001"]),
    (r"(?m)^(\w+):\s*(.*)$", ["host: oof\nport: 80\n\nx"]),
    (r"^\s*(.*?)\s*$", ["  trim me  "]),
    (r"https?://([^/\s]+)(/\S*)?", ["see http://a.org/x and https://b.org"]),
]


def quoted(data: bytes) -> str:
    def char(b: int) -> str:
        return chr(b) if 32 <= b < 127 and b not in b'"\\' else {10: "\\n", 34: '\\"', 92: "\\\\"}.get(b, f"\\x{b:02x}")

    return '"' + "".join(map(char, data)) + '"'


def matches(pattern: re.Pattern, text: bytes):
    at, last = 0, None
    while m := pattern.search(text, at) if at <= len(text) else None:
        if m.span() == (last, last):
            at, last = last + 1, None
            continue
        yield m
        at = last = m.end()


def shown(m: re.Match) -> str:
    return " ".join("-" if m.start(i) < 0 else f"{m.start(i)}..{m.end(i)}" for i in range(m.re.groups + 1))


def main() -> None:
    print("//@ run")
    print("// Patterns, texts and the matches that Python's `re` finds, with the groups. Written by `liboof_regex_table.py`.")
    print("use std.io\nuse std.regex::{ Regex, Match }\n")
    print("""/// The match as `start..end`, `-` for none.
[char] shown(?Match m) { if some(x) = m { f"{x.start}..{x.end}".to_str() } else { "-" } }

/// Prints a line if the matches of `pattern` in `text` are not `expected`, or if `whole` is not whether all of it matches.
u32 test([]char pattern, []char text, u1 whole, []char expected) {
    re := Regex::parse(pattern) catch e {
        io::println(f"{pattern}: {e}")
        return 1
    }
    mut found := new [char]
    for c in re.captures_all(text) {
        if found.len > 0 { found.append(", ") }
        for i in 0..c.len() {
            if i > 0 { found.push(' ') }
            found.append(shown(c.get(i)))
        }
    }
    if found[..] == expected && re.matches(text) == whole { return 0 }
    io::println(f"{pattern} in {text}: {found} instead of {expected}, all of it: {re.matches(text)}")
    1
}
""")
    count = 0
    lines = []
    for pattern, texts in CASES:
        compiled = re.compile(pattern.encode())
        for text in map(str.encode, texts):
            assert not (text.endswith(b"\n") and "$" in pattern), pattern
            whole = "true" if compiled.fullmatch(text) else "false"
            expected = ", ".join(map(shown, matches(compiled, text)))
            lines.append(f"    wrong += test({quoted(pattern.encode())}, {quoted(text)}, {whole}, \"{expected}\")")
            count += 1
    print("u8 main() {\n    mut wrong := 0u32")
    print("\n".join(lines))
    print(f'    io::println(f"{count} cases, {{wrong}} wrong")\n    0\n}}')


if __name__ == "__main__":
    main()
