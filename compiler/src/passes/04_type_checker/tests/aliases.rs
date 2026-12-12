//! Type aliases: `use <type> as Name[params]` (D150).

use super::*;

#[test]
fn an_alias_is_the_same_type() {
    ok("use [char] as Text
        use fn i32 (i32) as Op
        i32 apply(Op f, i32 x) { f(x) }
        i32 inc(i32 x) { x + 1 }
        u8 main() {
            Text t = new ['a', 'b']
            [char] same = t
            fn i32 (i32) g = inc
            discard apply(g, 1)
            0
        }");
}

#[test]
fn generic_aliases_substitute_their_arguments() {
    ok("use [T] as List[T]
        use List[List[f64]] as Matrix
        use fn B (A) as Map[A, B]
        u64 first(&List[u64] xs) { xs[0] }
        u64 len(u32 x) { 1 }
        u8 main() {
            List[u64] v = new [1, 2]
            [u64] w = v
            discard first(&w)
            Matrix m = new [new [1.0]]
            [[f64]] n = m
            Map[u32, u64] f = len
            0
        }");
    err("use [T] as List[T]\nu8 main() { List v = new [1]; 0 }", "`List` takes 1 type argument but 0 given");
}

#[test]
fn aliases_may_refer_to_later_aliases() {
    ok("use Word as Name\nuse [char] as Word\nu8 main() { Name n = new ['x']; [char] c = n; 0 }");
}

#[test]
fn an_alias_that_refers_to_itself_is_an_error() {
    err_labeled("use [Rope] as Rope\nu8 main() { 0 }", "the type alias `Rope` refers to itself", &["declared here"]);
    err("use B as A\nuse ?A as B\nu8 main() { 0 }", "refers to itself");
}

#[test]
fn alias_parameters_must_be_new_names_used_in_the_type() {
    err("@copy struct Point(i32 x)\nuse [Point] as Points[Point]\nu8 main() { 0 }", "`Point` names something visible here");
    err("use u32 as Id[T]\nu8 main() { 0 }", "the parameter `T` does not occur in the type of the alias");
    err("use [char] as u8\nu8 main() { 0 }", "`u8` is a primitive type and cannot name an alias");
}

#[test]
fn alias_names_follow_the_item_rules() {
    err("@copy struct Text(i32 x)\nuse [char] as Text\nu8 main() { 0 }", "is declared more than once");
    // D152: a local cannot reuse the name of an item
    err("use [char] as Text\nu8 main() { Text := 1; 0 }", "`Text` is already the name of a type alias");
}

#[test]
fn messages_show_the_alias_name() {
    let d = error_with("use [char] as Text\nu8 main() { Text t = new ['a']; u32 x = t; 0 }", "mismatched types");
    assert!(d.msg.contains("found `Text`"), "{}", d.msg);
    let d = error_with("use [T] as List[T]\nu8 main() { [u8] t = new [1]; u32 x = t; 0 }", "mismatched types");
    assert!(d.msg.contains("found `List[u8]`"), "{}", d.msg);
}

#[test]
fn members_are_named_through_an_alias() {
    ok("enum Color(Red, Green)
        struct Counter(u32 n)
        impl Counter { Self zero() { Counter(0) } }
        use Color as Hue
        use Counter as Tally
        u8 main() { Hue h = Hue::Red; Color c = h; Tally t = Tally::zero(); discard t; 0 }");
}
