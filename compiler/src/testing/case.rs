//! One case of a parameterized test as people read and write it: `n=94,flag=true,color=Red` (the argument of
//! `--case`), and the values shown in a counterexample (`n = 94, c = 'a'`).

use super::space::{Input, Kind, Space};

/// The value `v` of `input` as `--case` takes it: an integer in decimal, `true`/`false`, a `char` as its code, an
/// enum value as its variant's name.
pub(crate) fn value_arg(input: &Input, v: i128) -> String {
    match &input.kind {
        Kind::Int(_) | Kind::Char => v.to_string(),
        Kind::Bool => (v != 0).to_string(),
        Kind::Enum { variants, first_id } => variants.get((v - first_id) as usize).cloned().unwrap_or_else(|| v.to_string()),
    }
}

/// The value `v` of `input` as a counterexample shows it: like [`value_arg`], a printable `char` quoted.
fn value_shown(input: &Input, v: i128) -> String {
    match (&input.kind, u8::try_from(v)) {
        (Kind::Char, Ok(c)) if c.is_ascii_graphic() || c == b' ' => format!("'{}'", c as char),
        _ => value_arg(input, v),
    }
}

/// The argument of `--case` that reruns the case `values`.
pub(crate) fn case_arg(space: &Space, values: &[i128]) -> String {
    let pairs = space.inputs.iter().zip(values).map(|(i, v)| format!("{}={}", i.name, value_arg(i, *v)));
    pairs.collect::<Vec<_>>().join(",")
}

/// The case `values` as a counterexample shows it: `n = 94, c = 'a'`.
pub(crate) fn shown(space: &Space, values: &[i128]) -> String {
    let pairs = space.inputs.iter().zip(values).map(|(i, v)| format!("{} = {}", i.name, value_shown(i, *v)));
    pairs.collect::<Vec<_>>().join(", ")
}

/// The case named by the argument of `--case` (`n=94,flag=true`): a value for every input, admitted by the
/// conditions; an error message otherwise.
pub(crate) fn parse_case(space: &Space, arg: &str) -> Result<Vec<i128>, String> {
    let mut values: Vec<Option<i128>> = vec![None; space.inputs.len()];
    for pair in arg.split(',').map(str::trim).filter(|p| !p.is_empty()) {
        let (name, text) = pair.split_once('=').ok_or_else(|| format!("`{pair}` is no `name=value` pair"))?;
        let (name, text) = (name.trim(), text.trim());
        let names = || space.inputs.iter().map(|i| format!("`{}`", i.name)).collect::<Vec<_>>().join(", ");
        let index = space
            .inputs
            .iter()
            .position(|i| i.name == name)
            .ok_or_else(|| format!("the test has no input `{name}`; its inputs are {}", names()))?;
        let input = &space.inputs[index];
        let value = parse_value(input, text).ok_or_else(|| format!("`{text}` is no value of the input `{name}`"))?;
        if values[index].replace(value).is_some() {
            return Err(format!("the input `{name}` is given twice"));
        }
    }
    let missing: Vec<String> =
        space.inputs.iter().zip(&values).filter(|(_, v)| v.is_none()).map(|(i, _)| format!("`{}`", i.name)).collect();
    if !missing.is_empty() {
        return Err(format!("the case gives no value for {}", missing.join(", ")));
    }
    let values: Vec<i128> = values.into_iter().flatten().collect();
    match space.admits(&values) {
        true => Ok(values),
        false => Err("the conditions of the inputs do not admit this case".to_string()),
    }
}

/// The value of `input` written as `text` (as [`value_arg`] writes it).
fn parse_value(input: &Input, text: &str) -> Option<i128> {
    match &input.kind {
        Kind::Int(_) | Kind::Char => text.parse().ok(),
        Kind::Bool => match text {
            "true" => Some(1),
            "false" => Some(0),
            _ => None,
        },
        Kind::Enum { variants, first_id } => Some(first_id + variants.iter().position(|v| v == text)? as i128),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::types::test_plans::TestMode;
    use crate::datastructures::types::ty::IntTy;

    fn space() -> Space<'static> {
        let color = Kind::Enum { variants: vec!["Red".into(), "Green".into()], first_id: 4 };
        let inputs = vec![
            Input { name: "n".into(), kind: Kind::Int(IntTy::I32), interval: (-5, 92) },
            Input { name: "flag".into(), kind: Kind::Bool, interval: (0, 1) },
            Input { name: "ch".into(), kind: Kind::Char, interval: (0, 255) },
            Input { name: "c".into(), kind: color, interval: (4, 5) },
        ];
        Space::unconstrained(inputs, TestMode::Auto)
    }

    /// A case written by `case_arg` parses back into the same values, in any order of the pairs.
    #[test]
    fn cases_are_written_and_read_back() {
        let space = space();
        let case = [-3, 1, 97, 5];
        assert_eq!(case_arg(&space, &case), "n=-3,flag=true,ch=97,c=Green");
        assert_eq!(shown(&space, &case), "n = -3, flag = true, ch = 'a', c = Green");
        assert_eq!(parse_case(&space, "c=Green, ch=97,flag=true,n=-3"), Ok(case.to_vec()));
    }

    #[test]
    fn malformed_cases_are_explained() {
        let space = space();
        let err = |arg: &str| parse_case(&space, arg).unwrap_err();
        assert!(err("n=1,flag=true,ch=0").contains("no value for `c`"));
        assert!(err("n=1,flag=yes,ch=0,c=Red").contains("`yes` is no value of the input `flag`"));
        assert!(err("m=1").contains("no input `m`; its inputs are `n`, `flag`, `ch`, `c`"));
        assert!(err("n=1,n=2").contains("given twice"));
        assert!(err("n=93,flag=true,ch=0,c=Red").contains("do not admit"));
        assert!(err("n").contains("no `name=value` pair"));
    }
}
