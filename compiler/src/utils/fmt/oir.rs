use std::collections::HashSet;
use std::fmt;

use crate::datastructures::ir::legacy::oir::{
    CallArgument, CallResult, CallResultEffect, ControlFlowPrimitive, FunctionOir, Operation,
};
use crate::datastructures::ir::legacy::oir::place_tree::place::{Index, PlaceId, PlacePath, Projection};
use crate::datastructures::ir::legacy::oir::place_tree::place_tree::{PlaceTree, PLACE_ROOT};

impl fmt::Display for FunctionOir {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_place_tree(&self.place_tree, f)?;
        writeln!(f)?;
        writeln!(f, "{}({}) {{", self.name, self.parameters.join(", "))?;
        for primitive in &self.control_flow_graph {
            self.fmt_primitive(f, primitive, 1)?;
        }
        write!(f, "}}")
    }
}

impl FunctionOir {
    fn fmt_primitive(
        &self,
        f: &mut fmt::Formatter<'_>,
        primitive: &ControlFlowPrimitive,
        indentation: usize,
    ) -> fmt::Result {
        match primitive {
            ControlFlowPrimitive::Loop { body } => {
                Self::write_indentation(f, indentation)?;
                writeln!(f, "loop {{")?;
                self.fmt_body(f, body, indentation + 1)?;
                Self::write_indentation(f, indentation)?;
                writeln!(f, "}}")
            }
            ControlFlowPrimitive::Condition { branches } => {
                Self::write_indentation(f, indentation)?;
                writeln!(f, "condition {{")?;
                for (index, branch) in branches.iter().enumerate() {
                    Self::write_indentation(f, indentation + 1)?;
                    writeln!(f, "{index}: {{")?;
                    self.fmt_body(f, branch, indentation + 2)?;
                    Self::write_indentation(f, indentation + 1)?;
                    writeln!(f, "}}")?;
                }
                Self::write_indentation(f, indentation)?;
                writeln!(f, "}}")
            }
            ControlFlowPrimitive::Block { facts } => {
                Self::write_indentation(f, indentation)?;
                writeln!(f, "block {{")?;
                for fact in facts {
                    self.fmt_primitive(f, fact, indentation + 1)?;
                }
                Self::write_indentation(f, indentation)?;
                writeln!(f, "}}")
            }
            ControlFlowPrimitive::Call {
                id,
                callee,
                arguments,
                result,
                runtime_checks,
                ..
            } => {
                Self::write_indentation(f, indentation)?;
                writeln!(f, "op#{} call {}(", id.0, callee.name)?;
                for (index, argument) in arguments.iter().enumerate() {
                    Self::write_indentation(f, indentation + 1)?;
                    match argument {
                        CallArgument::Copy(from) => {
                            writeln!(f, "{index}: copy from {}", self.format_optional_path(from))?
                        }
                        CallArgument::Move(from) => {
                            writeln!(f, "{index}: move from {}", self.format_optional_path(from))?
                        }
                        CallArgument::Borrow { from, is_mut, .. } => {
                            let kind = if *is_mut { "mut borrow" } else { "borrow" };
                            writeln!(
                                f,
                                "{index}: {kind} from {}",
                                format_path(&self.place_tree, from)
                            )?;
                        }
                    }
                }
                if let Some(result) = result {
                    Self::write_indentation(f, indentation + 1)?;
                    writeln!(f, "result: {}", self.format_call_result(result))?;
                }
                for check in runtime_checks {
                    Self::write_indentation(f, indentation + 1)?;
                    writeln!(
                        f,
                        "runtime check: {:?} on {}",
                        check.kind,
                        format_path(&self.place_tree, &check.path)
                    )?;
                }
                Self::write_indentation(f, indentation)?;
                writeln!(f, ")")
            }
            ControlFlowPrimitive::Return {
                id, runtime_checks, ..
            } => {
                Self::write_indentation(f, indentation)?;
                write!(f, "op#{} return", id.0)?;
                for check in runtime_checks {
                    write!(
                        f,
                        " [runtime check: {:?} on {}]",
                        check.kind,
                        format_path(&self.place_tree, &check.path)
                    )?;
                }
                writeln!(f)
            }
            ControlFlowPrimitive::Operation(operation) => {
                Self::write_indentation(f, indentation)?;
                write!(
                    f,
                    "op#{} {}",
                    operation.id.0,
                    self.format_operation(&operation.operation)
                )?;
                for check in &operation.runtime_checks {
                    write!(
                        f,
                        " [runtime check: {:?} on {}]",
                        check.kind,
                        format_path(&self.place_tree, &check.path)
                    )?;
                }
                writeln!(f)
            }
        }
    }

    fn fmt_body(
        &self,
        f: &mut fmt::Formatter<'_>,
        primitive: &ControlFlowPrimitive,
        indentation: usize,
    ) -> fmt::Result {
        if let ControlFlowPrimitive::Block { facts } = primitive {
            for fact in facts {
                self.fmt_primitive(f, fact, indentation)?;
            }
            Ok(())
        } else {
            self.fmt_primitive(f, primitive, indentation)
        }
    }

    fn format_operation(&self, operation: &Operation) -> String {
        match operation {
            Operation::EndScope { scope } => format!("end scope#{}", scope.0),
            Operation::BoundsCheck { array, index, length, .. } => {
                format!("bounds check {} at {:?}, length {length}", format_path(&self.place_tree, array), index)
            }
            Operation::Allocate { to } => {
                format!("allocate -> {}", self.format_optional_path(to))
            }
            Operation::Move { from, to } => format!(
                "move from {} to {}",
                self.format_optional_path(from),
                self.format_optional_path(to)
            ),
            Operation::Copy { from, to } => format!(
                "copy from {} to {}",
                self.format_optional_path(from),
                self.format_optional_path(to)
            ),
            Operation::Borrow { from, to, is_mut } => {
                let kind = if *is_mut { "mut borrow" } else { "borrow" };
                format!(
                    "{kind} from {} to {}",
                    self.format_optional_path(from),
                    self.format_optional_path(to)
                )
            }
            Operation::Read { from } => {
                format!("read from {}", self.format_optional_path(from))
            }
            Operation::Write { to } => {
                format!("write to {}", self.format_optional_path(to))
            }
            Operation::Drop { from } => {
                format!("drop from {}", self.format_optional_path(from))
            }
        }
    }

    fn format_call_result(&self, result: &CallResult) -> String {
        let destination = format_path(&self.place_tree, &result.place);
        match &result.effect {
            CallResultEffect::Unresolved => format!("unresolved to {destination}"),
            CallResultEffect::Owned => format!("value to {destination}"),
            CallResultEffect::Borrowed {
                possible_origins,
                is_mut,
            } => {
                let kind = if *is_mut { "mut borrow" } else { "borrow" };
                if possible_origins.len() == 1 {
                    format!(
                        "{kind} from {} to {destination}",
                        format_path(&self.place_tree, &possible_origins[0])
                    )
                } else {
                    let origins = possible_origins
                        .iter()
                        .map(|origin| format_path(&self.place_tree, origin))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("{kind} from one_of {{{origins}}} to {destination}")
                }
            }
            CallResultEffect::UnknownBorrow { is_mut } => {
                let kind = if *is_mut { "mut borrow" } else { "borrow" };
                format!("{kind} from unknown to {destination}")
            }
        }
    }

    fn format_optional_path(&self, path: &Option<PlacePath>) -> String {
        path.as_ref()
            .map(|path| format_path(&self.place_tree, path))
            .unwrap_or_else(|| "rvalue".to_owned())
    }

    fn write_indentation(f: &mut fmt::Formatter<'_>, indentation: usize) -> fmt::Result {
        for _ in 0..indentation {
            f.write_str("  ")?;
        }
        Ok(())
    }
}

pub fn format_path(tree: &PlaceTree, path: &PlacePath) -> String {
    render_path(tree, path, false)
}

pub fn format_source_path(tree: &PlaceTree, path: &PlacePath) -> String {
    render_path(tree, path, true)
}

fn render_path(tree: &PlaceTree, path: &PlacePath, source_names: bool) -> String {
    let mut ancestors = Vec::new();
    let mut visited = HashSet::new();
    let mut current = Some(path.base);
    while let Some(place_id) = current {
        if !visited.insert(place_id) {
            return format!("<cyclic place #{}>", place_id.0);
        }

        let Some(place) = tree.get(place_id) else {
            return format!("<invalid place #{}>", place_id.0);
        };

        if !source_names || (place_id != PLACE_ROOT && place.parent != Some(PLACE_ROOT)) {
            ancestors.push(place.name.as_str());
        }
        
        current = place.parent;
    }
    ancestors.reverse();

    let mut rendered = String::new();
    for (index, name) in ancestors.into_iter().enumerate() {
        if index == 0 {
            rendered.push_str(name);
        } else if name.parse::<usize>().is_ok() {
            rendered.push('[');
            rendered.push_str(name);
            rendered.push(']');
        } else {
            rendered.push('.');
            rendered.push_str(name);
        }
    }

    let mut is_prefix_expression = false;
    for projection in &path.projections {
        match projection {
            Projection::Field(field) => {
                if is_prefix_expression {
                    rendered = format!("({rendered})");
                }
                rendered.push('.');
                rendered.push_str(field);
                is_prefix_expression = false;
            }
            Projection::Index(index) => {
                if is_prefix_expression {
                    rendered = format!("({rendered})");
                }
                match index {
                    Index::Constant(index) => rendered.push_str(&format!("[{index}]")),
                    Index::Dynamic => rendered.push_str("[*]"),
                }
                is_prefix_expression = false;
            }
            Projection::Deref => {
                rendered.insert(0, '*');
                is_prefix_expression = true;
            }
        }
    }

    rendered
}

fn fmt_place_tree(tree: &PlaceTree, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    writeln!(f, ".")?;
    fmt_place(tree, f, PLACE_ROOT, "", true, &mut HashSet::new())
}

fn fmt_place(
    tree: &PlaceTree,
    f: &mut fmt::Formatter<'_>,
    place_id: PlaceId,
    prefix: &str,
    is_last: bool,
    ancestors: &mut HashSet<PlaceId>,
) -> fmt::Result {
    let connector = if is_last { "└── " } else { "├── " };
    if !ancestors.insert(place_id) {
        return writeln!(f, "{prefix}{connector}<cyclic place #{}>", place_id.0);
    }

    let Some(place) = tree.get(place_id) else {
        return writeln!(f, "{prefix}{connector}<invalid place #{}>", place_id.0);
    };
    writeln!(f, "{prefix}{connector}{}", place.name)?;

    let child_connector = if is_last { "    " } else { "│   " };
    let child_prefix = format!("{prefix}{child_connector}");
    for (index, child) in place.children.iter().enumerate() {
        fmt_place(
            tree,
            f,
            *child,
            &child_prefix,
            index + 1 == place.children.len(),
            ancestors,
        )?;
    }
    ancestors.remove(&place_id);

    Ok(())
}
