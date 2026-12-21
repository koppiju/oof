//! Algorithms on directed graphs given as successor lists (node `n` has the successors `succ[n]`).

/// The strongly connected components of the graph, each with its nodes in the order the traversal finished them;
/// the components come in reverse topological order (a component is listed before every component that reaches
/// it). Linear in the size of the graph (Tarjan's algorithm, iterative); the roots are tried in increasing order,
/// so the result depends only on the graph.
pub fn components(succ: &[Vec<usize>]) -> Vec<Vec<usize>> {
    components_within(succ, &|_| true)
}

/// The strongly connected components of the subgraph of the nodes for which `keep` holds (with the edges between
/// them), as [`components`] lists them.
pub fn components_within(succ: &[Vec<usize>], keep: &dyn Fn(usize) -> bool) -> Vec<Vec<usize>> {
    let n = succ.len();
    // `index[b]`: the visit number of `b` (`usize::MAX`: not visited); `low[b]`: the smallest visit number reached
    // from `b`'s subtree within its component
    let (mut index, mut low, mut on_stack) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stack, mut next, mut out) = (Vec::new(), 0, Vec::new());
    for root in 0..n {
        if index[root] != usize::MAX || !keep(root) {
            continue;
        }
        // the path of the traversal: each node with the position of its next successor to follow
        let mut path: Vec<(usize, usize)> = vec![(root, 0)];
        (index[root], low[root], on_stack[root]) = (next, next, true);
        stack.push(root);
        next += 1;
        while let Some((b, i)) = path.last_mut() {
            let b = *b;
            if let Some(&s) = succ[b].get(*i) {
                *i += 1;
                if !keep(s) {
                    continue;
                }
                if index[s] == usize::MAX {
                    (index[s], low[s], on_stack[s]) = (next, next, true);
                    stack.push(s);
                    next += 1;
                    path.push((s, 0));
                } else if on_stack[s] {
                    low[b] = low[b].min(index[s]);
                }
                continue;
            }
            path.pop();
            if let Some(&(parent, _)) = path.last() {
                low[parent] = low[parent].min(low[b]);
            }
            if low[b] == index[b] {
                let at = stack.iter().rposition(|x| *x == b).expect("the root of a component is on the stack");
                let component = stack.split_off(at);
                for x in &component {
                    on_stack[*x] = false;
                }
                out.push(component);
            }
        }
    }
    out
}

/// Whether the strongly connected component `component` is a cycle: several nodes, or one node that is its own
/// successor.
pub fn is_cycle(succ: &[Vec<usize>], component: &[usize]) -> bool {
    component.len() > 1 || component.first().is_some_and(|v| succ[*v].contains(v))
}

/// The nodes reached from `starts` by edges between nodes for which `keep` holds (the starts included, if kept).
pub fn reachable(succ: &[Vec<usize>], starts: &[usize], keep: &dyn Fn(usize) -> bool) -> Vec<bool> {
    let mut seen = vec![false; succ.len()];
    let mut work: Vec<usize> = starts.iter().copied().filter(|v| keep(*v)).collect();
    while let Some(v) = work.pop() {
        if std::mem::replace(&mut seen[v], true) {
            continue;
        }
        work.extend(succ[v].iter().copied().filter(|w| keep(*w) && !seen[*w]));
    }
    seen
}

/// The nodes that lie on a cycle: those of the strongly connected components with more than one node, and the
/// nodes that are their own successor.
pub fn on_cycle(succ: &[Vec<usize>]) -> Vec<bool> {
    let mut cyclic: Vec<bool> = (0..succ.len()).map(|b| succ[b].contains(&b)).collect();
    for component in components(succ).into_iter().filter(|c| c.len() > 1) {
        for x in component {
            cyclic[x] = true;
        }
    }
    cyclic
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn components_come_before_the_components_that_reach_them() {
        // 0 -> {1, 2} -> 3 -> 1
        let succ = vec![vec![1], vec![2], vec![3], vec![1]];
        let mut found = components(&succ);
        for c in &mut found {
            c.sort();
        }
        assert_eq!(found, vec![vec![1, 2, 3], vec![0]]);
    }

    /// Whether `start` is reached again from its successors (the definition, quadratic).
    fn reaches_itself(succ: &[Vec<usize>], start: usize) -> bool {
        let (mut seen, mut stack) = (vec![false; succ.len()], succ[start].clone());
        while let Some(x) = stack.pop() {
            if x == start {
                return true;
            }
            if !std::mem::replace(&mut seen[x], true) {
                stack.extend(&succ[x]);
            }
        }
        false
    }

    #[test]
    fn the_nodes_on_cycles_are_those_that_reach_themselves() {
        // pseudo-random graphs (a linear congruential generator), sparse and dense, with self-loops
        let mut seed: u64 = 7;
        let mut next = |m: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as usize % m
        };
        for round in 0..300 {
            let n = 1 + round % 23;
            let succ: Vec<Vec<usize>> = (0..n).map(|_| (0..next(3 + round % 3)).map(|_| next(n)).collect()).collect();
            let expected: Vec<bool> = (0..n).map(|b| reaches_itself(&succ, b)).collect();
            assert_eq!(on_cycle(&succ), expected, "{succ:?}");
        }
    }

    #[test]
    fn nested_cycles_are_one_component_until_the_head_is_removed() {
        // 0 -> 1 -> 2 -> 1, 2 -> 3 -> 0: one component; without 0, the inner cycle {1, 2} remains
        let succ = vec![vec![1], vec![2], vec![1, 3], vec![0], vec![]];
        let sorted = |mut cs: Vec<Vec<usize>>| {
            cs.iter_mut().for_each(|c| c.sort_unstable());
            cs
        };
        let all = sorted(components(&succ));
        assert!(all.contains(&vec![0, 1, 2, 3]) && all.contains(&vec![4]));
        let inner = sorted(components_within(&succ, &|v| v != 0 && v != 4));
        assert!(inner.contains(&vec![1, 2]) && inner.contains(&vec![3]));
        assert!(is_cycle(&succ, &[1, 2]) && !is_cycle(&succ, &[3]));
    }

    #[test]
    fn reachability_respects_removed_nodes() {
        let succ = vec![vec![1], vec![2], vec![0]];
        assert!(reachable(&succ, &[1], &|_| true)[0]);
        assert!(!reachable(&succ, &[1], &|v| v != 2)[0]);
    }
}
