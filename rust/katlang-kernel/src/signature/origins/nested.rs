//! Replace selected capture origins in immutable nested groups. Every
//! list here can also belong to another body or to a written pattern.
//! Copy only the lists on a changed path. Each group keeps its original
//! locations.

#![warn(clippy::arithmetic_side_effects)]

use super::{Graph, Index, Meter, Pattern, PatternKind, Patterns, Pending, shapes};

#[derive(Clone, Copy)]
enum Step {
    Visit(Patterns),
    Finish(Patterns),
}

fn regroup(p: Pattern, id: Patterns) -> Pattern {
    let kind = match p.kind {
        PatternKind::Sequence(_) => PatternKind::Sequence(id),
        PatternKind::List(_) => PatternKind::List(id),
        PatternKind::Unpack(_) => PatternKind::Unpack(id),
        PatternKind::Bind(_)
        | PatternKind::Number(_)
        | PatternKind::Text(_)
        | PatternKind::Boolean(_) => return p,
    };
    Pattern { kind, ..p }
}

fn item(changes: &Index<Pattern>, copies: &Index<Patterns>, p: Pattern) -> Option<Pattern> {
    if let PatternKind::Bind(b) = p.kind
        && let Some(&v) = changes.get(b.name.0, 0)
    {
        return Some(v);
    }
    if let Some(old) = shapes::child(p)
        && let Some(&id) = copies.get(old.0, 0)
    {
        return Some(regroup(p, id));
    }
    None
}

fn finish(
    arena: &mut Graph,
    changes: &Index<Pattern>,
    copies: &mut Index<Patterns>,
    id: Patterns,
    meter: &mut Meter,
) {
    let mut changed = false;
    let mut items = Vec::new();
    for &old in arena.items(id) {
        if let Some(new) = item(changes, copies, old) {
            changed = true;
            items.push(new);
        } else {
            items.push(old);
        }
    }
    if changed && meter.allocate(items.len().saturating_add(1)) {
        let copy = arena.signature(items);
        copies.insert(id.0, 0, copy);
    }
}

/// The list with these captures in place of its own ones by name.
pub(in crate::signature) fn replaced(
    arena: &mut Graph,
    list: Patterns,
    changes: &Index<Pattern>,
    meter: &mut Meter,
) -> Patterns {
    let mut copies = Index::new();
    let mut visited = Index::new();
    let mut work = Pending::new();
    work.push(Step::Visit(list));
    while let Some(&step) = work.pop() {
        match step {
            Step::Visit(id) => {
                if visited.insert(id.0, 0, ()) && meter.read(arena.items(id).len()) {
                    work.push(Step::Finish(id));
                    for &p in arena.items(id) {
                        if let Some(child) = shapes::child(p) {
                            work.push(Step::Visit(child));
                        }
                    }
                }
            }
            Step::Finish(id) => finish(arena, changes, &mut copies, id, meter),
        }
    }
    if let Some(&copy) = copies.get(list.0, 0) {
        return copy;
    }
    list
}
