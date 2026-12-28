//! One ordered structural walk for preflight and admission. A bundle is
//! a sharing boundary, with zero cost. An ordinary declaration's head
//! retains its provenance in the arena but is not an edge to itself.

use super::{Definition, Graph, Instance, Node, Part, Patterns, Rows, Site, Term};
use crate::walk;

#[derive(Clone, Copy)]
pub(crate) struct Edge {
    pub(crate) part: Part,
    pub(crate) site: Option<Site>,
}

fn one(part: Part) -> Option<Edge> {
    Some(Edge { part, site: None })
}

fn expression(arena: &Graph, n: Node, i: usize) -> Option<Edge> {
    let term = arena.expr(n).term;
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form holds expressions only"
    )]
    match term {
        Term::Block(id) if i == 0 => one(Part::Body(id)),
        Term::Capture(rows) | Term::List(rows) => {
            if i == 0 {
                one(Part::Rows(rows, matches!(term, Term::List(_))))
            } else {
                None
            }
        }
        Term::Call(target, rows) | Term::Select(target, rows) => match i {
            0 => one(Part::Expr(target)),
            1 => one(Part::Rows(rows, matches!(term, Term::Select(..)))),
            _ => None,
        },
        Term::Dot {
            receiver,
            fallback,
            arguments,
            ..
        } => match (i, arguments) {
            (0, _) => one(Part::Expr(receiver)),
            (1, _) => one(Part::Expr(fallback)),
            (2, Some(rows)) => one(Part::Rows(rows, false)),
            _ => None,
        },
        _ => {
            if let Some((child, _)) = walk::child(arena, term, i) {
                one(Part::Expr(child))
            } else {
                None
            }
        }
    }
}

#[expect(
    clippy::manual_is_multiple_of,
    reason = "K2: the extraction does not model is_multiple_of"
)]
fn clauses(arena: &Graph, id: Instance, i: usize) -> Option<Edge> {
    let a = arena.body(id);
    if let Some(arm) = a.arms.get(i / 2) {
        if i % 2 == 0 {
            one(Part::Head(arm.patterns))
        } else {
            one(Part::Body(arm.body))
        }
    } else {
        None
    }
}

fn payload(arena: &Graph, id: Instance, i: usize) -> Option<Edge> {
    let a = arena.body(id);
    match a.kind {
        Definition::Alias { target, .. } => {
            if i == 0 {
                one(Part::Expr(target))
            } else {
                None
            }
        }
        Definition::Family => clauses(arena, id, i),
        Definition::Inferred | Definition::Written | Definition::Branch | Definition::Native(_) => {
            match i {
                0 => one(Part::Rows(a.output, false)),
                1 => one(Part::Patterns(a.parameters)),
                _ => None,
            }
        }
    }
}

fn members(arena: &Graph, id: Instance, i: usize) -> Option<Edge> {
    let a = arena.body(id);
    if i == 0 {
        return one(Part::Rows(a.opens, false));
    }
    let j = i.saturating_sub(1);
    if let Some(&m) = a.properties.get(j) {
        let p = arena.property(m);
        let site = if arena.body(p.body).module.is_some() {
            p.site
        } else {
            None
        };
        return Some(Edge {
            part: Part::Body(p.body),
            site,
        });
    }
    payload(arena, id, j.saturating_sub(a.properties.len()))
}

fn body(arena: &Graph, id: Instance, i: usize, parent_last: bool) -> Option<Edge> {
    if let Some(p) = arena.body(id).parent {
        if parent_last {
            let a = arena.body(id);
            let count = if matches!(a.kind, Definition::Family) {
                crate::budget::scale(a.arms.len(), 2)
            } else if matches!(a.kind, Definition::Alias { .. }) {
                1
            } else {
                2
            };
            if i == a.properties.len().saturating_add(count).saturating_add(1) {
                return one(Part::Level(p));
            }
        } else if i == 0 {
            return one(Part::Level(p));
        } else {
            return members(arena, id, i.saturating_sub(1));
        }
    }
    members(arena, id, i)
}

/// A host scope has opens, declarations and an optional parent. Its
/// parameter names are stored in the lookup view, but are not patterns
/// to traverse for depth or admission.
fn level(arena: &Graph, id: Instance, i: usize, parent_last: bool) -> Option<Edge> {
    let a = arena.body(id);
    let mut at = i;
    if let Some(p) = a.parent {
        if parent_last {
            if i == a.properties.len().saturating_add(1) {
                return one(Part::Level(p));
            }
        } else if i == 0 {
            return one(Part::Level(p));
        } else {
            at = i.saturating_sub(1);
        }
    }
    if at <= a.properties.len() {
        members(arena, id, at)
    } else {
        None
    }
}

fn row(arena: &Graph, list: Rows, i: usize) -> Option<Edge> {
    if let Some(&n) = arena.bundle_items(list).get(i) {
        return one(Part::Expr(n));
    }
    None
}

fn nested(arena: &Graph, list: Patterns, i: usize) -> Option<Edge> {
    use crate::graph::PatternKind;
    if let Some(p) = arena.items(list).get(i) {
        match p.kind {
            PatternKind::List(ps) | PatternKind::Sequence(ps) | PatternKind::Unpack(ps) => {
                one(Part::Patterns(ps))
            }
            PatternKind::Bind(_)
            | PatternKind::Number(_)
            | PatternKind::Text(_)
            | PatternKind::Boolean(_) => one(Part::Patterns(Patterns(0))),
        }
    } else {
        None
    }
}

pub(crate) fn child(arena: &Graph, part: Part, i: usize, parent_last: bool) -> Option<Edge> {
    match part {
        Part::Body(id) => body(arena, id, i, parent_last),
        Part::Level(p) => level(arena, arena.level(p).view, i, parent_last),
        Part::Expr(n) => expression(arena, n, i),
        Part::Rows(list, _) => row(arena, list, i),
        Part::Patterns(list) => nested(arena, list, i),
        Part::Head(list) => {
            if i == 0 {
                one(Part::Patterns(list))
            } else {
                None
            }
        }
    }
}
