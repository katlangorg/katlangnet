//! Check every table index before dereferencing even the first child.
//! An ownerless host level is never an algorithm, including when a forged
//! forward handle happens to name the storage used for a level's view.

use super::{Access, Entry, Graph, PatternKind, Site, Term};
use crate::graph::Definition;

fn location(site: Option<Site>) -> bool {
    if let Some(s) = site {
        s.span.start.0 <= s.span.end.0
    } else {
        true
    }
}

fn expression(g: &Graph, t: Term, count: usize) -> bool {
    let nodes = g.nodes.len();
    let rows = g.rows.len();
    match t {
        Term::Number(_) | Term::Empty | Term::Boolean(_) => true,
        Term::Text(n, _) | Term::Read(n) | Term::Parameter(n) => n.0 < g.names.words.len(),
        Term::Block(b) => b.0 < count,
        Term::List(r) | Term::Capture(r) => r.0 < rows,
        Term::Call(n, r) | Term::Select(n, r) => n.0 < nodes && r.0 < rows,
        Term::Unary(_, n) | Term::Spread(n, _) => n.0 < nodes,
        Term::Binary(_, a, b) => a.0 < nodes && b.0 < nodes,
        Term::Comparison(first, chain) => first.0 < nodes && chain.0 < g.links.len(),
        Term::Dot {
            receiver,
            member,
            fallback,
            arguments,
            ..
        } => {
            receiver.0 < nodes
                && member.0 < g.names.words.len()
                && fallback.0 < nodes
                && if let Some(r) = arguments {
                    r.0 < rows
                } else {
                    true
                }
        }
        Term::Hole | Term::Grace(..) => false,
    }
}

fn fits(index: usize, count: usize) -> bool {
    index < count
}

fn patterns(g: &Graph) -> bool {
    let mut valid = true;
    for group in g.patterns.iter() {
        for p in group.iter() {
            let found = match p.kind {
                PatternKind::Bind(b) => fits(b.name.0, g.names.words.len()),
                PatternKind::Text(n) => fits(n.0, g.names.words.len()),
                PatternKind::Number(_) | PatternKind::Boolean(_) => true,
                PatternKind::List(list)
                | PatternKind::Sequence(list)
                | PatternKind::Unpack(list) => fits(list.0, g.patterns.len()),
            };
            valid = valid && found && location(p.written);
        }
    }
    valid
}

fn declarations(g: &Graph, access: &[Access], count: usize) -> bool {
    let mut valid = true;
    for b in g.bodies.iter() {
        valid = valid
            && b.opens.0 < g.rows.len()
            && b.output.0 < g.rows.len()
            && b.parameters.0 < g.patterns.len();
        if let Some(parent) = b.parent {
            valid = valid && parent.0 < g.levels.len();
        }
        if let Definition::Alias { target, .. } = b.kind {
            valid = valid && target.0 < g.nodes.len();
        }
        for arm in b.arms.iter() {
            valid = valid && arm.body.0 < count && arm.patterns.0 < g.patterns.len();
        }
    }
    for m in g.members.iter() {
        valid = valid && m.name.0 < g.names.words.len() && m.body.0 < count && location(m.site);
    }
    for policy in access {
        if let Access::Captured { names, owners } = policy {
            for n in names.iter() {
                valid = valid && n.0 < g.names.words.len();
            }
            if let Some(reqs) = owners {
                for req in reqs.iter() {
                    valid = valid && req.name.0 < g.names.words.len();
                }
            }
        }
    }
    valid
}

pub(super) fn valid(g: &Graph, access: &[Access], count: usize, entry: Entry) -> bool {
    let mut valid = match entry {
        Entry::Algorithm(id) => fits(id.0, count),
        Entry::Expression(n) => fits(n.0, g.nodes.len()),
    };
    for e in g.nodes.iter() {
        valid = valid && expression(g, e.term, count) && location(e.site);
    }
    for r in g.rows.iter() {
        for n in r.iter() {
            valid = valid && n.0 < g.nodes.len();
        }
    }
    for chain in g.links.iter() {
        for link in chain.iter() {
            valid = valid && link.operand.0 < g.nodes.len();
        }
    }
    valid && patterns(g) && declarations(g, access, count)
}
