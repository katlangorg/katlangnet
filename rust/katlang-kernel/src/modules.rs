//! [RUN-04][law]. The same pre-order of load sites is used for recovered
//! syntax. The root syntax decision precedes the first request.
//! conformance: load-parameter-name-is-reserved.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![warn(clippy::arithmetic_side_effects)]

mod acquire;
mod discover;
pub mod source;
pub(crate) use acquire::{Settings, load, require};
pub(crate) use discover::{holder, holding};
pub use source::{Inputs, Issue, Limits, Modules, Resource, Response};

use crate::graph::{Definition, Graph, Instance, Name, Node, Rows, Term};
use crate::prelude::Prelude;
use crate::reports::{Phase, Reason, Reports};
use crate::walk::{Pending, child};

#[derive(Clone, Copy)]
enum Visit {
    Body(Instance),
    Expression(Node),
    Children(Node, usize),
    Bundle(Rows, usize),
    Properties(Instance, usize),
    Arms(Instance, usize),
}

pub(crate) fn directive(arena: &Graph, name: Name, n: Node) -> Option<Rows> {
    if let Term::Call(f, args) = arena.expr(n).term
        && let Term::Read(word) = arena.expr(f).term
        && word.0 == name.0
    {
        return Some(args);
    }
    None
}

struct Walk {
    work: Pending<Visit>,
    bodies: Vec<bool>,
    nodes: Vec<bool>,
}

fn first(seen: &mut [bool], i: usize) -> bool {
    if let Some(done) = seen.get_mut(i)
        && !*done
    {
        *done = true;
        return true;
    }
    false
}

impl Walk {
    fn new(arena: &Graph, root: Option<Instance>) -> Self {
        let mut work = Pending::new();
        if let Some(id) = root {
            work.push(Visit::Body(id));
        }
        let mut bodies = Vec::new();
        for _b in arena.bodies.iter() {
            bodies.push(false);
        }
        let mut nodes = Vec::new();
        for _n in arena.nodes.iter() {
            nodes.push(false);
        }
        Self {
            work,
            bodies,
            nodes,
        }
    }

    fn body(&mut self, arena: &Graph, id: Instance) {
        if first(&mut self.bodies, id.0) {
            let b = arena.body(id);
            if b.pending {
                return;
            }
            if matches!(b.kind, Definition::Family) {
                self.work.push(Visit::Arms(id, 0));
            } else {
                if let Definition::Alias { target, .. } = b.kind {
                    self.work.push(Visit::Expression(target));
                } else {
                    self.work.push(Visit::Bundle(b.output, 0));
                }
                self.work.push(Visit::Properties(id, 0));
            }
            self.work.push(Visit::Bundle(b.opens, 0));
        }
    }

    fn step(&mut self, arena: &Graph, visit: Visit) -> Option<Node> {
        match visit {
            Visit::Body(id) => self.body(arena, id),
            Visit::Expression(n) => {
                if first(&mut self.nodes, n.0) {
                    if let Term::Block(id) = arena.expr(n).term {
                        self.work.push(Visit::Body(id));
                    } else {
                        self.work.push(Visit::Children(n, 0));
                    }
                    return Some(n);
                }
            }
            Visit::Children(n, i) => {
                if let Some((v, _)) = child(arena, arena.expr(n).term, i) {
                    self.work.push(Visit::Children(n, i.saturating_add(1)));
                    self.work.push(Visit::Expression(v));
                }
            }
            Visit::Bundle(row, i) => {
                if let Some(&v) = arena.bundle_items(row).get(i) {
                    self.work.push(Visit::Bundle(row, i.saturating_add(1)));
                    self.work.push(Visit::Expression(v));
                }
            }
            Visit::Properties(id, i) => {
                if let Some(&m) = arena.body(id).properties.get(i) {
                    self.work.push(Visit::Properties(id, i.saturating_add(1)));
                    self.work.push(Visit::Body(arena.property(m).body));
                }
            }
            Visit::Arms(id, i) => {
                if let Some(arm) = arena.body(id).arms.get(i) {
                    self.work.push(Visit::Arms(id, i.saturating_add(1)));
                    self.work.push(Visit::Body(arm.body));
                }
            }
        }
        None
    }
}

pub(crate) fn unavailable(
    arena: &Graph,
    root: Option<Instance>,
    prelude: Prelude,
    notices: &mut Reports,
) -> bool {
    let name = arena.property(prelude.directive).name;
    let mut cursor = Walk::new(arena, root);
    let mut found = false;
    while let Some(&v) = cursor.work.pop() {
        if let Some(n) = cursor.step(arena, v)
            && directive(arena, name, n).is_some()
        {
            found = true;
            notices.error(Phase::Loading, arena.expr(n).site, Reason::Unavailable);
        }
    }
    found
}

/// Inspect the actual post-elaboration tree. Provisional status is
/// determined earlier, before name detection. On malformed syntax a
/// reserved binder can change the recovered callee to a parameter, so
/// this later observation cannot be used to change the earlier decision.
pub fn unresolved(a: &crate::Analysis) -> Option<Node> {
    let arena = &a.program;
    let name = arena.property(a.prelude.directive).name;
    let mut cursor = Walk::new(arena, a.root);
    let mut answer = None;
    while answer.is_none()
        && let Some(&v) = cursor.work.pop()
    {
        if let Some(n) = cursor.step(arena, v)
            && directive(arena, name, n).is_some()
        {
            answer = Some(n);
        }
    }
    answer
}
