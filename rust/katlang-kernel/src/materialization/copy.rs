//! The [written text of a clause][law], once more. The provisional view
//! of the clause stays as it was published. A selection works on this
//! copy alone, so nothing that was decided earlier is decided again.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![warn(clippy::arithmetic_side_effects)]

use super::{Original, prefix};
use crate::graph::{
    Arm, Chain, Deconstruction, Expression, Graph, Instance, Link, Node, Property, Rows, Term,
};
use crate::scope::Index;
use crate::walk::{Pending, child};

#[derive(Clone, Copy)]
enum Task {
    Body(Instance),
    Close(Instance),
    Visit(Node),
    Leave(Node),
}

pub(super) struct Copies {
    bodies: Index<Instance>,
    nodes: Index<Node>,
    /// Each new expression with the one that it repeats.
    pub(super) pairs: Vec<(Node, Node)>,
    work: Pending<Task>,
}

fn written(text: &[Original], id: Instance) -> Original {
    let Some(&saved) = text.get(id.0) else {
        unreachable!("invariant: the text of every body is kept")
    };
    saved
}

/// The bodies that a body declares, the right sides of its
/// deconstructions among them.
fn contents(arena: &Graph, id: Instance) -> Vec<Instance> {
    let body = arena.body(id);
    let mut found = Vec::new();
    for &m in body.properties.iter() {
        found.push(arena.property(m).body);
    }
    for &arm in body.arms.iter() {
        found.push(arm.body);
    }
    found
}

impl Copies {
    fn new() -> Self {
        Self {
            bodies: Index::new(),
            nodes: Index::new(),
            pairs: Vec::new(),
            work: Pending::new(),
        }
    }

    /// The copy of a body, or the body itself if it is shared.
    pub(super) fn body(&self, id: Instance) -> Instance {
        if let Some(&copy) = self.bodies.get(id.0, 0) {
            return copy;
        }
        id
    }

    pub(super) fn node(&self, n: Node) -> Node {
        if let Some(&copy) = self.nodes.get(n.0, 0) {
            return copy;
        }
        n
    }

    fn reach(&mut self, arena: &mut Graph, id: Instance) {
        if self.bodies.get(id.0, 0).is_some() {
            return;
        }
        let copy = arena.again(id);
        self.bodies.insert(id.0, 0, copy);
        self.work.push(Task::Body(id));
    }

    /// A module that nobody asked to copy is read in place.
    fn inner(&mut self, arena: &mut Graph, id: Instance) {
        if arena.body(id).module.is_none() {
            self.reach(arena, id);
        }
    }

    fn rows(&mut self, arena: &Graph, rows: Rows) {
        let items = arena.bundle_items(rows);
        let mut i = items.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = items.get(i) {
                self.work.push(Task::Visit(n));
            }
        }
    }

    fn enter(&mut self, arena: &mut Graph, text: &[Original], id: Instance) {
        let from = written(text, id);
        self.work.push(Task::Close(id));
        self.rows(arena, from.output);
        self.rows(arena, from.opens);
        let inner = contents(arena, id);
        for &body in inner.iter() {
            self.inner(arena, body);
        }
    }

    fn visit(&mut self, arena: &mut Graph, n: Node) {
        if self.nodes.get(n.0, 0).is_some() {
            return;
        }
        self.work.push(Task::Leave(n));
        let term = arena.expr(n).term;
        if let Term::Block(id) = term {
            self.inner(arena, id);
        } else {
            let mut i = 0usize;
            while let Some((next, _)) = child(arena, term, i) {
                self.work.push(Task::Visit(next));
                i = i.saturating_add(1);
            }
        }
    }

    fn bundle(&self, arena: &mut Graph, rows: Rows) -> Rows {
        if rows.0 == 0 {
            return rows;
        }
        let mut items = Vec::new();
        for &n in arena.bundle_items(rows) {
            items.push(self.node(n));
        }
        arena.bundle(items)
    }

    fn chain(&self, arena: &mut Graph, from: Chain) -> Chain {
        let mut links = Vec::new();
        if let Some(items) = arena.links.get(from.0) {
            for &link in items.iter() {
                links.push(Link {
                    op: link.op,
                    operand: self.node(link.operand),
                });
            }
        }
        let id = Chain(arena.links.len());
        arena.links.push(links);
        id
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn term(&self, arena: &mut Graph, term: Term) -> Term {
        match term {
            Term::Number(_)
            | Term::Text(_, _)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Read(_)
            | Term::Parameter(_)
            | Term::Hole => term,
            Term::Grace(n, before, after) => Term::Grace(self.node(n), before, after),
            Term::Block(id) => Term::Block(self.body(id)),
            Term::Capture(rows) => Term::Capture(self.bundle(arena, rows)),
            Term::List(rows) => Term::List(self.bundle(arena, rows)),
            Term::Call(f, rows) => Term::Call(self.node(f), self.bundle(arena, rows)),
            Term::Dot {
                receiver,
                member,
                site,
                arguments,
                fallback,
            } => {
                let arguments = if let Some(rows) = arguments {
                    Some(self.bundle(arena, rows))
                } else {
                    None
                };
                Term::Dot {
                    receiver: self.node(receiver),
                    member,
                    site,
                    arguments,
                    fallback: self.node(fallback),
                }
            }
            Term::Select(n, rows) => Term::Select(self.node(n), self.bundle(arena, rows)),
            Term::Spread(n, site) => Term::Spread(self.node(n), site),
            Term::Unary(op, n) => Term::Unary(op, self.node(n)),
            Term::Binary(op, a, b) => Term::Binary(op, self.node(a), self.node(b)),
            Term::Comparison(n, tail) => Term::Comparison(self.node(n), self.chain(arena, tail)),
        }
    }

    fn leave(&mut self, arena: &mut Graph, n: Node) {
        let from = arena.expr(n);
        let term = self.term(arena, from.term);
        let copy = Node(arena.nodes.len());
        arena.nodes.push(Expression {
            term,
            site: from.site,
            extent: from.extent,
        });
        self.nodes.insert(n.0, 0, copy);
        self.pairs.push((copy, n));
    }

    fn declarations(&self, arena: &mut Graph, id: Instance, copy: Instance) {
        let members = prefix(&arena.body(id).properties, arena.body(id).properties.len());
        for &m in members.iter() {
            let p = arena.property(m);
            let body = self.body(p.body);
            arena.declare(Property {
                owner: copy,
                body,
                ..p
            });
        }
    }

    fn arms(&self, arena: &Graph, id: Instance) -> Vec<Arm> {
        let mut arms = Vec::new();
        for &arm in arena.body(id).arms.iter() {
            arms.push(Arm {
                body: self.body(arm.body),
                ..arm
            });
        }
        arms
    }

    fn assignment(&self, written: Option<Deconstruction>) -> Option<Deconstruction> {
        if let Some(Deconstruction::Projection(holder, i)) = written {
            return Some(Deconstruction::Projection(self.body(holder), i));
        }
        written
    }

    fn close(&mut self, arena: &mut Graph, text: &[Original], id: Instance) {
        let from = written(text, id);
        let copy = self.body(id);
        let opens = self.bundle(arena, from.opens);
        let output = self.bundle(arena, from.output);
        let arms = self.arms(arena, id);
        let assignment = self.assignment(arena.body(id).assignment);
        self.declarations(arena, id, copy);
        let target = arena.edit(copy);
        target.kind = from.kind;
        target.parameters = from.parameters;
        target.opens = opens;
        target.output = output;
        target.arms = arms;
        target.assignment = assignment;
    }

    /// Copy the written text of some bodies with everything inside them.
    /// What they share is shared again.
    pub(super) fn of(arena: &mut Graph, text: &[Original], roots: &[Instance]) -> Self {
        let mut copies = Self::new();
        for &id in roots {
            copies.reach(arena, id);
        }
        while let Some(&task) = copies.work.pop() {
            match task {
                Task::Body(id) => copies.enter(arena, text, id),
                Task::Close(id) => copies.close(arena, text, id),
                Task::Visit(n) => copies.visit(arena, n),
                Task::Leave(n) => copies.leave(arena, n),
            }
        }
        copies
    }
}

/// Where copied expressions come from. A copy of a copy belongs to the
/// expression that the parser made.
pub(super) struct Origins {
    sources: Index<Node>,
    latest: Index<Node>,
}

impl Origins {
    pub(super) fn new() -> Self {
        Self {
            sources: Index::new(),
            latest: Index::new(),
        }
    }

    pub(super) fn written(&self, n: Node) -> Node {
        if let Some(&source) = self.sources.get(n.0, 0) {
            return source;
        }
        n
    }

    pub(super) fn newest(&self, n: Node) -> Node {
        if let Some(&copy) = self.latest.get(n.0, 0) {
            return copy;
        }
        n
    }

    pub(super) fn record(&mut self, pairs: &[(Node, Node)]) {
        for &(copy, from) in pairs {
            let source = self.written(from);
            self.sources.insert(copy.0, 0, source);
            self.latest.replace(source.0, 0, copy);
        }
    }
}
