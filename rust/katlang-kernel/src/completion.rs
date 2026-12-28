//! The order in which [formula lifting][law] completes a program. The
//! opens and declarations of a body precede its own rows. A block in a
//! row is completed at its written occurrence. This is a different order
//! from discovery of the signature equations.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-unified-formula-lifting-law-september-30-2026

#![warn(clippy::arithmetic_side_effects)]

use crate::graph::{Graph, Instance, Node, Rows, Term};
use crate::overlay::Map;
use crate::scope::{Index, Inner, Scopes, declared};
use crate::walk::{self, Pending};

#[derive(Clone, Copy)]
pub(crate) enum Event {
    /// The first edge to a body, before anything inside it.
    Enter(Inner),
    /// All declarations of the body are complete, and none of its rows.
    Signature(Instance),
    /// One expression of the body, before anything written inside it.
    Visit(Instance, Node),
    /// One slot of a call. All of them are read before any is rewritten.
    Slot(Instance, Node),
    /// The body itself is complete.
    Marker(Instance),
}

#[derive(Clone, Copy)]
enum Step {
    Body(Inner),
    /// Output rows first. The right sides of deconstructions follow them.
    Rows(Instance, usize, bool),
    Visit(Instance, Node),
    Slots(Instance, Rows, usize),
    Arguments(Instance, Rows, usize),
    Children(Instance, Node, usize),
    Report(Event),
}

impl Event {
    /// The body whose text the event is about.
    pub(crate) fn body(self) -> Instance {
        match self {
            Self::Enter(at) => at.body,
            Self::Signature(id) | Self::Marker(id) | Self::Visit(id, _) | Self::Slot(id, _) => id,
        }
    }
}

pub(crate) struct Completion {
    work: Pending<Step>,
    seen: Index<()>,
}

impl Completion {
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    pub(crate) fn new(scopes: &Scopes) -> Self {
        let mut work = Pending::new();
        if let Some(&body) = scopes.order.get(0) {
            work.push(Step::Body(Inner { body, site: None }));
        }
        Self {
            work,
            seen: Index::new(),
        }
    }

    fn enter(&mut self, list: &[Inner]) {
        let mut i = list.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&next) = list.get(i) {
                self.work.push(Step::Body(next));
            }
        }
    }

    fn schedule(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        self.work.push(Step::Report(Event::Marker(id)));
        self.work.push(Step::Rows(id, 0, true));
        self.work.push(Step::Rows(id, 0, false));
        self.work.push(Step::Report(Event::Signature(id)));
        self.enter(&declared(arena, id));
        self.enter(&scopes.opened(arena, id));
    }

    fn row(&mut self, scopes: &Scopes, map: &Map, id: Instance, i: usize, hoisted: bool) {
        if let Some(row) = scopes.level(id).written.get(i) {
            self.work.push(Step::Rows(id, i.saturating_add(1), hoisted));
            if (row.container.0 != id.0) == hoisted {
                self.work.push(Step::Visit(id, map.at(row.value).detected));
            }
        }
    }

    // A call resolves its callee first. A member call reaches its receiver
    // last, because the receiver is no argument of a declared member.
    fn visit(&mut self, arena: &Graph, id: Instance, n: Node) {
        let e = arena.expr(n);
        match e.term {
            Term::Block(body) => self.work.push(Step::Body(Inner { body, site: e.site })),
            Term::Call(callee, arguments) => {
                self.work.push(Step::Arguments(id, arguments, 0));
                self.work.push(Step::Slots(id, arguments, 0));
                self.work.push(Step::Visit(id, callee));
            }
            Term::Dot {
                receiver,
                arguments,
                ..
            } => {
                self.work.push(Step::Visit(id, receiver));
                if let Some(rows) = arguments {
                    self.work.push(Step::Arguments(id, rows, 0));
                    self.work.push(Step::Slots(id, rows, 0));
                    self.work.push(Step::Report(Event::Slot(id, receiver)));
                }
            }
            Term::Read(_)
            | Term::Parameter(_)
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Hole
            | Term::Grace(..)
            | Term::Capture(_)
            | Term::List(_)
            | Term::Select(..)
            | Term::Spread(..)
            | Term::Unary(..)
            | Term::Binary(..)
            | Term::Comparison(..) => self.work.push(Step::Children(id, n, 0)),
        }
    }

    fn advance(&mut self, arena: &Graph, scopes: &Scopes, map: &Map, step: Step) -> Option<Event> {
        match step {
            Step::Body(at) => {
                if !scopes.before(at.body) && self.seen.insert(at.body.0, 0, ()) {
                    self.schedule(arena, scopes, at.body);
                    return Some(Event::Enter(at));
                }
            }
            Step::Rows(id, i, hoisted) => self.row(scopes, map, id, i, hoisted),
            Step::Visit(id, n) => {
                self.visit(arena, id, n);
                return Some(Event::Visit(id, n));
            }
            Step::Slots(id, rows, i) => {
                if let Some(&n) = arena.bundle_items(rows).get(i) {
                    self.work.push(Step::Slots(id, rows, i.saturating_add(1)));
                    return Some(Event::Slot(id, n));
                }
            }
            Step::Arguments(id, rows, i) => {
                if let Some(&n) = arena.bundle_items(rows).get(i) {
                    self.work
                        .push(Step::Arguments(id, rows, i.saturating_add(1)));
                    self.work.push(Step::Visit(id, n));
                }
            }
            Step::Children(id, n, i) => {
                if let Some((child, _)) = walk::child(arena, arena.expr(n).term, i) {
                    self.work.push(Step::Children(id, n, i.saturating_add(1)));
                    self.work.push(Step::Visit(id, child));
                }
            }
            Step::Report(event) => return Some(event),
        }
        None
    }

    pub(crate) fn next(&mut self, arena: &Graph, scopes: &Scopes, map: &Map) -> Option<Event> {
        while let Some(&step) = self.work.pop() {
            let event = self.advance(arena, scopes, map, step);
            if event.is_some() {
                return event;
            }
        }
        None
    }
}
