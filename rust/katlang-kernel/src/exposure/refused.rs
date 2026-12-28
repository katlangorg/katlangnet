//! A target with no name or block at its head [opens nothing][law]. The
//! recovered program still charges the opening body for the names that
//! its text reads. No pass has resolved them, because a target has only
//! the direct lookup of its head. Each is selected here, by an ordinary
//! lookup in the finished scopes.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#static-open-target-validity

use super::collect::Work;
use super::paths::Trail;
use super::{
    Facts, Flow, Graph, Instance, Name, Need, Node, Resolution, Route, Scopes, Slot, Term,
};
use crate::structure::{Namespace, plain};
use crate::walk::Pending;

/// The head of a written path and its steps. The first step is on top.
fn split(arena: &Graph, receiver: Node, last: Name) -> (Node, Pending<Name>) {
    let mut steps = Pending::new();
    steps.push(last);
    let mut head = plain(arena, receiver);
    while let Term::Dot {
        receiver,
        member,
        arguments: None,
        ..
    } = arena.expr(head).term
    {
        steps.push(member);
        head = plain(arena, receiver);
    }
    (head, steps)
}

impl Flow {
    fn value(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        at: (Instance, Slot),
        name: Name,
        found: Resolution,
    ) {
        let (site, reader) = at;
        match found {
            Resolution::Parameter(owner) => self.include(reader, Need { name, owner }),
            Resolution::Direct(m) => self.read(arena, m, reader),
            Resolution::Opened(..)
            | Resolution::Ambiguous(_)
            | Resolution::Missing
            | Resolution::Present
            | Resolution::Pending
            | Resolution::Unused => self.opened_name(arena, scopes, site, reader, found),
        }
    }

    fn name(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        at: (Instance, Slot),
        name: Name,
    ) {
        let found = facts.finished(arena, scopes, at.0, name, &mut self.clock);
        self.value(arena, scopes, at, name, found);
    }

    // The text of a target reads the declarations of its own body before
    // any other binding, and so past a parameter that hides one of them.
    fn written(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        at: (Instance, Slot),
        name: Name,
    ) {
        if let Some(m) = scopes.member(at.0, name) {
            self.read(arena, m, at.1);
        } else {
            self.name(arena, scopes, facts, at, name);
        }
    }

    // A path from a name reads each declared member that it selects. It
    // reads the value of the head if there is none. The written shape does
    // not show that the members of a name exist, so every extension of
    // such a path is charged too. A block shows its members, and belongs
    // to the prelude, which has nothing to require.
    fn steps(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        at: (Instance, Slot),
        head: Node,
        mut steps: Pending<Name>,
    ) {
        let block = matches!(arena.expr(head).term, Term::Block(_));
        let mut found = Resolution::Unused;
        let mut place = Namespace::Value;
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other head is a value"
        )]
        match arena.expr(head).term {
            Term::Read(name) => {
                found = facts.finished(arena, scopes, at.0, name, &mut self.clock);
                place = facts.selected(arena, found);
            }
            Term::Block(id) => place = Namespace::Known(id),
            _ => {}
        }
        let mut last = found.member();
        let mut navigated = false;
        while let Some(&step) = steps.pop() {
            let route = facts.dot(scopes, place, step);
            if !block && let Route::Declared(m) = route {
                if let Some(through) = last {
                    self.crossing(arena, arena.property(through).body, at.1, Trail::Value);
                }
                self.read(arena, m, at.1);
                last = Some(m);
                navigated = true;
            }
            if facts.intrinsic(step).is_none() && (!block || matches!(route, Route::Extension(_))) {
                self.written(arena, scopes, facts, at, step);
            }
            place = facts.stepped(arena, route);
        }
        if let Term::Read(name) = arena.expr(head).term
            && (!navigated || matches!(found, Resolution::Opened(..)))
        {
            self.value(arena, scopes, at, name, found);
        }
    }

    pub(super) fn refused(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        id: Instance,
        target: Node,
    ) {
        let mut work = Work::new();
        work.push((target, Slot(id.0)));
        while let Some(&(n, reader)) = work.pop() {
            if !self.clock.spend(1) {
                return;
            }
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other form reads its operands"
            )]
            match arena.expr(n).term {
                Term::Read(name) => self.written(arena, scopes, facts, (id, reader), name),
                Term::Parameter(name) => self.name(arena, scopes, facts, (id, reader), name),
                Term::Dot {
                    receiver,
                    member,
                    arguments,
                    ..
                } => {
                    if let Some(args) = arguments {
                        self.bundle(arena, id, reader, args, &mut work);
                    }
                    let (head, steps) = split(arena, receiver, member);
                    if !matches!(arena.expr(head).term, Term::Read(_)) {
                        work.push((head, reader));
                    }
                    self.steps(arena, scopes, facts, (id, reader), head, steps);
                }
                Term::Block(_) => {}
                term => self.descend(arena, id, reader, term, &mut work),
            }
        }
    }
}
