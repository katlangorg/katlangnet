//! The admission-only static alias chase. Its lexical path consists of
//! declaring PROPERTY levels. Parameters, opens and the prelude contribute
//! no step. Each structural step enters the selected declaration's context.
//! An independent stack handles member paths, including inline blocks.

use super::{
    Definition, Failure, Graph, Index, Instance, Name, Node, Order, Parent, Pending, Term, Verdict,
    Violation,
};
use crate::budget::{ENTRY, Meter, scale};

#[derive(Clone, Copy)]
pub(super) struct Scope(pub(super) usize);

#[derive(Clone, Copy)]
struct Level {
    parent: Scope,
    owner: Instance,
}

#[derive(Clone, Copy)]
struct Location {
    context: Scope,
    id: Instance,
}

pub(super) struct Chains {
    slots: Vec<Level>,
    links: Index<Scope>,
    known: Index<()>,
}

/// The target that the last alias of a chain follows.
fn followed(g: &Graph, path: &[Location]) -> Option<Node> {
    if let Some(&last) = path.get(path.len().saturating_sub(1))
        && let Definition::Alias { target, .. } = g.body(last.id).kind
    {
        Some(target)
    } else {
        None
    }
}

fn declares(order: &Order, owner: Instance, names: &[Name]) -> bool {
    let mut found = false;
    for &name in names.iter() {
        found = found || order.members.get(owner.0, name.0).is_some();
    }
    found
}

impl Chains {
    pub(super) fn new() -> Self {
        Self {
            slots: Vec::new(),
            links: Index::new(),
            known: Index::new(),
        }
    }

    pub(super) fn extend(
        &mut self,
        g: &Graph,
        order: &Order,
        parent: Scope,
        owner: Instance,
        clock: &mut Meter,
    ) -> Scope {
        let outside = if g.body(owner).module.is_some() {
            Scope(0)
        } else {
            parent
        };
        // Every alias head in the graph is known. A level that declares
        // none of those names cannot participate in any lexical step.
        if order.active.get(owner.0, 0).is_none() {
            return outside;
        }
        if let Some(&answer) = self.links.get(outside.0, owner.0) {
            return answer;
        }
        if !clock.allocate(ENTRY) {
            return outside;
        }
        self.slots.push(Level {
            parent: outside,
            owner,
        });
        let answer = Scope(self.slots.len());
        self.links.insert(outside.0, owner.0, answer);
        answer
    }

    pub(super) fn host(&mut self, g: &Graph, order: &Order, p: Parent, clock: &mut Meter) -> Scope {
        let mut path = Pending::new();
        let mut next = Some(p);
        while let Some(h) = next {
            let view = g.level(h).view;
            path.push(view);
            next = g.body(view).parent;
        }
        let mut parent = Scope(0);
        while let Some(&id) = path.pop() {
            clock.spend(1);
            parent = self.extend(g, order, parent, id, clock);
        }
        parent
    }

    /// A context without its levels inside the innermost one that declares
    /// some of these names. Contexts with the same rest find the same
    /// declaration for each of them.
    pub(super) fn region(
        &self,
        order: &Order,
        names: &[Name],
        context: Scope,
        clock: &mut Meter,
    ) -> Scope {
        if names.is_empty() {
            return Scope(0);
        }
        let mut current = context;
        let mut found = Scope(0);
        while current.0 != 0
            && let Some(level) = self.slots.get(current.0.saturating_sub(1))
        {
            clock.spend(names.len());
            if declares(order, level.owner, names) {
                found = current;
                current = Scope(0);
            } else {
                current = level.parent;
            }
        }
        found
    }

    fn lexical(
        &self,
        g: &Graph,
        order: &Order,
        context: Scope,
        name: Name,
        clock: &mut Meter,
    ) -> Option<Location> {
        let mut current = context;
        let mut found = None;
        while current.0 != 0
            && let Some(level) = self.slots.get(current.0.saturating_sub(1))
        {
            clock.spend(1);
            if let Some(&m) = order.members.get(level.owner.0, name.0) {
                found = Some(Location {
                    context: current,
                    id: g.property(m).body,
                });
                current = Scope(0);
            } else {
                current = level.parent;
            }
        }
        found
    }

    fn step(
        &mut self,
        g: &Graph,
        order: &Order,
        context: Scope,
        row: Node,
        clock: &mut Meter,
    ) -> Option<Location> {
        let mut steps = Pending::new();
        let mut head = row;
        while let Term::Dot {
            receiver,
            member,
            arguments: None,
            ..
        } = g.expr(head).term
        {
            clock.spend(1);
            steps.push(member);
            head = receiver;
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "only a name or a block starts a static path"
        )]
        let mut here = match g.expr(head).term {
            Term::Read(name) => self.lexical(g, order, context, name, clock),
            Term::Block(id) if head.0 != row.0 => Some(Location { id, context }),
            _ => None,
        };
        while let Some(&name) = steps.pop() {
            here = if let Some(location) = here
                && let Some(&m) = order.members.get(location.id.0, name.0)
            {
                let outer = self.extend(g, order, location.context, location.id, clock);
                Some(Location {
                    context: outer,
                    id: g.property(m).body,
                })
            } else {
                None
            };
        }
        if let Some(value) = here
            && g.body(value.id).module.is_some()
        {
            return Some(Location {
                context: Scope(0),
                id: value.id,
            });
        }
        here
    }

    fn chase(
        &mut self,
        g: &Graph,
        order: &Order,
        context: Scope,
        id: Instance,
        clock: &mut Meter,
    ) -> Option<Node> {
        let mut current = Some(Location { context, id });
        let mut seen = Index::new();
        let mut path = Vec::new();
        let mut cycle = None;
        while let Some(location) = current {
            let body = g.body(location.id);
            current = None;
            if let Definition::Alias { target, .. } = body.kind
                && self.known.get(location.id.0, location.context.0).is_none()
                && clock.allocate(scale(ENTRY, 2))
            {
                clock.spend(1);
                if seen.insert(location.id.0, location.context.0, ()) {
                    path.push(location);
                    let inner = self.extend(g, order, location.context, location.id, clock);
                    current = self.step(g, order, inner, target, clock);
                } else {
                    // Blame the target that led back, not the revisited alias.
                    cycle = followed(g, &path);
                }
            }
        }
        if cycle.is_none() {
            for value in path.iter() {
                self.known.insert(value.id.0, value.context.0, ());
            }
        }
        cycle
    }

    pub(super) fn check(
        &mut self,
        g: &Graph,
        order: &Order,
        context: Scope,
        id: Instance,
        clock: &mut Meter,
    ) -> Option<Verdict> {
        let Definition::Alias { target, .. } = g.body(id).kind else {
            return None;
        };
        let shape = matches!(
            g.expr(target).term,
            Term::Read(_)
                | Term::Parameter(_)
                | Term::Dot {
                    arguments: None,
                    ..
                }
        );
        if !shape {
            return Some(Verdict::Refused(Failure {
                violation: Violation::InvalidAlias(target),
                site: g.expr(target).site,
            }));
        }
        if let Some(n) = self.chase(g, order, context, id, clock) {
            return Some(Verdict::Refused(Failure {
                violation: Violation::AliasCycle(n),
                site: g.expr(n).site,
            }));
        }
        None
    }
}
