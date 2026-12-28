//! Parent-first for host provenance, parent-last for declarations and
//! duplicate names. A second visit with the same handle contributes no
//! new conflict, duplicate or host token. The contextual walk is separate.

use super::{Definition, Graph, Index, Instance, Member, Name, Parent, Part, Pending, Term};
use crate::preflight::child;

pub(super) struct Order {
    pub(super) before: Vec<Instance>,
    pub(super) after: Vec<Part>,
    pub(super) duplicate: Option<Member>,
    pub(super) members: Index<Member>,
    pub(super) repeated: bool,
    pub(super) heads: Index<()>,
    pub(super) active: Index<()>,
    /// The parts with several occurrences.
    pub(super) shared: Index<()>,
    identities: Index<()>,
}

/// The name that the target of an alias starts with.
pub(super) fn alias_head(g: &Graph, id: Instance) -> Option<Name> {
    let Definition::Alias { target, .. } = g.body(id).kind else {
        return None;
    };
    let mut current = target;
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = g.expr(current).term
    {
        current = receiver;
    }
    if let Term::Read(name) = g.expr(current).term {
        Some(name)
    } else {
        None
    }
}

impl Order {
    fn new() -> Self {
        Self {
            before: Vec::new(),
            after: Vec::new(),
            duplicate: None,
            members: Index::new(),
            repeated: false,
            heads: Index::new(),
            active: Index::new(),
            shared: Index::new(),
            identities: Index::new(),
        }
    }

    fn record(&mut self, g: &Graph, id: Instance, owner: bool) {
        let a = g.body(id);
        if owner && !matches!(a.kind, Definition::Native(_)) {
            if !self.identities.insert(a.identity.0, 0, ()) {
                self.repeated = true;
            }
            self.before.push(id);
        }
        if let Some(name) = alias_head(g, id) {
            self.heads.insert(name.0, 0, ());
        }
        for &m in a.properties.iter() {
            let name = g.property(m).name;
            if !self.members.insert(id.0, name.0, m) && self.duplicate.is_none() {
                self.duplicate = Some(m);
            }
        }
    }

    /// Does this level declare a name that starts an alias target?
    fn heading(&self, g: &Graph, id: Instance) -> bool {
        let mut found = false;
        for &m in g.body(id).properties.iter() {
            found = found || self.heads.get(g.property(m).name.0, 0).is_some();
        }
        found
    }
}

/// The levels that declare the head of some alias target. Every head is
/// known only after the whole walk.
fn listed(g: &Graph, order: &Order) -> Index<()> {
    let mut found = Index::new();
    for &part in order.after.iter() {
        let level = match part {
            Part::Body(id) => Some(id),
            Part::Level(p) => Some(g.level(p).view),
            Part::Expr(_) | Part::Rows(..) | Part::Head(_) | Part::Patterns(_) => None,
        };
        if let Some(id) = level
            && order.heading(g, id)
        {
            found.insert(id.0, 0, ());
        }
    }
    found
}

#[derive(Clone, Copy)]
enum Task {
    Enter(Part),
    More(Part, usize),
}

fn fresh(seen: &mut Index<()>, part: Part) -> bool {
    let (tag, index) = part.key();
    seen.insert(tag, index, ())
}

pub(super) fn parents(g: &Graph, root: Part) -> Vec<Parent> {
    let mut found = Vec::new();
    if g.levels.is_empty() {
        return found;
    }
    let mut seen = Index::new();
    let mut todo = Pending::new();
    todo.push(Task::Enter(root));
    while let Some(&task) = todo.pop() {
        match task {
            Task::Enter(part) => {
                if fresh(&mut seen, part) {
                    if let Part::Level(p) = part {
                        found.push(p);
                    }
                    todo.push(Task::More(part, 0));
                }
            }
            Task::More(part, i) => {
                if let Some(edge) = child(g, part, i, false) {
                    todo.push(Task::More(part, i.saturating_add(1)));
                    todo.push(Task::Enter(edge.part));
                }
            }
        }
    }
    found
}

fn enter(g: &Graph, order: &mut Order, part: Part, todo: &mut Pending<Task>, all: bool) {
    match part {
        Part::Body(id) => {
            let a = g.body(id);
            if a.pending && !all {
                if let Some(p) = a.parent {
                    todo.push(Task::Enter(Part::Level(p)));
                }
                return;
            }
            order.record(g, id, true);
        }
        Part::Level(p) => order.record(g, g.level(p).view, false),
        Part::Expr(_) | Part::Rows(..) | Part::Head(_) | Part::Patterns(_) => {}
    }
    todo.push(Task::More(part, 0));
}

pub(super) fn declarations(g: &Graph, root: Part) -> Order {
    traverse(g, root, false)
}

pub(super) fn traverse(g: &Graph, root: Part, all: bool) -> Order {
    let mut order = Order::new();
    let mut seen = Index::new();
    let mut todo = Pending::new();
    todo.push(Task::Enter(root));
    while let Some(&task) = todo.pop() {
        match task {
            Task::Enter(part) => {
                if fresh(&mut seen, part) {
                    enter(g, &mut order, part, &mut todo, all);
                } else {
                    fresh(&mut order.shared, part);
                }
            }
            Task::More(part, i) => {
                if let Some(edge) = child(g, part, i, true) {
                    todo.push(Task::More(part, i.saturating_add(1)));
                    todo.push(Task::Enter(edge.part));
                } else {
                    order.after.push(part);
                }
            }
        }
    }
    order.active = listed(g, &order);
    order
}
