//! Validate nested algorithms in source order. A shared part is entered
//! again only in a context that changes what an alias below it reads.
//! Parent scopes always start a separate lexical path, even if reached
//! through a shared block. Contexts can still multiply along a chain of
//! shared levels, so the walk has a bound of its own.

use super::aliases::{Chains, Scope};
use super::invariants::Heads;
use super::regions::Regions;
use super::{Graph, Instance, Member, Order, Part, Pending, Verdict};
use crate::budget::{ENTRY, Meter, Policy};
use crate::catalog::Catalog;
use crate::preflight::child;

#[derive(Clone, Copy)]
struct Frame {
    part: Part,
    context: Scope,
    label: Option<Member>,
    index: usize,
}

#[derive(Clone, Copy)]
enum Task {
    Enter(Frame),
    More(Frame),
}

struct Validation {
    /// The shared parts that were entered, each with its region.
    visited: Catalog,
    regions: Regions,
    chains: Chains,
    heads: Heads,
    clock: Meter,
    error: Option<Verdict>,
    todo: Pending<Task>,
}

impl Validation {
    /// A part below a shared ancestor can receive many contexts
    /// through a single edge. Cut every lookup at the nearest level
    /// that can answer a free head. When the whole graph lacks those
    /// names, every incoming context has the same empty suffix.
    fn first(&mut self, order: &Order, part: Part, context: Scope) -> bool {
        let (tag, id) = part.key();
        let shared = order.shared.get(tag, id).is_some();
        if !shared && !self.regions.has_dependencies() {
            return true;
        }
        let region = if self.regions.independent(part) {
            Scope(0)
        } else {
            let names = self.regions.names(part);
            self.chains.region(order, names, context, &mut self.clock)
        };
        let mut key = crate::scope::pair(tag, id);
        key.symbols.push(region.0);
        if self.visited.find(&key).is_some() || !self.clock.allocate(ENTRY) {
            return false;
        }
        let (_, fresh) = self.visited.intern(key);
        fresh
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn algorithm(&mut self, g: &Graph, order: &Order, id: Instance, f: Frame) -> Option<Verdict> {
        let name = if let Some(m) = f.label {
            Some(g.property(m).name)
        } else {
            None
        };
        self.clock.spend(g.body(id).arms.len());
        let problem = self.heads.check(g, id, name);
        if problem.is_some() {
            return problem;
        }
        self.chains.check(g, order, f.context, id, &mut self.clock)
    }

    fn enter(&mut self, g: &Graph, order: &Order, mut frame: Frame) {
        if let Part::Body(id) = frame.part
            && g.body(id).module.is_some()
        {
            frame.context = Scope(0);
        }
        if !self.first(order, frame.part, frame.context) {
            return;
        }
        match frame.part {
            Part::Body(id) => {
                let a = g.body(id);
                if a.pending {
                    if let Some(p) = a.parent {
                        self.todo.push(Task::Enter(Frame {
                            part: Part::Level(p),
                            context: Scope(0),
                            label: None,
                            index: 0,
                        }));
                    }
                    return;
                }
                self.error = self.algorithm(g, order, id, frame);
                if self.error.is_some() {
                    return;
                }
                frame.context = self
                    .chains
                    .extend(g, order, frame.context, id, &mut self.clock);
            }
            Part::Level(p) => {
                frame.context = self.chains.host(g, order, p, &mut self.clock);
                frame.label = None;
            }
            Part::Expr(_) => frame.label = None,
            Part::Head(_) | Part::Patterns(_) => return,
            Part::Rows(..) => {}
        }
        self.todo.push(Task::More(frame));
    }

    fn next(&mut self, g: &Graph, mut f: Frame) {
        if let Some(edge) = child(g, f.part, f.index, true) {
            let mut label = f.label;
            if f.index > 0 && matches!(edge.part, Part::Body(_)) {
                let owner = match f.part {
                    Part::Body(id) => Some(id),
                    Part::Level(p) => Some(g.level(p).view),
                    Part::Expr(_) | Part::Rows(..) | Part::Head(_) | Part::Patterns(_) => None,
                };
                if let Some(id) = owner
                    && let Some(&m) = g.body(id).properties.get(f.index.saturating_sub(1))
                {
                    label = Some(m);
                }
            }
            f.index = f.index.saturating_add(1);
            self.todo.push(Task::More(f));
            self.todo.push(Task::Enter(Frame {
                part: edge.part,
                context: f.context,
                label,
                index: 0,
            }));
        }
    }
}

pub(super) fn check(g: &Graph, order: &Order, root: Part) -> Verdict {
    let mut clock = Meter::new(g, Policy::standard());
    let mut cursor = Validation {
        visited: Catalog::new(),
        regions: Regions::new(g, order, &mut clock),
        chains: Chains::new(),
        heads: Heads::new(),
        clock,
        error: None,
        todo: Pending::new(),
    };
    cursor.todo.push(Task::Enter(Frame {
        part: root,
        context: Scope(0),
        label: None,
        index: 0,
    }));
    while cursor.error.is_none()
        && cursor.clock.spend(1)
        && let Some(&task) = cursor.todo.pop()
    {
        match task {
            Task::Enter(frame) => cursor.enter(g, order, frame),
            Task::More(frame) => cursor.next(g, frame),
        }
    }
    if let Some(reason) = cursor.clock.failure {
        Verdict::Limit(reason)
    } else if let Some(bad) = cursor.error {
        bad
    } else {
        Verdict::Admitted
    }
}
