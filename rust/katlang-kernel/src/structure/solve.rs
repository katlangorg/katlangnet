//! Settle dependencies by change notification. Ordinary dependencies
//! cannot certify a cycle. Only conclusive successors participate in
//! target refusal. A carrier stops structure, never the target walk.

#![warn(clippy::arithmetic_side_effects)]

use super::opens::Answer;
use super::{
    Endpoint, Extent, Facts, Gate, Graph, Index, Instance, Link, Meter, Namespace, Prelude, Scopes,
};
use crate::walk::Pending;

/// What one step has read, learnt and still waits for.
pub(super) struct Changes {
    pub(super) changed: bool,
    dependencies: Vec<Instance>,
    pub(super) reads: usize,
    /// The reads that are left to the operation. A step that uses them up
    /// ends its scans. The meter then refuses the whole analysis.
    allowance: usize,
    pub(super) answers: Vec<Answer>,
    pub(super) kept: usize,
}

impl Changes {
    pub(super) fn new(allowance: usize) -> Self {
        Self {
            changed: false,
            dependencies: Vec::new(),
            reads: 0,
            allowance,
            answers: Vec::new(),
            kept: 0,
        }
    }

    /// Count the entries of a list before they are read.
    pub(super) fn reserve(&mut self, count: usize) -> bool {
        self.reads = self.reads.saturating_add(count);
        self.within()
    }

    /// A scan that had to end early has found nothing out.
    pub(super) fn within(&self) -> bool {
        self.reads <= self.allowance
    }

    pub(super) fn read(&mut self) -> bool {
        self.reserve(1)
    }

    /// Charge what the step has read and kept.
    pub(super) fn settle(&self, meter: &mut Meter) -> bool {
        meter.read(self.reads) && meter.allocate(crate::budget::scale(self.kept, 3))
    }

    /// Certificates count what they read as work.
    pub(super) fn certify(&self, meter: &mut Meter) -> bool {
        meter.spend(self.reads.saturating_add(1))
    }

    pub(super) fn wait(&mut self, source: Instance) {
        self.dependencies.push(source);
    }

    pub(super) fn observe(&mut self, source: Instance, value: Namespace) -> Namespace {
        self.read();
        if matches!(value, Namespace::Pending) {
            self.wait(source);
        }
        value
    }
}

/// The bodies of one operation that still have work. A body that an
/// earlier operation settled never changes, so it needs no listener.
pub(super) struct Queue {
    entries: Vec<Instance>,
    waiting: Vec<bool>,
    cursor: usize,
    listeners: Vec<Vec<Instance>>,
    registered: Index<()>,
}

impl Queue {
    fn schedule(&mut self, scopes: &Scopes, id: Instance) {
        if let Some(at) = scopes.place(id)
            && let Some(slot) = self.waiting.get_mut(at)
            && !*slot
        {
            *slot = true;
            self.entries.push(id);
        }
    }

    pub(super) fn next(&mut self, scopes: &Scopes) -> Option<Instance> {
        if let Some(&v) = self.entries.get(self.cursor) {
            self.cursor = self.cursor.saturating_add(1);
            if let Some(at) = scopes.place(v)
                && let Some(slot) = self.waiting.get_mut(at)
            {
                *slot = false;
            }
            return Some(v);
        }
        self.cursor = 0;
        self.entries = Vec::new();
        None
    }

    pub(super) fn new(scopes: &Scopes) -> Self {
        let mut listeners = Vec::new();
        let mut waiting = Vec::new();
        for _id in scopes.order.iter() {
            listeners.push(Vec::new());
            waiting.push(false);
        }
        let mut q = Self {
            waiting,
            entries: Vec::new(),
            cursor: 0,
            listeners,
            registered: Index::new(),
        };
        for &id in scopes.order.iter() {
            q.schedule(scopes, id);
        }
        q
    }

    pub(super) fn subscribe(
        &mut self,
        scopes: &Scopes,
        id: Instance,
        changes: &Changes,
        meter: &mut Meter,
    ) {
        for &dep in changes.dependencies.iter() {
            if dep.0 != id.0
                && let Some(at) = scopes.place(dep)
                && self.registered.insert(dep.0, id.0, ())
                && let Some(list) = self.listeners.get_mut(at)
            {
                if !meter.allocate(4) {
                    return;
                }
                list.push(id);
            }
        }
    }

    pub(super) fn changed(&mut self, scopes: &Scopes, id: Instance) {
        self.schedule(scopes, id);
        let Some(at) = scopes.place(id) else {
            return;
        };
        let mut i = 0usize;
        while let Some(list) = self.listeners.get(at)
            && let Some(&reader) = list.get(i)
        {
            self.schedule(scopes, reader);
            i = i.saturating_add(1);
        }
    }

    fn process(
        &mut self,
        arena: &Graph,
        scopes: &mut Scopes,
        layers: &mut Layers,
        facts: &mut Facts,
        meter: &mut Meter,
    ) {
        while let Some(id) = self.next(scopes) {
            let count = scopes.level(id).occurrences.len();
            if !meter.spend(crate::budget::scale(count.saturating_add(1), 3)) {
                return;
            }
            let mut delta = Changes::new(meter.unread());
            layers.step(arena, scopes, facts, id, &mut delta);
            if !delta.settle(meter) {
                return;
            }
            self.subscribe(scopes, id, &delta, meter);
            if delta.changed {
                self.changed(scopes, id);
            }
        }
    }
}

/// The two lower strata. A later operation reads what they hold of an
/// earlier one, as it reads the facts of formation.
pub(crate) struct Layers {
    raw: Facts,
    lower: Facts,
}

fn restriction(first: Endpoint, second: Endpoint) -> Gate {
    match (first, second) {
        (Endpoint::Refused, _) | (_, Endpoint::Refused) => Gate::Refuse,
        (Endpoint::Pending, _) | (_, Endpoint::Pending) => Gate::Waiting,
        _ => Gate::Allow,
    }
}

fn unresolved_marker(arena: &Graph, scopes: &Scopes, facts: &Facts, id: Instance) -> bool {
    let summary = facts.summary(id);
    if !summary.complete
        && !summary.held_marker
        && summary.row.is_some()
        && scopes.level(id).region == 0
        && let Some((n, _)) = super::marked_name(arena, scopes, id)
    {
        return matches!(facts.reference(n).resolution, super::Resolution::Pending);
    }
    false
}

impl Layers {
    /// The reading without markers has reached quiescence. It can only
    /// justify stripping a marker with a binding. When the head itself
    /// still waits for an enclosing list, end its reference chain here.
    /// Install all such answers before waking any of the readers.
    fn keep_markers(&mut self, arena: &Graph, scopes: &Scopes, facts: &mut Facts, q: &mut Queue) {
        for &id in scopes.order.iter() {
            if unresolved_marker(arena, scopes, facts, id) {
                self.raw.edit(id).keep_marker(id);
                self.lower.edit(id).keep_marker(id);
                facts.edit(id).keep_marker(id);
                q.changed(scopes, id);
            }
        }
    }

    pub(crate) fn new(prelude: Prelude) -> Self {
        Self {
            raw: Facts::empty(prelude),
            lower: Facts::empty(prelude),
        }
    }

    // All strata use one set of Q6 answers, those of Formation. A
    // dependency on a name or cycle wakes the reader in every stratum.
    fn step(
        &mut self,
        arena: &Graph,
        scopes: &mut Scopes,
        facts: &mut Facts,
        id: Instance,
        changes: &mut Changes,
    ) {
        let own = facts.summary(id);
        self.raw.edit(id).complete = own.complete;
        self.raw.edit(id).has_input = own.has_input;
        self.lower.edit(id).complete = own.complete;
        self.lower.edit(id).has_input = own.has_input;

        self.raw.project(arena, scopes, id, changes);
        self.raw.providers(arena, scopes, id, changes);
        self.raw.transport(arena, id, false, changes);
        self.raw.direct_namespace(arena, scopes, id, changes);

        let first = self.raw.summary(id).endpoint;
        self.lower.edit(id).guard = restriction(first, Endpoint::Body(id));
        self.lower.project(arena, scopes, id, changes);
        self.lower.providers(arena, scopes, id, changes);
        self.lower.transport(arena, id, false, changes);
        self.lower.direct_namespace(arena, scopes, id, changes);

        facts.edit(id).guard = restriction(first, self.lower.summary(id).endpoint);
        facts.project(arena, scopes, id, changes);
        facts.providers(arena, scopes, id, changes);
        facts.detect(arena, scopes, id, changes);
        facts.transport(arena, id, true, changes);
        facts.direct_namespace(arena, scopes, id, changes);
    }
}

#[derive(Clone, Copy)]
enum Path {
    Target,
    Surface,
    Direct,
    Receiver,
    DirectReceiver,
}

#[derive(Clone, Copy)]
struct Next {
    body: Instance,
    pending: bool,
}

// Every member above the body that a path stops at is still pending.
fn expansion(facts: &Facts, arena: &Graph, id: Instance) -> Option<Next> {
    let summary = facts.summary(id);
    if matches!(summary.extent, Extent::Waiting)
        && summary.complete
        && !summary.has_input
        && let Some(row) = summary.row
        && let Some(stop) = facts.stop(arena, row)
    {
        return Some(Next {
            body: stop.body,
            pending: stop.step.is_some(),
        });
    }
    None
}

fn direct_expansion(facts: &Facts, id: Instance) -> Option<Next> {
    let summary = facts.summary(id);
    if matches!(summary.direct, Namespace::Pending) && matches!(summary.guard, Gate::Allow) {
        if let Some(body) = summary.direct_wait {
            return Some(Next {
                body,
                pending: true,
            });
        }
        if let Some(body) = summary.direct_target {
            return Some(Next {
                body,
                pending: false,
            });
        }
    }
    None
}

fn successor(facts: &Facts, arena: &Graph, id: Instance, mode: Path) -> Option<Next> {
    if matches!(mode, Path::Receiver) {
        return expansion(facts, arena, id);
    }
    if matches!(mode, Path::DirectReceiver) {
        return direct_expansion(facts, id);
    }
    let summary = facts.summary(id);
    if matches!(mode, Path::Surface | Path::Direct) {
        if matches!(summary.guard, Gate::Allow) {
            if matches!(mode, Path::Surface)
                && matches!(summary.surface, Namespace::Pending)
                && let Link::Target(body) = summary.link
            {
                return Some(Next {
                    body,
                    pending: false,
                });
            }
            if matches!(mode, Path::Direct)
                && matches!(summary.direct, Namespace::Pending)
                && let Some(body) = summary.direct_target
            {
                return Some(Next {
                    body,
                    pending: false,
                });
            }
        }
        return None;
    }
    if matches!(summary.endpoint, Endpoint::Pending)
        && let Link::Target(target) = summary.link
    {
        return Some(Next {
            body: target,
            pending: false,
        });
    }
    None
}

#[derive(Clone, Copy)]
enum Colour {
    Fresh,
    Visiting,
    Done,
}

/// No path that leaves the operation comes back, and what it reaches is
/// settled.
fn colour(marks: &[Colour], scopes: &Scopes, id: Instance) -> Colour {
    let Some(at) = scopes.place(id) else {
        return Colour::Done;
    };
    let Some(&v) = marks.get(at) else {
        unreachable!("invariant: one colour per body of the operation")
    };
    v
}

fn paint(marks: &mut [Colour], scopes: &Scopes, id: Instance, c: Colour) {
    if let Some(at) = scopes.place(id)
        && let Some(slot) = marks.get_mut(at)
    {
        *slot = c;
    }
}

fn visit(
    arena: &Graph,
    scopes: &Scopes,
    facts: &mut Facts,
    q: &mut Queue,
    marks: &mut [Colour],
    start: Instance,
    mode: Path,
) {
    let mut path = Pending::new();
    let mut current = start;
    while matches!(colour(marks, scopes, current), Colour::Fresh) {
        let Some(next) = successor(facts, arena, current, mode) else {
            break;
        };
        paint(marks, scopes, current, Colour::Visiting);
        path.push((current, next.pending));
        current = next.body;
    }
    // Every body on the way to a loop runs into it as well. A walk that
    // started elsewhere can have settled the loop already. Its verdict
    // then reaches the other bodies as an ordinary dependency.
    let repeated = matches!(colour(marks, scopes, current), Colour::Visiting);
    while let Some(&(id, has_member)) = path.pop() {
        paint(marks, scopes, id, Colour::Done);
        if repeated {
            match mode {
                Path::Surface => {
                    facts.edit(id).surface = Namespace::Known(id);
                    q.changed(scopes, id);
                }
                Path::Direct => {
                    facts.edit(id).direct = Namespace::Known(id);
                    q.changed(scopes, id);
                }
                Path::Target => {
                    facts.edit(id).endpoint = Endpoint::Refused;
                    q.changed(scopes, id);
                }
                Path::Receiver => {
                    facts.edit(id).extent = Extent::Endless;
                    if has_member {
                        facts.edit(id).returned = true;
                    }
                    q.changed(scopes, id);
                }
                Path::DirectReceiver => {
                    if has_member {
                        facts.edit(id).direct = Namespace::Known(id);
                        q.changed(scopes, id);
                    }
                }
            }
        }
    }
}

fn cycles(arena: &Graph, scopes: &Scopes, facts: &mut Facts, q: &mut Queue, mode: Path) {
    let mut marks = Vec::new();
    for _id in scopes.order.iter() {
        marks.push(Colour::Fresh);
    }
    for &id in scopes.order.iter() {
        if matches!(colour(&marks, scopes, id), Colour::Fresh) {
            visit(arena, scopes, facts, q, &mut marks, id, mode);
        }
    }
}

fn finish(arena: &Graph, scopes: &mut Scopes, facts: &mut Facts, meter: &mut Meter) {
    let mut complete = true;
    let mut i = 0usize;
    while let Some(&id) = scopes.order.get(i) {
        i = i.saturating_add(1);
        if !facts.summary(id).complete {
            // A provisional name on a list a module can still change
            // cannot reject the enclosing program's selection. Neither
            // can a clause that was judged before.
            if scopes.level(id).fixed_list && !scopes.examined(id) {
                complete = false;
            } else {
                // In the private recovery tree only established inputs
                // bind. A provisional read may see a sealed opened name.
                for name in facts.summary(id).undecided.iter() {
                    scopes.exclude(id, *name);
                }
            }
            facts.publish_inputs(arena, scopes, id);
        }
    }
    // The fallback binding remains observable even when the member
    // prevents its use. Participation is a separate route fact.
    project_final(arena, scopes, facts, meter);
    if meter.failure.is_some() {
        return;
    }
    if complete && !scopes.regions.is_empty() {
        facts.recover_opened(arena, scopes);
    }
    facts.settled = complete;
}

fn project_final(arena: &Graph, scopes: &Scopes, facts: &mut Facts, meter: &mut Meter) {
    for &id in scopes.order.iter() {
        if !meter.spend(scopes.level(id).occurrences.len().saturating_add(1)) {
            return;
        }
        let mut last = Changes::new(meter.unread());
        facts.project(arena, scopes, id, &mut last);
        // Promotion within this very level can complete a formerly
        // missing head as a parameter. It never creates a provider.
        for &written in arena.bundle_items(arena.body(id).opens) {
            facts.target(arena, scopes, written, &mut last);
        }
        if !last.settle(meter) {
            return;
        }
    }
}

pub(super) fn run(
    arena: &Graph,
    scopes: &mut Scopes,
    facts: &mut Facts,
    layers: &mut Layers,
    meter: &mut Meter,
) {
    let count = scopes.order.len();
    let nodes = scopes.fresh();
    if !meter.record(count)
        || !meter
            .allocate(crate::budget::scale(count, 8).saturating_add(crate::budget::scale(nodes, 4)))
    {
        return;
    }
    let mut q = Queue::new(scopes);
    layers.raw.extend(arena, scopes);
    layers.lower.extend(arena, scopes);
    loop {
        q.process(arena, scopes, layers, facts, meter);
        if !meter.spend(count) {
            break;
        }
        // A chain of transparent rows can itself return. Interpret
        // that refusal at the body asked about. Braces stop only these
        // two projections, so a target cycle alone cannot decide them.
        cycles(arena, scopes, &mut layers.raw, &mut q, Path::Surface);
        cycles(arena, scopes, &mut layers.raw, &mut q, Path::Direct);
        cycles(arena, scopes, &mut layers.lower, &mut q, Path::Surface);
        cycles(arena, scopes, &mut layers.lower, &mut q, Path::Direct);
        cycles(arena, scopes, facts, &mut q, Path::Surface);
        cycles(arena, scopes, facts, &mut q, Path::Direct);
        cycles(arena, scopes, &mut layers.raw, &mut q, Path::Target);
        cycles(arena, scopes, &mut layers.lower, &mut q, Path::Target);
        if q.entries.is_empty() {
            cycles(arena, scopes, &mut layers.raw, &mut q, Path::Receiver);
            cycles(arena, scopes, &mut layers.lower, &mut q, Path::Receiver);
            cycles(arena, scopes, facts, &mut q, Path::Receiver);
            cycles(arena, scopes, &mut layers.raw, &mut q, Path::DirectReceiver);
            cycles(
                arena,
                scopes,
                &mut layers.lower,
                &mut q,
                Path::DirectReceiver,
            );
            cycles(arena, scopes, facts, &mut q, Path::DirectReceiver);
        }
        if q.entries.is_empty() && meter.failure.is_none() {
            let raw = super::agreement::observe(arena, scopes, &mut layers.raw, meter, false);
            let lower = super::agreement::observe(arena, scopes, &mut layers.lower, meter, false);
            let formation = super::agreement::observe(arena, scopes, facts, meter, true);
            if raw || lower || formation {
                for &id in scopes.order.iter() {
                    q.schedule(scopes, id);
                }
            }
        }
        if q.entries.is_empty() && meter.failure.is_none() {
            layers.keep_markers(arena, scopes, facts, &mut q);
        }
        if q.entries.is_empty() {
            break;
        }
    }
    if meter.failure.is_none() {
        finish(arena, scopes, facts, meter);
    }
}
