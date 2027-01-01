//! Q6 and Q7. Only the author's rows participate in inference. Grace
//! sums counts per declaration before the fixed schedule of exchanges.
//! Every contributing source token belongs to one written document.
//! Shared module bodies run this operation once at their own root.

#![warn(clippy::arithmetic_side_effects)]

use super::solve::Changes;
use super::{
    Facts, Graph, Index, Input, Instance, Name, Node, Resolution, Route, Scopes, Term, fallback,
};
use crate::graph::{Capture, Mode};
use crate::scope::Binding;

#[derive(Clone, Copy)]
enum Direction {
    Left,
    Right,
}

#[derive(Clone, Copy)]
struct Vote {
    name: Name,
    first: Option<Input>,
    waiting: bool,
    /// Exact on every platform. The counts of a large source do not fit
    /// into 32 bits.
    left: u64,
    right: u64,
    place: usize,
}

impl Vote {
    fn new(name: Name) -> Self {
        Self {
            name,
            first: None,
            waiting: false,
            left: 0,
            right: 0,
            place: 0,
        }
    }

    fn weight(&mut self, left: usize, right: usize) {
        // Both totals are bounded by the represented source length.
        let (Some(a), Some(b)) = (
            self.left.checked_add(left as u64),
            self.right.checked_add(right as u64),
        ) else {
            unreachable!("invariant: disjoint written marker occurrences")
        };
        self.left = a;
        self.right = b;
    }

    fn remaining(self, direction: Direction) -> u64 {
        match direction {
            Direction::Left => self.left.saturating_sub(self.right),
            Direction::Right => self.right.saturating_sub(self.left),
        }
    }

    fn step(&mut self, direction: Direction) {
        match direction {
            Direction::Left => self.left = self.left.saturating_sub(1),
            Direction::Right => self.right = self.right.saturating_sub(1),
        }
    }
}

struct Votes {
    index: Index<usize>,
    values: Vec<Vote>,
    order: Vec<usize>,
    original: Vec<usize>,
}

impl Votes {
    fn new() -> Self {
        Self {
            index: Index::new(),
            values: Vec::new(),
            order: Vec::new(),
            original: Vec::new(),
        }
    }

    fn id(&mut self, name: Name) -> usize {
        if let Some(&v) = self.index.get(name.0, 0) {
            return v;
        }
        let v = self.values.len();
        self.index.insert(name.0, 0, v);
        self.values.push(Vote::new(name));
        v
    }

    fn edit(&mut self, key: usize) -> &mut Vote {
        let Some(v) = self.values.get_mut(key) else {
            unreachable!("invariant: the input vote belongs to this level")
        };
        v
    }

    fn vote(&self, key: usize) -> Vote {
        let Some(&v) = self.values.get(key) else {
            unreachable!("invariant: scheduled input")
        };
        v
    }

    fn record(&mut self, arena: &Graph, scopes: &Scopes, input: Input, enabled: Option<bool>) {
        let key = self.id(input.name);
        if matches!(enabled, Some(false)) {
            return;
        }
        if enabled.is_none() {
            self.edit(key).waiting = true;
            return;
        }
        if self.vote(key).first.is_none() {
            let i = self.order.len();
            self.order.push(key);
            self.original.push(key);
            let vote = self.edit(key);
            vote.place = i;
            vote.first = Some(input);
        }
        let mut current = input.first;
        while let Some(edge) = scopes.site(current) {
            if let Some(parent) = edge.parent
                && let Term::Grace(_, left, right) = arena.expr(parent).term
            {
                self.edit(key).weight(left, right);
                current = parent;
            } else {
                return;
            }
        }
    }

    fn move_to(&mut self, key: usize, i: usize) {
        let Some(slot) = self.order.get_mut(i) else {
            unreachable!("invariant: exchange stays within the list")
        };
        *slot = key;
        self.edit(key).place = i;
    }

    fn turn(&mut self, key: usize, direction: Direction) {
        loop {
            let current = self.vote(key);
            let amount = current.remaining(direction);
            if amount == 0 {
                return;
            }
            let to = match direction {
                Direction::Left => {
                    if current.place == 0 {
                        return;
                    }
                    current.place.saturating_sub(1)
                }
                Direction::Right => current.place.saturating_add(1),
            };
            let Some(&other) = self.order.get(to) else {
                return;
            };
            if self.vote(other).remaining(direction) >= amount {
                return;
            }
            self.move_to(other, current.place);
            self.move_to(key, to);
            self.edit(key).step(direction);
        }
    }

    fn chosen(&self) -> Vec<Input> {
        let mut inputs = Vec::new();
        for &key in self.order.iter() {
            if let Some(input) = self.vote(key).first {
                inputs.push(input);
            }
        }
        inputs
    }

    fn agrees(&self, other: &Self) -> bool {
        let mut same = true;
        for (i, &key) in self.order.iter().enumerate() {
            if let Some(&found) = other.order.get(i)
                && self.vote(key).name.0 != other.vote(found).name.0
            {
                same = false;
            }
        }
        same
    }

    fn unknown(&self) -> Vec<Name> {
        let mut undecided = Vec::new();
        for v in self.values.iter() {
            if v.waiting && v.first.is_none() {
                undecided.push(v.name);
            }
        }
        undecided
    }

    fn reorder(&mut self) {
        let mut i = self.original.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&key) = self.original.get(i) {
                self.turn(key, Direction::Right);
            }
        }
        while let Some(&key) = self.original.get(i) {
            self.turn(key, Direction::Left);
            i = i.saturating_add(1);
        }
    }
}

fn participates(
    table: &Facts,
    arena: &Graph,
    owner: Instance,
    n: Node,
    guard: Option<Node>,
) -> Option<bool> {
    let selected = table.reference(n).resolution;
    if !matches!(selected, Resolution::Pending | Resolution::Missing)
        && !matches!(selected, Resolution::Parameter(p) if p.0 == owner.0)
    {
        return Some(false);
    }
    let verdict = if let Some(edge) = guard {
        if let Term::Dot { member, .. } = arena.expr(edge).term
            && table.intrinsic(member).is_some()
        {
            return Some(false);
        }
        match table.reference(edge).route {
            Route::Extension(_) => Some(true),
            Route::Pending if table.reference(edge).participates => Some(true),
            Route::Pending => None,
            Route::Declared(_) | Route::BranchOnly(_) | Route::Failure | Route::Intrinsic(_, _) => {
                Some(false)
            }
        }
    } else {
        Some(true)
    };
    if matches!(selected, Resolution::Pending) && !matches!(verdict, Some(false)) {
        None
    } else {
        verdict
    }
}

impl Facts {
    fn votes(&self, arena: &Graph, scopes: &Scopes, id: Instance) -> Votes {
        let mut votes = Votes::new();
        let runtime = self.member_reference(arena, id);
        for &n in scopes.level(id).occurrences.iter() {
            if let Term::Read(name) = arena.expr(n).term
                && let Some(site) = scopes.site(n)
                && !site.in_open
            {
                let guard = fallback(arena, scopes, n);
                let mut ok = participates(self, arena, id, n, guard);
                if matches!(runtime, Some(true)) {
                    ok = Some(false);
                }
                if runtime.is_none() && !matches!(ok, Some(false)) {
                    ok = None;
                }
                votes.record(
                    arena,
                    scopes,
                    Input {
                        name,
                        first: n,
                        fallback: guard,
                    },
                    ok,
                );
            }
        }
        votes
    }

    // No pass could decide the receiver of this step. The written name
    // still counts as used.
    pub(super) fn undecided(&self, arena: &Graph, edge: Node) -> bool {
        if let Term::Dot { member, .. } = arena.expr(edge).term {
            let r = self.reference(edge);
            return matches!(r.route, Route::Pending)
                && !r.participates
                && self.intrinsic(member).is_none();
        }
        false
    }

    // Grace moves no name in a list that some pass left open.
    fn movable(&self, arena: &Graph, scopes: &Scopes, id: Instance) -> bool {
        let mut settled = self.summary(id).complete;
        for &n in scopes.level(id).occurrences.iter() {
            if self.undecided(arena, n)
                && let Some(site) = scopes.site(n)
                && !site.in_open
            {
                settled = false;
            }
        }
        settled
    }

    /// An occurrence that counts as a use of a name this body infers.
    fn counted(&self, arena: &Graph, scopes: &Scopes, id: Instance, n: Node) -> Option<Input> {
        if let Term::Read(name) = arena.expr(n).term
            && let Some(site) = scopes.site(n)
            && !site.in_open
            && matches!(self.reference(n).resolution, Resolution::Parameter(owner) if owner.0 == id.0)
        {
            let guard = fallback(arena, scopes, n);
            if let Some(edge) = guard
                && !matches!(self.reference(edge).route, Route::Extension(_))
                && !self.reference(edge).participates
                && !self.undecided(arena, edge)
            {
                return None;
            }
            return Some(Input {
                name,
                first: n,
                fallback: guard,
            });
        }
        None
    }

    fn tally(&self, arena: &Graph, scopes: &Scopes, id: Instance, nodes: &[Node]) -> Votes {
        let mut votes = Votes::new();
        for &n in nodes.iter() {
            if let Some(input) = self.counted(arena, scopes, id, n) {
                votes.record(arena, scopes, input, Some(true));
            }
        }
        votes
    }

    pub(super) fn reorder_inputs(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        let mut votes = self.tally(arena, scopes, id, &self.summary(id).detected);
        let mut certain = self.movable(arena, scopes, id);
        // An unsure receiver call can leave two orders of the names.
        if certain && self.spreads {
            let other = self.arranged(arena, scopes, id, true);
            certain = votes.agrees(&self.tally(arena, scopes, id, &other));
        }
        if certain {
            votes.reorder();
        }
        let inputs = votes.chosen();
        self.edit(id).inputs = inputs;
    }

    pub(super) fn detect(
        &mut self,
        arena: &Graph,
        scopes: &mut Scopes,
        id: Instance,
        changes: &mut Changes,
    ) {
        if self.summary(id).complete {
            return;
        }
        let votes = self.votes(arena, scopes, id);
        // Q6 is keyed by name. A negative decision is observable by
        // nested readers while some other name in this body still waits.
        for vote in votes.values.iter() {
            if !vote.waiting && vote.first.is_none() && scopes.exclude(id, vote.name) {
                changes.changed = true;
            }
        }
        let undecided = votes.unknown();
        let inputs = votes.chosen();
        let complete = undecided.is_empty();
        let summary = self.edit(id);
        if complete || inputs.len() != summary.inputs.len() {
            changes.changed = true;
        }
        summary.has_input = !inputs.is_empty();
        summary.inputs = inputs;
        summary.undecided = undecided;
        summary.complete = complete;
        self.publish_inputs(arena, scopes, id);
    }

    pub(super) fn publish_inputs(&self, arena: &Graph, scopes: &mut Scopes, id: Instance) {
        for input in self.summary(id).inputs.iter() {
            scopes.promote(
                id,
                Binding {
                    capture: Capture {
                        name: input.name,
                        mode: Mode::Normal,
                        marker: None,
                        record: crate::graph::Record::Detected(input.first),
                        original: None,
                        hole: false,
                        entry: 0,
                    },
                    written: None,
                    origin: arena.expr(input.first).site,
                },
            );
        }
    }
}
