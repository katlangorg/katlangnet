//! Evaluate one classification by simultaneous, dependency-first
//! rounds. Brent's checkpoint moves on powers of two. A repeated state
//! with period greater than one is distinct from exhausting the ledger.
//!
//! [law](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/lean/KatLangArityLaws/SignatureCompletion.lean)

use super::components::{self, Domain};
use super::{Answer, Graph, Index, Key, Meter, Patterns, Scopes, System, Target, shapes};

#[derive(Clone, Copy)]
enum Delay {
    Clear,
    Inherited,
    Guard(Key),
    /// A decided active edge reads a settled component with no answer.
    Meaningless,
}

pub(super) struct Reading {
    pub(super) consulted: Option<Key>,
    pub(super) classes: Vec<bool>,
    cells: Vec<Option<Answer>>,
    unassigned: Vec<bool>,
    waiting: Vec<bool>,
    pub(super) rounds: usize,
    pub(super) classifications: usize,
}

pub(super) fn nonempty(a: Answer) -> bool {
    a.patterns.0 != 0
}

impl Reading {
    pub(super) fn new(system: &System) -> Self {
        let mut classes = Vec::new();
        let mut cells = Vec::new();
        let mut unassigned = Vec::new();
        let mut waiting = Vec::new();
        for _eq in system.equations.iter() {
            cells.push(None);
            waiting.push(false);
            unassigned.push(false);
            classes.push(false);
        }
        Self {
            consulted: None,
            classes,
            cells,
            waiting,
            unassigned,
            rounds: 0,
            classifications: 0,
        }
    }

    pub(super) fn get(&self, key: Key) -> Option<Answer> {
        let Some(&answer) = self.cells.get(key.0) else {
            unreachable!("invariant: system equation")
        };
        answer
    }

    fn set(&mut self, key: Key, a: Option<Answer>) {
        if let Some(slot) = self.cells.get_mut(key.0) {
            *slot = a;
        }
    }

    pub(super) fn snapshot(&self, keys: &[Key]) -> Vec<Option<Answer>> {
        let mut out = Vec::new();
        for &k in keys {
            out.push(self.get(k));
        }
        out
    }

    pub(super) fn install(&mut self, keys: &[Key], values: &[Option<Answer>]) {
        for (i, &k) in keys.iter().enumerate() {
            if let Some(&value) = values.get(i) {
                self.set(k, value);
            }
        }
    }

    fn reset(&mut self, keys: &[Key], initial: Option<Answer>) {
        for &k in keys {
            self.set(k, initial);
        }
    }

    fn target(&self, arena: &Graph, dest: Target) -> Option<Answer> {
        match dest {
            Target::External(p) => Some(shapes::answer(arena, p)),
            Target::Equation(k) => self.get(k),
        }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn demands(
        &self,
        arena: &Graph,
        reads: &[super::Read],
        meter: &mut Meter,
    ) -> Option<Vec<Answer>> {
        let mut lifted = Vec::new();
        let mut seen = Index::new();
        for &r in reads {
            if components::active(r, &self.classes) && seen.insert(r.identity.0, 0, ()) {
                let Some(demand) = self.target(arena, r.target) else {
                    return None;
                };
                if !meter.read(arena.items(demand.patterns).len().saturating_add(1)) {
                    return None;
                }
                if demand.requires {
                    lifted.push(demand);
                }
            }
        }
        Some(lifted)
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn equation(
        &self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        key: Key,
        meter: &mut Meter,
    ) -> Option<Answer> {
        let eq = system.equation(key);
        if !meter.spend(eq.reads.len().saturating_add(1)) {
            return None;
        }
        let Some(lifted) = self.demands(arena, &eq.reads, meter) else {
            return None;
        };
        let count = arena.patterns.len();
        let fact = shapes::compose(arena, scopes, eq, &lifted);
        if !meter.allocate(
            arena
                .patterns
                .len()
                .saturating_sub(count)
                .saturating_add(arena.items(fact.patterns).len()),
        ) {
            return None;
        }
        Some(fact)
    }

    fn step(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) -> Vec<Option<Answer>> {
        let mut next = Vec::new();
        self.rounds = self.rounds.saturating_add(1);
        for &k in keys {
            let value = self.equation(arena, scopes, system, k, meter);
            if value.is_none() {
                return Vec::new();
            }
            next.push(value);
        }
        next
    }

    fn lifts(&self, keys: &[Key]) -> bool {
        for &k in keys {
            if matches!(self.get(k),Some(a) if a.requires) {
                return true;
            }
        }
        false
    }

    fn settle(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        let mut saved = self.snapshot(keys);
        let mut age = 0usize;
        let mut width = 1usize;
        loop {
            let next = self.step(arena, scopes, system, keys, meter);
            if next.len() != keys.len() {
                self.reset(keys, None);
                return;
            }
            if self.equal(arena, keys, &next) {
                self.install(keys, &next);
                return;
            }
            self.install(keys, &next);
            if self.equal(arena, keys, &saved) {
                self.reset(keys, None);
                return;
            }
            age = age.saturating_add(1);
            if age == width {
                saved = next;
                age = 0;
                width = width.saturating_add(width);
            }
        }
    }

    fn equal(&self, arena: &Graph, keys: &[Key], other: &[Option<Answer>]) -> bool {
        for (i, &k) in keys.iter().enumerate() {
            let Some(Some(a)) = other.get(i) else {
                return false;
            };
            let Some(b) = self.get(k) else {
                return false;
            };
            if !shapes::same(arena, *a, b) {
                return false;
            }
        }
        true
    }

    pub(super) fn component(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        keys: &[Key],
        recursive: bool,
        meter: &mut Meter,
    ) {
        let closed = shapes::answer(arena, Patterns(0));
        self.reset(keys, Some(closed));
        let gate = self.step(arena, scopes, system, keys, meter);
        if gate.len() != keys.len() {
            self.reset(keys, None);
            return;
        }
        self.install(keys, &gate);
        // Every vertex of a nontrivial SCC has an incoming internal
        // read. A singleton has one precisely on a self edge.
        if recursive && self.lifts(keys) {
            self.settle(arena, scopes, system, keys, meter);
        }
    }

    pub(super) fn fix(&mut self, k: Key, assigned: Option<bool>) {
        if let Some(slot) = self.classes.get_mut(k.0) {
            *slot = matches!(assigned, Some(true));
        }
        if let Some(slot) = self.unassigned.get_mut(k.0) {
            *slot = assigned.is_none();
        }
    }

    pub(super) fn pending(&self, k: Key) -> bool {
        matches!(self.waiting.get(k.0), Some(true))
    }

    fn is_unassigned(&self, g: Key) -> bool {
        matches!(self.unassigned.get(g.0), Some(true))
    }

    // Only a fixed zero-argument callee makes a guard irrelevant.
    // Every local target remains an edge, even if a previous trial
    // left a closed answer in its cell. An absent lower fact can
    // still make an active read fail.
    pub(super) fn relevant(
        &self,
        arena: &Graph,
        groups: &components::Partition,
        target: Target,
    ) -> bool {
        match target {
            Target::External(p) => shapes::requires(arena, p),
            Target::Equation(k) => {
                if groups.parent(k).is_none()
                    && let Some(&Some(a)) = self.cells.get(k.0)
                {
                    return a.requires;
                }
                true
            }
        }
    }

    fn unknown(
        &self,
        arena: &Graph,
        system: &System,
        groups: &super::components::Partition,
        own: usize,
        k: Key,
    ) -> Delay {
        let mut delay = Delay::Clear;
        let mut i = 0usize;
        while let Some(&r) = system.equation(k).reads.get(i) {
            i = i.saturating_add(1);
            if let Some(g) = r.guard
                && self.is_unassigned(g)
                && self.relevant(arena, groups, r.target)
                && matches!(delay, Delay::Clear)
            {
                delay = Delay::Guard(g);
            }
            if components::active(r, &self.classes)
                && let Target::Equation(dest) = r.target
                && !matches!(groups.parent(dest),Some(i) if i==own)
            {
                if !self.pending(dest) {
                    if self.get(dest).is_none() {
                        return Delay::Meaningless;
                    }
                } else if matches!(delay, Delay::Clear) {
                    delay = Delay::Inherited;
                }
            }
        }
        delay
    }

    fn wait_for_guards(
        &mut self,
        arena: &Graph,
        system: &System,
        groups: &super::components::Partition,
        i: usize,
        keys: &[Key],
    ) -> bool {
        // Only a direct, relevant guard is a request to branch. A
        // dependency on a waiting component inherits its delay.
        let delay = self.some_pending(arena, system, groups, i, keys);
        if self.consulted.is_none()
            && let Delay::Guard(g) = delay
        {
            self.consulted = Some(g);
        }
        let waiting = matches!(delay, Delay::Guard(_) | Delay::Inherited);
        for &k in keys {
            if let Some(slot) = self.waiting.get_mut(k.0) {
                *slot = waiting;
            }
        }
        // Once one member has no meaning, the active component has
        // none, whatever its unanswered guards would select. Clear
        // both the cells and any delay inherited from an earlier trial.
        if matches!(delay, Delay::Meaningless) {
            self.reset(keys, None);
            return true;
        }
        waiting
    }

    fn some_pending(
        &self,
        arena: &Graph,
        system: &System,
        groups: &super::components::Partition,
        i: usize,
        keys: &[Key],
    ) -> Delay {
        let mut first = Delay::Clear;
        for &k in keys {
            let delay = self.unknown(arena, system, groups, i, k);
            if matches!(delay, Delay::Meaningless) {
                return delay;
            }
            if matches!(first, Delay::Clear) {
                first = delay;
            }
        }
        first
    }

    pub(super) fn make_final(&mut self, k: Key, a: Option<Answer>) {
        self.set(k, a);
        self.fix(k, Some(matches!(a,Some(fact) if nonempty(fact))));
        if let Some(slot) = self.waiting.get_mut(k.0) {
            *slot = false;
        }
    }

    pub(super) fn classify(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        domain: &Domain,
        meter: &mut Meter,
    ) {
        self.consulted = None;
        self.classifications = self.classifications.saturating_add(1);
        let active = domain.groups(system, &self.classes, false);
        for (i, keys) in active.groups.iter().enumerate() {
            if !meter.spend(keys.len()) {
                return;
            }
            if self.wait_for_guards(arena, system, &active, i, keys) {
                continue;
            }
            let recursive = has_internal(system, keys, &self.classes);
            self.component(arena, scopes, system, keys, recursive, meter);
        }
    }
}

pub(super) fn has_internal(system: &System, keys: &[Key], classes: &[bool]) -> bool {
    if keys.len() != 1 {
        return true;
    }
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    let Some(&k) = keys.get(0) else {
        return false;
    };
    recursive_read(&system.equation(k).reads, k, classes)
}

fn recursive_read(reads: &[super::Read], k: Key, classes: &[bool]) -> bool {
    for &r in reads {
        if components::active(r, classes)
            && matches!(r.target,Target::Equation(target) if target.0==k.0)
        {
            return true;
        }
    }
    false
}
