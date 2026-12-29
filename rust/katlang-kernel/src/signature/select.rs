//! Selection owns the published facts. A reader never sees the trial state.

use super::components::{Domain, Partition};
use super::regions::{Local, Region, Regions};
use super::rounds::{self, Reading};
use super::search::Verdict;
use super::{
    Answer, Facts, Graph, Index, Key, Map, Meter, Outcome, Refusal, Scopes, Selection, System,
    Target,
};
use crate::budget::Stop;
use crate::completion::{Completion, Event};

/// A component never classifies this many links together.
const LINKS: usize = 62;

fn append(out: &mut Vec<Key>, keys: &[Key]) {
    for &k in keys {
        out.push(k);
    }
}

fn copy(keys: &[Key]) -> Vec<Key> {
    let mut out = Vec::new();
    append(&mut out, keys);
    out
}

/// The members of the first components in a list.
fn union(groups: &Partition, parts: &[usize], until: usize) -> Vec<Key> {
    let mut out = Vec::new();
    for (i, &part) in parts.iter().enumerate() {
        if i < until
            && let Some(keys) = groups.groups.get(part)
        {
            append(&mut out, keys);
        }
    }
    out
}

/// A blocked reader needs no choice of its own only if every
/// dependency is strictly below it and no guard controls a read.
#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
fn passive(system: &System, keys: &[Key]) -> bool {
    if keys.len() != 1 {
        return false;
    }
    let Some(&k) = keys.get(0) else {
        return false;
    };
    let equation = system.equation(k);
    if equation.link {
        return false;
    }
    let mut i = 0usize;
    while let Some(&r) = equation.reads.get(i) {
        i = i.saturating_add(1);
        if r.guard.is_some() || matches!(r.target, Target::Equation(next) if next.0 == k.0) {
            return false;
        }
    }
    true
}

impl Domain {
    /// A choice can influence support through a guard's own answer
    /// or through a component that can fail to settle. Include every
    /// possible dependency of these equations. The remaining readers
    /// form an acyclic graph over total external inputs. Their answers
    /// are needed for publication, but cannot reject a reading.
    fn influential(
        &self,
        arena: &Graph,
        system: &System,
        state: &Reading,
        groups: &Partition,
    ) -> Index<()> {
        let mut live = Index::new();
        for &k in self.keys.iter() {
            for &r in system.equation(k).reads.iter() {
                if let Some(g) = r.guard
                    && state.relevant(arena, groups, r.target)
                {
                    live.insert(g.0, 0, ());
                }
                if let Target::Equation(dest) = r.target
                    && groups.parent(dest).is_none()
                    && (state.pending(dest) || state.get(dest).is_none())
                {
                    live.insert(k.0, 0, ());
                }
            }
        }
        let mut end = groups.groups.len();
        while end != 0 {
            end = end.saturating_sub(1);
            let Some(keys) = groups.groups.get(end) else {
                unreachable!("invariant: one list per component")
            };
            let cyclic = rounds::has_internal(system, keys, &state.classes);
            for &k in keys.iter() {
                if cyclic || live.get(k.0, 0).is_some() {
                    live.insert(k.0, 0, ());
                    for &r in system.equation(k).reads.iter() {
                        if let Target::Equation(dest) = r.target
                            && super::components::active(r, &state.classes)
                        {
                            live.insert(dest.0, 0, ());
                        }
                    }
                }
            }
        }
        live
    }

    /// Keep every equation and apply the link limit to the whole
    /// component. A guard for a fixed zero-supply read has no effect.
    /// After those guards are set aside, omit a choice only if all
    /// its effects are confined to acyclic readers outside the cone.
    /// Every retained choice and every omitted guard's answer then
    /// depend only on retained choices. A supported row extends
    /// uniquely. Removing only omitted open links cannot refute it.
    /// Removing any other links tests the same support without them.
    fn search(
        mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        state: &mut Reading,
        meter: &mut Meter,
    ) -> Verdict {
        let mut replay = false;
        if !self.links.is_empty() {
            // Fixed guards outside the domain keep their actual
            // values. Include every possible edge inside the domain.
            for &k in self.links.iter() {
                state.fix(k, Some(true));
            }
            let groups = self.groups(system, &state.classes, false);
            let live = self.influential(arena, system, state, &groups);
            let mut observed = Index::new();
            for &k in self.keys.iter() {
                for read in system.equation(k).reads.iter() {
                    if let Some(guard) = read.guard
                        && state.relevant(arena, &groups, read.target)
                    {
                        if live.get(k.0, 0).is_some() {
                            observed.insert(guard.0, 0, ());
                        } else {
                            observed.insert(guard.0, 1, ());
                        }
                    }
                }
            }
            let mut needed = Vec::new();
            for &k in self.links.iter() {
                if observed.get(k.0, 0).is_some() {
                    needed.push(k);
                } else {
                    state.fix(k, Some(false));
                    replay = replay || observed.get(k.0, 1).is_some();
                }
            }
            self.links = needed;
        }
        let mut verdict = self.solve(arena, scopes, system, state, meter);
        if replay && meter.failure.is_none() && !verdict.chosen.is_empty() {
            // Recompute the downstream readers with the actual
            // classification. Inert guards still cannot alter a cell.
            for (i, &k) in self.keys.iter().enumerate() {
                if let Some(&answer) = verdict.chosen.get(i) {
                    state.make_final(k, answer);
                }
            }
            state.classify(arena, scopes, system, &self, meter);
            verdict.chosen = state.snapshot(&self.keys);
        }
        verdict
    }
}

impl Selection {
    fn choose(&mut self, state: &mut Reading, k: Key, answer: Option<Answer>) {
        state.make_final(k, answer);
        if let Some(slot) = self.answers.get_mut(k.0) {
            *slot = answer;
        }
    }

    fn publish(&mut self, state: &mut Reading, keys: &[Key], values: &[Option<Answer>]) {
        for (i, &k) in keys.iter().enumerate() {
            if let Some(&answer) = values.get(i) {
                self.choose(state, k, answer);
            }
        }
    }

    fn record_local(&mut self, state: &mut Reading, keys: &[Key]) {
        for &k in keys {
            let value = state.get(k);
            self.choose(state, k, value);
        }
    }

    fn local(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        state: &mut Reading,
        keys: &[Key],
        meter: &mut Meter,
    ) -> Local {
        let domain = Domain::of(&self.system, keys);
        let links = domain.links.len();
        if links >= LINKS {
            meter.stop(Stop::Alternatives(links));
            return Local::Blocked(false);
        }
        if links == 0 {
            if keys.len() == 1 {
                let recursive = rounds::has_internal(&self.system, keys, &state.classes);
                state.component(arena, scopes, &self.system, keys, recursive, meter);
            } else {
                state.classify(arena, scopes, &self.system, &domain, meter);
            }
            for &k in keys {
                if state.get(k).is_none() {
                    return Local::Refused(Outcome::NonSettling, false);
                }
            }
            self.record_local(state, keys);
            return Local::Selected(false);
        }
        let verdict = domain.search(arena, scopes, &self.system, state, meter);
        if let Some(failure) = verdict.failure {
            return Local::Refused(failure, !verdict.chosen.is_empty());
        }
        self.publish(state, keys, &verdict.chosen);
        Local::Selected(verdict.others)
    }

    fn decline(&mut self, keys: &[Key], links: &[Key], outcome: Outcome) {
        self.refusals.push(Refusal {
            equations: copy(keys),
            links: copy(links),
            outcome,
        });
    }

    fn refuse_separately(&mut self, groups: &Partition, region: &Region) {
        for &(i, outcome) in region.rejected.iter() {
            if let Some(keys) = groups.groups.get(i) {
                if matches!(outcome, Outcome::NonSettling) {
                    self.decline(keys, &[], outcome);
                } else {
                    let domain = Domain::of(&self.system, keys);
                    self.decline(keys, &domain.links, outcome);
                }
            }
        }
    }

    /// The first component with too many links, and their number.
    fn crowded(&self, groups: &Partition, parts: &[usize]) -> Option<(usize, usize)> {
        for (i, &part) in parts.iter().enumerate() {
            if let Some(keys) = groups.groups.get(part) {
                let links = Domain::of(&self.system, keys).links.len();
                if links >= LINKS {
                    return Some((i, links));
                }
            }
        }
        None
    }

    /// Classify some components together. Every other component keeps its
    /// selected reading. A component with too many links is met only if
    /// the components before it leave any reading at all.
    fn region(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        state: &mut Reading,
        groups: &Partition,
        parts: &[usize],
        meter: &mut Meter,
    ) -> Verdict {
        let Some((end, links)) = self.crowded(groups, parts) else {
            let domain = Domain::of(&self.system, &union(groups, parts, parts.len()));
            return domain.search(arena, scopes, &self.system, state, meter);
        };
        let below = Domain::of(&self.system, &union(groups, parts, end));
        let verdict = below.search(arena, scopes, &self.system, state, meter);
        if !matches!(verdict.failure, Some(Outcome::Contradiction)) {
            meter.stop(Stop::Alternatives(links));
        }
        verdict
    }

    /// A region first keeps what its lower components selected. Only the
    /// reason of a refusal can depend on their other readings.
    fn joint(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        state: &mut Reading,
        groups: &Partition,
        region: &Region,
        meter: &mut Meter,
    ) {
        let whole = Domain::of(&self.system, &region.keys);
        if whole.links.is_empty() {
            self.refuse_separately(groups, region);
            return;
        }
        let first = if let Some(reason) = region.independent() {
            Verdict {
                failure: Some(reason),
                chosen: Vec::new(),
                others: false,
            }
        } else {
            self.region(arena, scopes, state, groups, &region.open, meter)
        };
        if meter.failure.is_some() {
            return;
        }
        let mut failure = first.failure;
        if region.flexible && matches!(failure, Some(Outcome::NonSettling | Outcome::Contradiction))
        {
            let second = self.region(arena, scopes, state, groups, &region.cone, meter);
            if meter.failure.is_some() {
                return;
            }
            if second.failure.is_some() {
                failure = second.failure;
            }
        }
        match failure {
            None => {
                let keys = union(groups, &region.open, region.open.len());
                self.publish(state, &keys, &first.chosen);
            }
            Some(Outcome::NonSettling) => self.refuse_separately(groups, region),
            Some(reason) => self.decline(&region.report, &whole.links, reason),
        }
    }

    fn unit(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        state: &mut Reading,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        let domain = Domain::of(&self.system, keys);
        let groups = domain.groups(&self.system, &[], true);
        let mut regions = Regions::new(&groups, &self.system);
        let mut i = 0usize;
        while meter.failure.is_none()
            && let Some(keys) = groups.groups.get(i)
        {
            if meter.spend(keys.len()) {
                if regions.blocked(i) {
                    regions.mark(i, Local::Blocked(passive(&self.system, keys)));
                } else {
                    let result = self.local(arena, scopes, state, keys, meter);
                    regions.mark(i, result);
                }
            }
            i = i.saturating_add(1);
        }
        if meter.failure.is_none() {
            regions.collect(&groups, keys);
        }
        for region in regions.entries.iter() {
            if meter.failure.is_none() && meter.spend(region.keys.len()) {
                self.joint(arena, scopes, state, &groups, region, meter);
            }
        }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn import(&self, scopes: &Scopes, region: usize, mut read: super::Read) -> Option<super::Read> {
        if let super::Target::Equation(target) = read.target
            && !self.selects(scopes, target, region)
        {
            let Some(answer) = self.answer(target) else {
                return None;
            };
            read.target = super::Target::External(answer.patterns);
        }
        if let Some(guard) = read.guard
            && !self.selects(scopes, guard, region)
        {
            if !self.value(super::Role::Guarded(guard)) {
                return None;
            }
            read.guard = None;
        }
        Some(read)
    }

    fn boundaries(&mut self, scopes: &Scopes, keys: &[Key], region: usize) {
        for &k in keys {
            let mut reads = Vec::new();
            for &r in self.system.equation(k).reads.iter() {
                if let Some(fixed) = self.import(scopes, region, r) {
                    reads.push(fixed);
                }
            }
            self.system.edit(k).reads = reads;
        }
    }

    // The eager unit comes first. Discovery assigns stable region IDs,
    // but the rewrite reaches output rows before assignment right sides,
    // and dot arguments before the receiver. Use that very same walk.
    fn order(&self, arena: &Graph, scopes: &Scopes, map: &Map) -> Vec<usize> {
        let mut order = Vec::new();
        order.push(0);
        if !scopes.regions.is_empty() {
            let mut walk = Completion::new(scopes);
            while let Some(event) = walk.next(arena, scopes, map) {
                if let Event::Enter(at) = event
                    && let Some(region) = scopes.starts_region(at.body)
                {
                    order.push(region);
                }
            }
        }
        order
    }

    /// A failed unit has no selected answer, even for an equation that
    /// settled before the operation reached the bound. Refusal records
    /// outside a committed range likewise have no diagnostic effect.
    fn discard_answers(&mut self, keys: &[Key]) {
        for &k in keys {
            if let Some(slot) = self.answers.get_mut(k.0) {
                *slot = None;
            }
        }
    }

    fn record_turn(&mut self, i: usize, turn: usize, first: usize, failure: Option<Stop>) -> bool {
        if let Some(reason) = failure {
            if i != 0 && !matches!(reason, Stop::Cancelled) {
                self.interrupted = Some(i);
            }
            return false;
        }
        if let Some(slot) = self.ranges.get_mut(i) {
            *slot = Some((turn, first, self.refusals.len()));
        }
        !self.refused(0)
    }

    /// Each unit reads only what the units before it selected. If the
    /// program itself was refused, its loading clauses select nothing.
    pub(super) fn select(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        meter: &mut Meter,
    ) {
        let known = self.system.earlier;
        let fresh = self.system.equations.len().saturating_sub(known);
        if !meter.allocate(crate::budget::scale(fresh, 8)) {
            return;
        }
        let mut state = Reading::new(&self.system);
        for _ in self.system.units.iter() {
            self.ranges.push(None);
        }
        let order = self.order(arena, scopes, map);
        let mut turn = 0usize;
        while let Some(&i) = order.get(turn) {
            let Some(set) = self.system.units.get(i) else {
                unreachable!("invariant: one signature unit per region")
            };
            let keys = copy(set);
            let first = self.refusals.len();
            self.survey(arena, scopes, facts, map, &keys, meter);
            if i != 0 || known != 0 {
                self.boundaries(scopes, &keys, i);
            }
            self.unit(arena, scopes, &mut state, &keys, meter);
            if !self.record_turn(i, turn, first, meter.failure) {
                if meter.failure.is_some() {
                    self.discard_answers(&keys);
                }
                break;
            }
            turn = turn.saturating_add(1);
        }
        self.rounds = state.rounds;
        self.classifications = state.classifications;
    }
}
