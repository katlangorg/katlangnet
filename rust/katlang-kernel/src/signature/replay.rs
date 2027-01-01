//! The selected classification fixes what every body binds. Compose it
//! once more over exact lists, in [dependency order][law]. A recursive
//! group repeats its rounds and then takes the origins of its final
//! providers. A list that changes here still binds what was selected.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#recursive-parameter-inference-x-04-plain-a-agree-r1-origins-owner-direction-2026-11-05

#![warn(clippy::arithmetic_side_effects)]

use super::components::{self, Domain};
use super::lists::{Lift, Lists};
use super::origins::{Component, Directory};
use super::{
    Answer, Cycle, Graph, Index, Key, Meter, Patterns, Read, Scopes, Selection, System, Target,
    rounds, shapes,
};
use crate::budget::Stop;
use crate::overlay::Map;

struct Replay {
    classes: Vec<bool>,
    cells: Vec<Answer>,
    lists: Lists,
    first: Directory,
    cycles: Vec<Cycle>,
}

impl Replay {
    fn cell(&self, k: Key) -> Answer {
        let Some(&answer) = self.cells.get(k.0) else {
            unreachable!("invariant: one selected answer per equation")
        };
        answer
    }

    fn set(&mut self, k: Key, answer: Answer) {
        if let Some(slot) = self.cells.get_mut(k.0) {
            *slot = answer;
        }
    }

    fn list(&mut self, arena: &mut Graph, map: &Map, system: &System, read: Read) -> Patterns {
        if let Some(k) = system.key(read.identity) {
            return self.cell(k).patterns;
        }
        match read.target {
            Target::External(ps) => self.lists.view(arena, map, read, ps),
            Target::Equation(k) => self.cell(k).patterns,
        }
    }

    /// The callees that the body lifts, each once and in written order.
    fn lifts(
        &mut self,
        arena: &mut Graph,
        map: &Map,
        system: &System,
        k: Key,
        meter: &mut Meter,
    ) -> Vec<Lift> {
        let mut out = Vec::new();
        let mut seen = Index::new();
        for (i, &read) in system.equation(k).reads.iter().enumerate() {
            if components::active(read, &self.classes) && seen.insert(read.identity.0, 0, ()) {
                let list = self.list(arena, map, system, read);
                if meter.read(arena.items(list).len().saturating_add(1))
                    && shapes::requires(arena, list)
                {
                    out.push(Lift {
                        read: i,
                        callee: read.identity,
                        list,
                    });
                }
            }
        }
        out
    }

    fn step(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        map: &Map,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) -> Vec<Answer> {
        let mut next = Vec::new();
        for &k in keys {
            let eq = system.equation(k);
            if meter.spend(eq.reads.len().saturating_add(1)) {
                let count = arena.patterns.len();
                let lifts = self.lifts(arena, map, system, k, meter);
                next.push(self.lists.complete(arena, scopes, eq, &lifts, meter));
                // Every list of this step counts, also one inside another.
                meter.allocate(arena.patterns.len().saturating_sub(count));
            }
        }
        next
    }

    /// Store one round. Whether every member kept its shape.
    fn store(&mut self, arena: &Graph, keys: &[Key], next: &[Answer]) -> bool {
        let mut settled = true;
        for (i, &k) in keys.iter().enumerate() {
            if let Some(&answer) = next.get(i) {
                if !shapes::same(arena, self.cell(k), answer) {
                    settled = false;
                }
                self.set(k, answer);
            }
        }
        settled
    }

    fn lifting(&self, keys: &[Key]) -> bool {
        let mut found = false;
        for &k in keys {
            if self.cell(k).requires {
                found = true;
            }
        }
        found
    }

    fn settle(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        map: &Map,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        let mut settled = false;
        while !settled && meter.failure.is_none() {
            let next = self.step(arena, scopes, map, system, keys, meter);
            if meter.failure.is_none() {
                settled = self.store(arena, keys, &next);
            }
        }
    }

    /// One dependency group. A recursive group starts from closed
    /// members, and goes on only if one of them requires an argument.
    fn group(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        map: &Map,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        let closed = shapes::answer(arena, Patterns(0));
        for &k in keys {
            self.set(k, closed);
        }
        let gate = self.step(arena, scopes, map, system, keys, meter);
        self.store(arena, keys, &gate);
        if rounds::has_internal(system, keys, &self.classes) && self.lifting(keys) {
            self.settle(arena, scopes, map, system, keys, meter);
            if meter.failure.is_none() {
                self.seal(arena, map, system, keys, meter);
            }
        }
    }

    fn unit(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        map: &Map,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        let domain = Domain::of(system, keys);
        let partition = domain.groups(system, &self.classes, false);
        for members in partition.groups.iter() {
            if meter.spend(members.len()) {
                self.group(arena, scopes, map, system, members, meter);
            }
        }
    }

    /// The settled rounds fix the shapes of a recursive group. Its
    /// records follow the final providers, whichever round made them.
    fn seal(
        &mut self,
        arena: &mut Graph,
        map: &Map,
        system: &System,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        let mut work = Component::new();
        for &k in keys {
            let lifts = self.lifts(arena, map, system, k, meter);
            let answer = self.cell(k);
            let own = system.equation(k).own;
            work.add(arena, &mut self.first, (k, own, answer), lifts, meter);
        }
        if work.is_empty() || meter.failure.is_some() {
            return;
        }
        work.link(arena, &self.first, system, meter);
        work.derive(&mut self.cycles, meter);
        if meter.failure.is_none() {
            let changes = work.changes(arena, keys);
            for (i, &k) in keys.iter().enumerate() {
                if let Some(change) = changes.get(i)
                    && change.len() != 0
                {
                    let mut answer = self.cell(k);
                    let list = super::origins::replaced(arena, answer.patterns, change, meter);
                    answer.patterns = self.lists.flat(arena, list);
                    self.set(k, answer);
                }
            }
        }
    }

    /// The first equation whose exact list has another shape than the
    /// selected one.
    fn differing(&self, arena: &Graph, selection: &Selection) -> Option<usize> {
        for (i, &answer) in self.cells.iter().enumerate() {
            if let Some(&Some(selected)) = selection.answers.get(i)
                && !shapes::same(arena, selected, answer)
            {
                return Some(i);
            }
        }
        None
    }

    /// Every exact list must have the shape that was selected. One that
    /// differs stops the operation, and then no answer changes.
    fn publish(&self, arena: &Graph, selection: &mut Selection, meter: &mut Meter) {
        if let Some(i) = self.differing(arena, selection) {
            meter.stop(Stop::Unconfirmed(i));
            return;
        }
        for (i, &answer) in self.cells.iter().enumerate() {
            if answer.lifted
                && let Some(slot) = selection.answers.get_mut(i)
                && slot.is_some()
            {
                *slot = Some(answer);
            }
        }
    }
}

/// Give every selected list its identity. Whether any list is lifted.
pub(super) fn resolve(
    arena: &mut Graph,
    scopes: &Scopes,
    map: &Map,
    selection: &mut Selection,
    meter: &mut Meter,
) -> bool {
    let mut classes = Vec::new();
    let mut cells = Vec::new();
    let mut lifted = false;
    // Only a refused unit leaves an equation without an answer.
    let absent = shapes::answer(arena, Patterns(0));
    for (i, entry) in selection.answers.iter().enumerate() {
        let answer = match *entry {
            Some(selected) => selected,
            None => absent,
        };
        if answer.lifted && i >= selection.system.earlier {
            lifted = true;
        }
        classes.push(rounds::nonempty(answer));
        cells.push(answer);
    }
    if !lifted {
        return false;
    }
    // A record of a cycle and the form of a list keep their numbers for
    // the operations that follow.
    #[expect(
        clippy::mem_replace_with_default,
        reason = "K2: pinned extraction models mem.replace"
    )]
    let mut replay = Replay {
        classes,
        cells,
        lists: Lists::new(core::mem::replace(&mut selection.forms, Index::new())),
        first: Directory::new(),
        cycles: core::mem::replace(&mut selection.cycles, Vec::new()),
    };
    for (unit, keys) in selection.system.units.iter().enumerate() {
        if !selection.refused(unit) {
            replay.unit(arena, scopes, map, &selection.system, keys, meter);
        }
    }
    if meter.failure.is_none() {
        replay.publish(arena, selection, meter);
    }
    selection.cycles = replay.cycles;
    selection.forms = replay.lists.forms;
    true
}
