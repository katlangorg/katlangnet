//! A selected clause [joins a published program][law]. What a published
//! body requires is final. It reaches each new reader at once, and no
//! equation of the program is solved again.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use super::settle::required;
use super::{Flow, Graph, Index, Instance, Need, Requirement, Scopes, Slot};
use crate::graph::Deconstruction;

/// What a body requires at each of its places.
pub(super) struct Needs {
    outside: Vec<Need>,
    consult: Vec<Need>,
    crossed: Vec<Need>,
    opened: Vec<Need>,
}

/// The needs that are not among the charged ones.
fn beyond(needs: &[Need], charged: &[Need]) -> Vec<Need> {
    let mut known = Index::new();
    for need in charged {
        known.insert(need.owner.0, need.name.0, ());
    }
    let mut found = Vec::new();
    for &need in needs {
        if known.get(need.owner.0, need.name.0).is_none() {
            found.push(need);
        }
    }
    found
}

impl Flow {
    #[expect(
        clippy::mem_replace_with_default,
        reason = "K2: pinned extraction models mem.replace"
    )]
    fn taken(&mut self, slot: Slot) -> Vec<Need> {
        if let Some(set) = self.sets.get_mut(slot.0) {
            return core::mem::replace(&mut set.needs, Vec::new());
        }
        Vec::new()
    }

    fn keep(&mut self, id: Instance, solved: &mut [Option<Needs>]) {
        let at = self.place(id);
        let needs = Needs {
            outside: self.taken(Slot(id.0)),
            consult: self.taken(at.consult),
            crossed: self.taken(at.crossed),
            opened: self.taken(at.opened),
        };
        if let Some(slot) = solved.get_mut(id.0) {
            *slot = Some(needs);
        }
    }

    /// Keep what the bodies of this operation require, for the clauses
    /// that still wait for a module.
    pub(super) fn save(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        mut solved: Vec<Option<Needs>>,
    ) -> Vec<Option<Needs>> {
        while solved.len() < arena.bodies.len() {
            solved.push(None);
        }
        for &id in scopes.order.iter() {
            self.keep(id, &mut solved);
            for &m in arena.body(id).properties.iter() {
                let body = arena.property(m).body;
                if matches!(arena.body(body).assignment, Some(Deconstruction::Holder(_))) {
                    self.keep(body, &mut solved);
                }
            }
        }
        solved
    }

    fn hand(&mut self, from: Slot, needs: &[Need]) {
        if self.set(from).readers.is_empty() || !self.clock.spend(needs.len()) {
            return;
        }
        for &need in needs {
            self.propagate(from, need);
        }
    }

    pub(super) fn recall(&mut self, solved: &[Option<Needs>]) {
        for (i, saved) in solved.iter().enumerate() {
            if let Some(needs) = saved {
                let at = self.place(Instance(i));
                self.hand(Slot(i), &needs.outside);
                self.hand(at.consult, &needs.consult);
                self.hand(at.crossed, &needs.crossed);
                self.hand(at.opened, &needs.opened);
            }
        }
    }

    /// Classify the declarations of this operation. The others keep what
    /// was published for them.
    pub(super) fn publish(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        mut members: Vec<Vec<Requirement>>,
    ) -> Vec<Vec<Requirement>> {
        while members.len() < arena.members.len() {
            members.push(Vec::new());
        }
        for &id in scopes.order.iter() {
            for &m in arena.body(id).properties.iter() {
                let list = self.member(arena, m);
                if let Some(slot) = members.get_mut(m.0) {
                    *slot = list;
                }
            }
        }
        members
    }

    /// What a loaded clause requires of the levels around its family and
    /// the family was never charged for. The charge was made from the
    /// text of the clause, as if its modules declared nothing.
    pub(super) fn uncharged(
        &mut self,
        arena: &Graph,
        solved: &[Option<Needs>],
        family: Instance,
        body: Instance,
    ) -> Vec<Requirement> {
        let Some(level) = self.levels.parent(family) else {
            return Vec::new();
        };
        let found = match solved.get(family.0) {
            Some(Some(known)) => {
                if !self.clock.read(known.outside.len()) {
                    return Vec::new();
                }
                beyond(&self.set(Slot(body.0)).needs, &known.outside)
            }
            Some(None) | None => beyond(&self.set(Slot(body.0)).needs, &[]),
        };
        required(arena, &self.levels, level, &found)
    }
}
