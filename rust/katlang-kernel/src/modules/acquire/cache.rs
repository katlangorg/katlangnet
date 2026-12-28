//! The closure is a set of successful, canonical admissions. A diamond
//! contributes its shared descendant once to the weight of the top view.
//! Direct imports remain a separate relation for cycle detection. A
//! refused import inside a module leaves its view in the program for
//! further reports, but no later import can reuse that view.

use super::{Graph, Issue, Loader, Modules, Reports, Request, Splice, Term, Unit};
use crate::scope::Index;

fn extend(state: &Modules, from: Unit, items: &mut Vec<Unit>, seen: &mut Index<()>) {
    if let Some(record) = state.source(from) {
        for &u in record.closure.iter() {
            if seen.insert(u.0, 0, ()) {
                items.push(u);
            }
        }
    }
}

fn resolved(state: &Modules, unit: Unit) -> (Vec<Unit>, usize) {
    let mut list = Vec::new();
    let mut seen = Index::new();
    seen.insert(unit.0, 0, ());
    list.push(unit);
    if let Some(record) = state.source(unit) {
        for &from in record.imports.iter() {
            extend(state, from, &mut list, &mut seen);
        }
    }
    let weight = closure_length(state, &list);
    (list, weight)
}

fn closure_length(state: &Modules, list: &[Unit]) -> usize {
    let mut weight = 0usize;
    for &u in list {
        if let Some(s) = state.source(u) {
            weight = weight.saturating_add(s.text.len());
        }
    }
    weight
}

impl Loader {
    pub(super) fn charge(
        &mut self,
        notices: &mut Reports,
        r: Request,
        length: usize,
        cached: bool,
    ) -> bool {
        let total = self.state.aggregate.saturating_add(length);
        if total > self.limits.aggregate {
            self.refuse(
                notices,
                r.site,
                Issue::Aggregate(r.target.url, length, total, self.limits.aggregate, cached),
            );
            false
        } else {
            self.state.aggregate = total;
            true
        }
    }

    fn splice(&mut self, arena: &mut Graph, r: Request, unit: Unit, cached: bool) {
        let Some(s) = self.state.source(unit) else {
            unreachable!("invariant: imported source")
        };
        let Some(id) = s.root else {
            unreachable!("invariant: committed module")
        };
        let written = r.literal.node;
        if let Some(m) = r.literal.holder {
            if let Some(property) = arena.members.get_mut(m.0) {
                property.body = id;
            }
        } else if let Some(e) = arena.nodes.get_mut(written.0) {
            e.term = Term::Block(id);
        }
        self.state.splices.push(Splice {
            written,
            unit,
            owner: r.context.owner,
            cached,
        });
    }

    fn import(&mut self, owner: Unit, unit: Unit) {
        if let Some(parent) = self.state.edit(owner) {
            parent.imports.push(unit);
        }
    }

    pub(super) fn hit(&mut self, arena: &mut Graph, notices: &mut Reports, r: Request, unit: Unit) {
        let Some(s) = self.state.source(unit) else {
            unreachable!("invariant: cached module")
        };
        let weight = s.weight;
        if self.charge(notices, r, weight, true) {
            self.splice(arena, r, unit, true);
            self.import(r.context.owner, unit);
        }
    }

    pub(super) fn finish(
        &mut self,
        arena: &mut Graph,
        notices: &Reports,
        r: Request,
        unit: Unit,
        prior: usize,
    ) {
        if let Some(active) = self.active.get_mut(r.target.index) {
            *active = false;
        }
        self.splice(arena, r, unit, false);
        if notices.errors != prior {
            return;
        }
        let (closure, weight) = resolved(&self.state, unit);
        if let Some(entry) = self.state.edit(unit) {
            entry.closure = closure;
            entry.weight = weight;
            entry.completed = true;
        }
        if let Some(cache) = self.cached.get_mut(r.target.index) {
            *cache = Some(unit);
        }
        self.import(r.context.owner, unit);
    }
}
