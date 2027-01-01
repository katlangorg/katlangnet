//! Collect equations from rewritten expressions. Calls and literal
//! groups share summaries of common argument bundles per lexical site.

use super::paths::selection;
use super::{
    Definition, Facts, Filter, Flow, Graph, Instance, Map, Name, Need, Node, Pending, Resolution,
    Route, Rows, Scopes, Slot, Term,
};
use crate::graph::Deconstruction;
use crate::walk::child;

pub(super) type Work = Pending<(Node, Slot)>;

/// Only an extension can read the stored lexical fallback (Q-17).
/// Intrinsics still visit their receiver and all written arguments.
/// A branch-only member and a failed receiver also preclude a miss.
pub(super) fn reads_fallback(route: Route) -> bool {
    matches!(route, Route::Extension(_))
}

impl Flow {
    fn parameter(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        reader: Slot,
        name: Name,
    ) {
        let mut current = Some(site);
        while let Some(owner) = current {
            if !self.clock.read(1) {
                return;
            }
            if scopes.completed(arena, owner, name).is_some() {
                self.include(reader, Need { name, owner });
                return;
            }
            current = scopes.level(owner).parent;
        }
    }

    pub(super) fn bundle(
        &mut self,
        arena: &Graph,
        site: Instance,
        reader: Slot,
        rows: Rows,
        work: &mut Work,
    ) {
        let items = arena.bundle_items(rows);
        if items.is_empty() {
            return;
        }
        if let Some(&known) = self.bundles.get(site.0, rows.0) {
            if self.joined.insert(known.0, reader.0, ()) {
                self.edge(known, reader);
            }
            return;
        }
        // A list pays for its items before they wait.
        if !self.clock.spend(items.len()) {
            return;
        }
        let from = self.slot(Filter::At(site));
        self.bundles.insert(site.0, rows.0, from);
        self.edge(from, reader);
        for &n in items {
            work.push((n, from));
        }
    }

    pub(super) fn descend(
        &mut self,
        arena: &Graph,
        site: Instance,
        reader: Slot,
        term: Term,
        work: &mut Work,
    ) {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form reads its operands"
        )]
        match term {
            Term::Call(n, rows) | Term::Select(n, rows) => {
                work.push((n, reader));
                self.bundle(arena, site, reader, rows, work);
            }
            Term::List(rows) | Term::Capture(rows) => self.bundle(arena, site, reader, rows, work),
            Term::Block(id) => self.edge(Slot(id.0), reader),
            _ => {
                let mut i = 0usize;
                while let Some((node, _)) = child(arena, term, i)
                    && self.clock.spend(1)
                {
                    work.push((node, reader));
                    i = i.saturating_add(1);
                }
            }
        }
    }

    pub(super) fn expression(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        at: (Instance, Slot),
        n: Node,
    ) {
        let (site, initial) = at;
        let mut work = Work::new();
        work.push((n, initial));
        while let Some(&(node, reader)) = work.pop() {
            if !self.clock.spend(1) {
                return;
            }
            let term = arena.expr(node).term;
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other form reads its operands"
            )]
            match term {
                Term::Parameter(name) => self.parameter(arena, scopes, site, reader, name),
                Term::Read(_) => {
                    let selected = selection(facts, map, node);
                    if let Resolution::Direct(m) = selected {
                        self.read(arena, m, reader);
                    } else {
                        self.opened_name(arena, scopes, site, reader, selected);
                    }
                }
                Term::Dot {
                    receiver,
                    arguments,
                    fallback,
                    ..
                } => {
                    if matches!(map.at(node).route, Route::Declared(_)) {
                        self.path(arena, scopes, facts, map, (site, reader), node);
                    } else {
                        work.push((receiver, reader));
                        if reads_fallback(map.at(node).route) {
                            work.push((fallback, reader));
                        }
                    }
                    if let Some(args) = arguments {
                        self.bundle(arena, site, reader, args, &mut work);
                    }
                }
                _ => self.descend(arena, site, reader, term, &mut work),
            }
        }
    }

    fn body(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        id: Instance,
        root: Option<Instance>,
    ) {
        let body = arena.body(id);
        let reader = Slot(id.0);
        if let Some(crate::scope::Ingress::Member(m)) = scopes.level(id).ingress {
            let recovered = facts.recovered_member(arena, m);
            if recovered.0 != m.0 {
                self.read(arena, recovered, reader);
                // Only the value equation is shared. A receiver or
                // open can still follow this declaration's own target.
                if let Definition::Alias {
                    target,
                    reference: true,
                    ..
                } = body.kind
                {
                    self.reference(arena, scopes, facts, map, id, target);
                }
                return;
            }
        }
        self.opens(arena, scopes, facts, map, id);
        if let Definition::Alias {
            target, reference, ..
        } = body.kind
        {
            self.expression(arena, scopes, facts, map, (id, reader), target);
            if reference {
                self.reference(arena, scopes, facts, map, id, target);
            }
        } else if matches!(body.kind, Definition::Family) {
            for arm in body.arms.iter() {
                self.edge(Slot(arm.body.0), reader);
            }
        } else {
            for &n in arena.bundle_items(body.output) {
                // Each row of the root pays for a slot of its own.
                let row = if matches!(root,Some(r) if r.0==id.0) && self.clock.spend(1) {
                    let slot = self.slot(Filter::At(id));
                    self.row_slots.push(slot);
                    self.edge(slot, reader);
                    slot
                } else {
                    reader
                };
                self.expression(arena, scopes, facts, map, (id, row), n);
            }
        }
    }

    pub(super) fn collect(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        root: Option<Instance>,
    ) {
        for &id in scopes.order.iter() {
            if !self.clock.spend(1) {
                return;
            }
            self.body(arena, scopes, facts, map, id, root);
            for &m in arena.body(id).properties.iter() {
                let holder = arena.property(m).body;
                if matches!(
                    arena.body(holder).assignment,
                    Some(Deconstruction::Holder(_))
                ) {
                    for &n in arena.bundle_items(arena.body(holder).output) {
                        self.expression(arena, scopes, facts, map, (id, Slot(holder.0)), n);
                    }
                }
            }
        }
    }
}
