//! Selection trails. A direct lexical head is free on a path. A name
//! supplied by opens pays for every consulted level and the selected
//! public member. Each transparent crossing is a shared dependency.

use super::{
    Definition, Facts, Flow, Graph, Instance, Map, Member, Node, Resolution, Route, Scopes, Slot,
    Term,
};
use crate::structure::Open;

#[derive(Clone, Copy)]
pub(super) enum Trail {
    Value,
    Through,
    Reference,
    Open,
}

pub(crate) fn selection(facts: &Facts, map: &Map, n: Node) -> Resolution {
    if let Some(raw) = map.source(n) {
        facts.reference(raw).resolution
    } else {
        Resolution::Unused
    }
}

fn open_step(arena: &Graph, scopes: &Scopes, facts: &Facts, map: &Map, n: Node) -> Option<Member> {
    if let Term::Dot {
        receiver, member, ..
    } = arena.expr(n).term
        && let Some(raw) = map.source(receiver)
        && let Open::Provider(id) = facts.reference(raw).open
    {
        return facts.public_member(arena, scopes, id, member);
    }
    None
}

fn step(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    n: Node,
    mode: Trail,
) -> Option<Member> {
    if matches!(mode, Trail::Open) {
        return open_step(arena, scopes, facts, map, n);
    }
    if let Route::Declared(m) = map.at(n).route {
        return Some(m);
    }
    None
}

/// A value crossing follows a chain of bare lexical references.
/// If its terminal repeats a name, charge that name's equation.
/// An open walk always follows the targets it actually selects.
fn repeated_terminal(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    id: Instance,
    target: Node,
) -> bool {
    if let Some(crate::scope::Ingress::Member(m)) = scopes.level(id).ingress
        && facts.recovered_member(arena, m).0 != m.0
    {
        return !matches!(arena.expr(target).term, Term::Read(_))
            || !matches!(selection(facts, map, target), Resolution::Direct(_));
    }
    false
}

impl Flow {
    pub(super) fn opened_name(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        reader: Slot,
        selected: Resolution,
    ) {
        let Resolution::Opened(through, m) = selected else {
            return;
        };
        let mut current = Some(site);
        while let Some(id) = current {
            if !self.clock.read(1) {
                return;
            }
            if !arena.bundle_items(arena.body(id).opens).is_empty() {
                self.edge(self.place(id).consult, reader);
            }
            if id.0 == through.0 {
                break;
            }
            current = scopes.level(id).parent;
        }
        self.read(arena, m, reader);
    }

    pub(super) fn crossing(&mut self, arena: &Graph, id: Instance, reader: Slot, mode: Trail) {
        if matches!(
            arena.body(id).kind,
            Definition::Alias {
                reference: true,
                ..
            }
        ) {
            let view = self.place(id);
            let from = if matches!(mode, Trail::Value | Trail::Through) {
                view.crossed
            } else {
                view.opened
            };
            self.edge(from, reader);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "K2: separate immutable arena indexes from the propagation graph"
    )]
    fn trail(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        site: Instance,
        reader: Slot,
        n: Node,
        mode: Trail,
    ) {
        if matches!(mode, Trail::Through) && repeated_terminal(arena, scopes, facts, map, site, n) {
            self.edge(Slot(site.0), reader);
            return;
        }
        let mut cursor = n;
        let mut cross = !matches!(mode, Trail::Value);
        while let Term::Dot { receiver, .. } = arena.expr(cursor).term {
            if !self.clock.read(1) {
                return;
            }
            if let Some(m) = step(arena, scopes, facts, map, cursor, mode) {
                self.read(arena, m, reader);
                if cross {
                    self.crossing(arena, arena.property(m).body, reader, mode);
                }
            }
            cursor = receiver;
            cross = true;
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "only a name or a block starts a static path"
        )]
        match arena.expr(cursor).term {
            Term::Read(_) => {
                let selected = selection(facts, map, cursor);
                if matches!(mode, Trail::Value | Trail::Through) {
                    self.opened_name(arena, scopes, site, reader, selected);
                }
                if let Some(m) = selected.member()
                    && cross
                {
                    self.crossing(arena, arena.property(m).body, reader, mode);
                }
            }
            Term::Block(id) => self.crossing(arena, id, reader, mode),
            _ => {}
        }
    }

    pub(super) fn path(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        at: (Instance, Slot),
        n: Node,
    ) {
        self.trail(arena, scopes, facts, map, at.0, at.1, n, Trail::Value);
    }

    pub(super) fn reference(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        id: Instance,
        target: Node,
    ) {
        let v = self.place(id);
        // Same path, different site restrictions. A value crossing stops
        // at the reference's enclosing owners. An open is checked where
        // the open is consulted.
        self.trail(
            arena,
            scopes,
            facts,
            map,
            id,
            v.crossed,
            target,
            Trail::Through,
        );
        self.trail(
            arena,
            scopes,
            facts,
            map,
            id,
            v.opened,
            target,
            Trail::Reference,
        );
    }

    pub(super) fn opens(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        id: Instance,
    ) {
        for &n in arena.bundle_items(arena.body(id).opens) {
            let mut head = n;
            while let Term::Dot {
                receiver,
                arguments: None,
                ..
            } = arena.expr(head).term
            {
                head = receiver;
            }
            if !matches!(arena.expr(head).term, Term::Read(_) | Term::Block(_)) {
                self.refused(arena, scopes, facts, id, n);
            } else if let Some(raw) = map.source(head)
                // A failed suffix does not undo checks made while
                // crossing the head or following a public prefix.
                && matches!(facts.published_open(arena, scopes, raw), Open::Provider(_))
            {
                self.trail(
                    arena,
                    scopes,
                    facts,
                    map,
                    id,
                    self.place(id).consult,
                    n,
                    Trail::Open,
                );
                if head.0 != n.0 && matches!(arena.expr(head).term, Term::Read(_)) {
                    self.trail(arena, scopes, facts, map, id, Slot(id.0), n, Trail::Open);
                }
            }
        }
    }
}
