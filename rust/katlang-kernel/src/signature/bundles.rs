//! One argument list can serve every open body that forwards the same
//! names in the same [kinds][law]. The first body to complete such a
//! call gives the list its form. The arguments of a lifted tail are a
//! list of their own only if the completing body lifts the same tail.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#formula-lifting-is-by-binding-name-september-2026

use super::{Form, Graph, Index, Instance, Meter, Name, Patterns, Scopes, Selection};
use crate::catalog::{Key, Table};
use crate::completion::{Completion, Event};
use crate::graph::{Mode, PatternKind};
use crate::overlay::Map;
use crate::scope::{Chain, Declaration, pair};
use crate::walk::PatternWalk;

fn mode(arena: &Graph, ps: Patterns, name: Name) -> Option<Mode> {
    let mut found = None;
    let mut cursor = PatternWalk::start(ps);
    while let Some(p) = cursor.next(arena) {
        if let PatternKind::Bind(b) = p.kind
            && b.name.0 == name.0
            && found.is_none()
        {
            found = Some(b.mode);
        }
    }
    found
}

/// Whether the body binds this collecting name to one ordinary value.
fn ordinary(arena: &Graph, scopes: &Scopes, own: Patterns, owner: Instance, name: Name) -> bool {
    if let Some(kind) = mode(arena, own, name) {
        return !matches!(kind, Mode::Collecting);
    }
    matches!(
        scopes.select(owner, name, Chain::Lexical),
        Some(Declaration::Parameter(_, b)) if !matches!(b.capture.mode, Mode::Collecting)
    )
}

impl Selection {
    /// The form of a list that adds a head of its own to a shared list.
    pub(crate) fn composed(&self, list: Patterns) -> Option<Form> {
        if let Some(&form) = self.forms.get(list.0, 0)
            && form.head != 0
        {
            return Some(form);
        }
        None
    }

    /// Whether the call keeps the arguments of the shared list apart.
    pub(crate) fn divided(&self, key: &Key) -> bool {
        matches!(self.bundles.get(key), Some(true))
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn form(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        owner: Instance,
        list: Patterns,
    ) -> Option<(Key, bool)> {
        let Some(k) = self.system.key(owner) else {
            return None;
        };
        let Some(plan) = self.plans.get(k.0) else {
            return None;
        };
        let Some(t) = self.composed(list) else {
            return None;
        };
        let mut key = pair(0, list.0);
        let mut seen = Index::new();
        let mut cursor = PatternWalk::start(list);
        while let Some(p) = cursor.next(arena) {
            if let PatternKind::Bind(b) = p.kind
                && matches!(b.mode, Mode::Collecting)
                && ordinary(arena, scopes, plan.parameters, owner, b.name)
                && seen.insert(b.name.0, 0, ())
            {
                key.symbols.push(b.name.0);
            }
        }
        let divided = matches!(self.forms.get(plan.parameters.0, 0),
            Some(own) if own.shared.0 == t.shared.0);
        Some((key, divided))
    }

    pub(super) fn arrange(&mut self, arena: &Graph, scopes: &Scopes, map: &Map, meter: &mut Meter) {
        let mut table = Table::new();
        let mut seen = Index::new();
        let mut walk = Completion::new(scopes);
        while let Some(event) = walk.next(arena, scopes, map) {
            if meter.read(1)
                && let Event::Visit(owner, n) = event
                && !self.refused(scopes.level(owner).region)
                && let Some(d) = self.system.usage(n).demand
                && seen.insert(owner.0, d.patterns.0, ())
                && let Some((key, divided)) = self.form(arena, scopes, owner, d.patterns)
            {
                table.insert(key, divided);
            }
        }
        self.bundles = table;
    }
}
