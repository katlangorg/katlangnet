//! One exact dictionary for the written body, provisional views and
//! materialized bodies, independent of selection order. The keys are
//! constructed by admission's comparison including nested block wiring.
//! An elaborated body is compared with the body it was made from. For a
//! selected clause that is the loaded copy, not the view without modules.

use super::{Access, Graph, Index, Instance, Part, order, written::Shapes};
use crate::exposure::{Exposure, Requirement};
use crate::graph::{Identity, Name};
use crate::host;
use crate::scope::Scopes;

pub(crate) struct History {
    exact: Shapes,
    /// The form of each body before the current operation changed it.
    original: Index<usize>,
    /// The identity of each changed form of a written declaration.
    variations: Index<Identity>,
    unloaded: Index<()>,
}

fn captured(needs: &[Requirement]) -> Access {
    let mut owners = Vec::new();
    for &need in needs {
        owners.push(host::Requirement {
            name: need.name,
            depth: Some(need.depth),
        });
    }
    Access::Captured {
        names: Vec::new(),
        owners: Some(owners),
    }
}

/// What a reader of each declaration needs. That belongs to the written
/// form of the body that declares it. The view of a waiting clause leaves
/// its declarations open.
pub(crate) fn classified(g: &Graph, scopes: &Scopes, published: &Exposure) -> Vec<Access> {
    let mut found = Vec::new();
    for _ in g.members.iter() {
        found.push(Access::Exported);
    }
    for &id in scopes.order.iter() {
        for &m in g.body(id).properties.iter() {
            if let Some(needs) = published.requirements(m)
                && !needs.is_empty()
                && let Some(slot) = found.get_mut(m.0)
            {
                *slot = captured(needs);
            }
        }
    }
    found
}

impl History {
    pub(crate) fn new() -> Self {
        Self {
            exact: Shapes::new(),
            original: Index::new(),
            variations: Index::new(),
            unloaded: Index::new(),
        }
    }

    pub(crate) fn retain(&mut self, g: &Graph, scopes: &Scopes, directive: Name) {
        if scopes.regions.is_empty() {
            return;
        }
        let Some(id) = scopes.first() else {
            return;
        };
        let (eligible, unloaded) = scopes.provisional(g, directive);
        self.unloaded = unloaded;
        self.original = Index::new();
        let cursor = order::traverse(g, Part::Body(id), true);
        self.exact.restart();
        for &part in cursor.after.iter() {
            self.exact.visit(g, &[], part);
            if let Part::Body(body) = part
                && eligible.get(body.0, 0).is_some()
            {
                let form = self.exact.form(g, body);
                self.original.insert(body.0, 0, form);
            }
        }
    }

    fn register(&mut self, g: &mut Graph, id: Instance) {
        let written = g.body(id).written;
        let Some(&original) = self.original.get(id.0, 0) else {
            return;
        };
        if g.body(id).pending {
            return;
        }
        let form = self.exact.form(g, id);
        if original == form && self.unloaded.get(id.0, 0).is_none() {
            return;
        }
        let identity = if let Some(&prior) = self.variations.get(written.0, form) {
            prior
        } else {
            let fresh = g.fresh();
            self.variations.insert(written.0, form, fresh);
            fresh
        };
        g.edit(id).identity = identity;
    }

    pub(crate) fn identify(&mut self, g: &mut Graph, scopes: &Scopes, access: &[Access]) {
        if self.original.len() == 0 {
            return;
        }
        let Some(root) = scopes.first() else {
            return;
        };
        let cursor = order::traverse(g, Part::Body(root), true);
        self.exact.restart();
        for &part in cursor.after.iter() {
            self.exact.visit(g, access, part);
            if let Part::Body(id) = part {
                self.register(g, id);
            }
        }
    }
}
