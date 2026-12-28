//! The incoming host-token check must precede identification, which
//! discards runtime activations. Explicit shared algorithm identities
//! and property slot identities are already prepared by the adapter.
//! No syntax identity needs allocating for this representation.

use super::{Graph, Index, Parent, Violation};
use crate::catalog::{Catalog, Key};

pub(super) fn incoming(g: &Graph, parents: &[Parent]) -> bool {
    let mut invalid = false;
    for &p in parents {
        let level = g.level(p);
        if level.token.is_some() && level.activation.is_some() {
            invalid = true;
        }
    }
    invalid
}

pub(super) fn identify(g: &mut Graph, parents: &[Parent]) {
    for p in parents {
        if let Some(level) = g.levels.get_mut(p.0) {
            level.activation = None;
        }
    }
}

fn description(g: &Graph, p: Parent) -> Key {
    let mut key = Key::new();
    let b = g.body(g.level(p).view);
    // Each declaration slot is a shared property identity. The public
    // adapter never reuses a slot across distinct ownerless levels.
    key.symbols.push(g.items(b.parameters).len());
    for parameter in g.items(b.parameters) {
        if let crate::graph::PatternKind::Bind(binding) = parameter.kind {
            key.symbols.push(binding.name.0);
        }
    }
    key.symbols.push(b.properties.len());
    for property in b.properties.iter() {
        key.symbols.push(property.0);
    }
    let opens = g.bundle_items(b.opens);
    key.symbols.push(opens.len());
    for n in opens {
        key.symbols.push(n.0);
    }
    let mut next = b.parent;
    while let Some(h) = next {
        let level = g.level(h);
        if let Some(token) = level.token {
            key.symbols.push(1);
            key.symbols.push(token);
        } else {
            key.symbols.push(0);
        }
        next = g.body(level.view).parent;
    }
    key
}

fn invalid(g: &Graph, p: Parent) -> bool {
    let level = g.level(p);
    let view = g.body(level.view);
    level.activation.is_some() || !g.bundle_items(view.output).is_empty() || !view.arms.is_empty()
}

pub(super) fn verify(g: &Graph, parents: &[Parent]) -> Option<Violation> {
    let mut held = Index::new();
    let mut descriptions = Catalog::new();
    let mut conflict = None;
    let mut misplaced = false;
    for &p in parents {
        let level = g.level(p);
        if let Some(token) = level.token {
            if invalid(g, p) {
                misplaced = true;
            }
            let (id, _) = descriptions.intern(description(g, p));
            if let Some(&known) = held.get(token, 0) {
                if known != id && conflict.is_none() {
                    conflict = Some(Violation::HostIncoherent(token));
                }
            } else {
                held.insert(token, 0, id);
            }
        }
    }
    if misplaced {
        Some(Violation::HostMisplaced)
    } else {
        conflict
    }
}
