//! Physical parent positions. Detection deliberately walks a hoisted
//! assignment in its writer's scope, whereas access and caching see the
//! holder as a separate enclosing level.

use super::{Graph, Instance, Scopes};
use crate::graph::Deconstruction;
use crate::scope::Ingress;

struct Level {
    parent: Option<Instance>,
    branch: bool,
}

pub(super) struct Levels {
    links: Vec<Level>,
}

fn parent(scopes: &Scopes, id: Instance) -> Option<Instance> {
    let level = scopes.level(id);
    if let Some(Ingress::Block(node)) = level.ingress
        && let Some(site) = scopes.site(node)
    {
        return Some(site.container);
    }
    level.parent
}

/// How many levels surround one that an earlier operation entered.
fn above(scopes: &Scopes, id: Instance) -> usize {
    let mut count = 0usize;
    let mut at = scopes.level(id).parent;
    while let Some(outer) = at {
        count = count.saturating_add(1);
        at = scopes.level(outer).parent;
    }
    count
}

impl Levels {
    pub(super) fn empty() -> Self {
        Self { links: Vec::new() }
    }

    pub(super) fn new(arena: &Graph, scopes: &Scopes) -> Self {
        let mut links = Vec::new();
        for (i, _) in arena.bodies.iter().enumerate() {
            let id = Instance(i);
            let branch = matches!(scopes.level(id).ingress, Some(Ingress::Arm(..)));
            let outer = if arena.body(id).module.is_some() {
                scopes.level(id).parent
            } else {
                parent(scopes, id)
            };
            links.push(Level {
                parent: outer,
                branch,
            });
        }
        for m in arena.members.iter() {
            if matches!(
                arena.body(m.body).assignment,
                Some(Deconstruction::Holder(_))
            ) && let Some(level) = links.get_mut(m.body.0)
            {
                level.parent = Some(m.owner);
            }
        }
        Self { links }
    }

    /// The greatest number of lexical levels around any place. Only they
    /// own parameters.
    pub(super) fn height(&self, scopes: &Scopes) -> usize {
        let mut depths = Vec::new();
        for _level in self.links.iter() {
            depths.push(0usize);
        }
        if let Some(first) = scopes.first()
            && let Some(outer) = scopes.level(first).parent
            && let Some(slot) = depths.get_mut(outer.0)
        {
            *slot = above(scopes, outer);
        }
        let mut most = 0usize;
        for &id in scopes.order.iter() {
            let mut depth = 1usize;
            if let Some(parent) = scopes.level(id).parent
                && let Some(&above) = depths.get(parent.0)
            {
                depth = above.saturating_add(1);
            }
            if let Some(slot) = depths.get_mut(id.0) {
                *slot = depth;
            }
            if depth > most {
                most = depth;
            }
        }
        most
    }

    pub(super) fn parent(&self, id: Instance) -> Option<Instance> {
        if let Some(level) = self.links.get(id.0) {
            return level.parent;
        }
        None
    }

    /// The branch has its own body scope, then the family binder scope.
    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    pub(super) fn depth(&self, site: Instance, owner: Instance) -> Option<usize> {
        let mut depth = 0usize;
        let mut at = Some(site);
        while let Some(id) = at {
            let Some(level) = self.links.get(id.0) else {
                return None;
            };
            if level.branch {
                depth = depth.saturating_add(1);
            }
            if id.0 == owner.0 {
                return Some(depth);
            }
            depth = depth.saturating_add(1);
            at = level.parent;
        }
        None
    }
}
