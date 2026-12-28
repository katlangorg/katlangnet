//! A clause that imports a module on demand passes [enclosing parameters
//! only explicitly][law] to what the module provides. The comparison of
//! requirements refuses the clause. A report then names the first call
//! that would pass the parameter.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use super::{Graph, Index, Phase, Reason, Reports, Scopes, Site};
use crate::exposure::Requirement;
use crate::graph::{Instance, Name, Node, Rows, Term};
use crate::rewrite::{Application, Rewrites};
use crate::walk::{Pending, child};

#[derive(Clone, Copy)]
pub struct Forwarded {
    pub name: Name,
    /// The call that passes the parameter, by its place among the rewrites.
    pub call: Option<usize>,
}

/// A generated call, and where the text of its callee starts.
#[derive(Clone, Copy)]
struct Candidate {
    call: usize,
    start: Option<usize>,
}

/// Whether a call comes first in the text. A path starts where its
/// receiver does. The call of the whole path was generated last.
fn precedes(next: Candidate, known: Candidate) -> bool {
    let Some(start) = next.start else {
        return false;
    };
    let Some(other) = known.start else {
        return true;
    };
    if start == other {
        return next.call > known.call;
    }
    start < other
}

#[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
fn candidate(arena: &Graph, call: usize, app: Application) -> Candidate {
    let start = if let Some(site) = arena.expr(app.demand.reference).site {
        Some(site.span.start.0)
    } else {
        None
    };
    Candidate { call, start }
}

/// The calls that share one bundle of arguments in one body.
#[derive(Clone, Copy)]
struct Group {
    owner: Instance,
    arguments: Rows,
    first: Candidate,
}

fn groups(arena: &Graph, scopes: &Scopes, changes: &Rewrites) -> Vec<Group> {
    let mut known: Index<usize> = Index::new();
    let mut found: Vec<Group> = Vec::new();
    for (i, &app) in changes.applications.iter().enumerate() {
        if scopes.level(app.owner).region == 0 {
            let next = candidate(arena, i, app);
            if let Some(&at) = known.get(app.owner.0, app.arguments.0) {
                if let Some(group) = found.get_mut(at)
                    && precedes(next, group.first)
                {
                    group.first = next;
                }
            } else {
                known.insert(app.owner.0, app.arguments.0, found.len());
                found.push(Group {
                    owner: app.owner,
                    arguments: app.arguments,
                    first: next,
                });
            }
        }
    }
    found
}

/// One report for each name, and the bindings that it is about.
struct Wanted {
    names: Vec<Name>,
    calls: Vec<Option<Candidate>>,
    bindings: Index<usize>,
}

impl Wanted {
    fn new(uncharged: &[Requirement]) -> Self {
        let mut wanted = Self {
            names: Vec::new(),
            calls: Vec::new(),
            bindings: Index::new(),
        };
        let mut by_name: Index<usize> = Index::new();
        for &r in uncharged {
            let at = if let Some(&known) = by_name.get(r.name.0, 0) {
                known
            } else {
                let fresh = wanted.names.len();
                by_name.insert(r.name.0, 0, fresh);
                wanted.names.push(r.name);
                wanted.calls.push(None);
                fresh
            };
            wanted.bindings.insert(r.name.0, r.owner.0, at);
        }
        wanted
    }

    fn pass(&mut self, name: Name, owner: Instance, next: Candidate) {
        if let Some(&at) = self.bindings.get(name.0, owner.0)
            && let Some(slot) = self.calls.get_mut(at)
        {
            let better = match *slot {
                Some(known) => precedes(next, known),
                None => true,
            };
            if better {
                *slot = Some(next);
            }
        }
    }

    /// A generated argument is a parameter, or a spread, a list or a group
    /// around some.
    fn scan(&mut self, arena: &Graph, scopes: &Scopes, changes: &Rewrites, group: Group) {
        let mut work: Pending<Node> = Pending::new();
        for &n in arena.bundle_items(group.arguments) {
            work.push(n);
        }
        while let Some(&n) = work.pop() {
            let term = arena.expr(n).term;
            if let Term::Parameter(name) = term {
                if let Some(source) = changes.binding(scopes, group.owner, name) {
                    self.pass(name, source.owner, group.first);
                }
            } else {
                let mut i = 0usize;
                while let Some((inner, _)) = child(arena, term, i) {
                    work.push(inner);
                    i = i.saturating_add(1);
                }
            }
        }
    }
}

impl Reports {
    /// Refuse a clause whose family was never charged for these. Without
    /// a call to name, a report stands at the import that was loaded.
    pub(crate) fn forwarded(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        changes: &Rewrites,
        uncharged: &[Requirement],
        import: Option<Site>,
    ) {
        let mut wanted = Wanted::new(uncharged);
        for &group in groups(arena, scopes, changes).iter() {
            wanted.scan(arena, scopes, changes, group);
        }
        for (i, &name) in wanted.names.iter().enumerate() {
            let mut call = None;
            let mut site = None;
            if let Some(&Some(found)) = wanted.calls.get(i) {
                call = Some(found.call);
                if let Some(app) = changes.applications.get(found.call) {
                    site = arena.expr(app.demand.reference).site;
                }
            }
            if site.is_none() {
                site = import;
            }
            self.error(
                Phase::Exposure,
                site,
                Reason::Forwarded(Forwarded { name, call }),
            );
        }
    }
}
