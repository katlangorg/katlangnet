//! [Exposure and static checks][law] on the actual rewritten bodies.
//! Each requirement names its binder and its owner. An edge transfers
//! the requirements that escape to that edge's reader. Reads of a
//! namespace charge the checked trail, never the head's output.
//! conformance: never-passing-read-in-untaken-branch,
//! open-reference-checked-where-it-is-opened, root-input-earlier-failing-row-wins.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility

#![warn(clippy::arithmetic_side_effects)]

mod checks;
mod clause;
mod collect;
mod crossing;
pub use checks::Denied;
mod levels;
mod paths;
mod published;
mod refused;
mod rows;
mod settle;
#[cfg(test)]
mod tests;

use crate::budget::Meter;
use crate::graph::{Definition, Graph, Instance, Member, Name, Node, Rows, Term};
use crate::overlay::Map;
use crate::scope::{Index, Scopes};
use crate::signature::{References, Selection};
use crate::structure::{Facts, Resolution, Route};
use crate::walk::Pending;
use levels::Levels;
use published::Needs;
pub use rows::{Gate, RowInputs};

/// The lexical owner is retained through propagation. The published
/// depth counts evaluator levels starting at the declaring level.
#[derive(Clone, Copy)]
pub struct Requirement {
    pub name: Name,
    pub owner: Instance,
    pub depth: usize,
}

pub struct Exposure {
    pub complete: bool,
    pub members: Vec<Vec<Requirement>>,
    provisional: Vec<bool>,
    pub rows: Option<RowInputs>,
    levels: Levels,
    /// What each published body requires, while a clause can still join.
    solved: Vec<Option<Needs>>,
}

impl Exposure {
    fn pending(&self, m: Member) -> bool {
        matches!(self.provisional.get(m.0), Some(true))
    }

    /// None means this stage did not classify the declaration.
    pub fn requirements(&self, m: Member) -> Option<&Vec<Requirement>> {
        if self.complete && !self.pending(m) {
            self.members.get(m.0)
        } else {
            None
        }
    }

    pub(crate) fn reachable(&self, site: Instance, owner: Instance) -> bool {
        self.levels.depth(site, owner).is_some()
    }

    pub(crate) fn withheld() -> Self {
        Self {
            complete: false,
            members: Vec::new(),
            provisional: Vec::new(),
            rows: None,
            levels: Levels::empty(),
            solved: Vec::new(),
        }
    }
}

/// A subset of the requirements that can flow out of a calculation.
#[derive(Clone, Copy)]
enum Filter {
    /// A declaration (or block) exports only requirements of its ancestors.
    Outside(Instance),
    /// A check at this site charges only a level on the reader's chain.
    At(Instance),
    /// An open follows a transparent reference at the consulting site,
    /// not in the reference body. The caller supplies the filter.
    Trail,
}

#[derive(Clone, Copy)]
struct Slot(usize);

#[derive(Clone, Copy)]
struct Need {
    name: Name,
    owner: Instance,
}

struct Set {
    filter: Filter,
    needs: Vec<Need>,
    readers: Vec<Slot>,
}

#[derive(Clone, Copy)]
struct Places {
    consult: Slot,
    crossed: Slot,
    opened: Slot,
}

struct Flow {
    levels: Levels,
    sets: Vec<Set>,
    places: Vec<Places>,
    row_slots: Vec<Slot>,
    bundles: Index<Slot>,
    /// The summaries of shared bundles that a reader already has.
    joined: Index<()>,
    distinct: Index<usize>,
    accepted: Index<()>,
    work: Pending<(Slot, Need)>,
    clock: Meter,
}

impl Flow {
    fn new(arena: &Graph, scopes: &Scopes, clock: Meter) -> Self {
        let mut flow = Self {
            levels: Levels::new(arena, scopes),
            sets: Vec::new(),
            places: Vec::new(),
            row_slots: Vec::new(),
            bundles: Index::new(),
            joined: Index::new(),
            distinct: Index::new(),
            accepted: Index::new(),
            work: Pending::new(),
            clock,
        };
        // One slot per body, also for the hoisted deconstruction sources.
        for (i, _) in arena.bodies.iter().enumerate() {
            flow.slot(Filter::Outside(Instance(i)));
        }
        for (i, _) in arena.bodies.iter().enumerate() {
            let id = Instance(i);
            let consult = flow.slot(Filter::At(id));
            let crossed = flow.slot(Filter::At(id));
            let opened = flow.slot(Filter::Trail);
            flow.places.push(Places {
                consult,
                crossed,
                opened,
            });
        }
        flow
    }

    fn slot(&mut self, filter: Filter) -> Slot {
        let slot = Slot(self.sets.len());
        self.sets.push(Set {
            filter,
            needs: Vec::new(),
            readers: Vec::new(),
        });
        slot
    }

    fn place(&self, id: Instance) -> Places {
        let Some(&v) = self.places.get(id.0) else {
            unreachable!("invariant: one slot group per body")
        };
        v
    }

    fn set(&self, slot: Slot) -> &Set {
        let Some(v) = self.sets.get(slot.0) else {
            unreachable!("invariant: allocated summary")
        };
        v
    }

    /// Each stored edge costs one unit of work.
    fn edge(&mut self, from: Slot, reader: Slot) {
        if self.clock.spend(1)
            && let Some(v) = self.sets.get_mut(from.0)
        {
            v.readers.push(reader);
        }
    }

    fn read(&mut self, arena: &Graph, m: Member, reader: Slot) {
        let body = arena.property(m).body;
        self.edge(Slot(body.0), reader);
    }
}

/// The declarations inside the clauses that wait for a module. What they
/// require is decided when the clause is selected.
fn provisional(arena: &Graph, scopes: &Scopes) -> Vec<bool> {
    let mut found = Vec::new();
    for p in arena.members.iter() {
        found.push(scopes.level(p.owner).region != 0);
    }
    found
}

pub(crate) fn derive(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    root: Option<Instance>,
    selected: bool,
    clock: Meter,
) -> (Exposure, Meter) {
    if !selected || clock.failure.is_some() {
        return (Exposure::withheld(), clock);
    }
    let mut flow = Flow::new(arena, scopes, clock);
    flow.collect(arena, scopes, facts, map, root);
    flow.solve();
    let members = flow.classify(arena);
    let rows = flow.row_inputs(arena, root);
    if flow.clock.failure.is_some() {
        return (Exposure::withheld(), flow.clock);
    }
    let mut waiting = Vec::new();
    let mut solved = Vec::new();
    if !scopes.regions.is_empty() {
        waiting = provisional(arena, scopes);
        solved = flow.save(arena, scopes, solved);
    }
    (
        Exposure {
            complete: true,
            members,
            provisional: waiting,
            rows,
            levels: flow.levels,
            solved,
        },
        flow.clock,
    )
}

/// Continue from a published program with the loaded body of one clause.
/// A requirement that its family was never charged for refuses the clause.
pub(crate) fn resume(
    arena: &Graph,
    around: References<'_>,
    family: Instance,
    body: Instance,
    earlier: Exposure,
    clock: Meter,
) -> (Exposure, Vec<Requirement>, Meter) {
    let scopes = around.scopes;
    let mut flow = Flow::new(arena, scopes, clock);
    flow.collect(arena, scopes, around.facts, around.map, None);
    flow.recall(&earlier.solved);
    flow.solve();
    let uncharged = flow.uncharged(arena, &earlier.solved, family, body);
    if flow.clock.failure.is_some() {
        let kept = Exposure {
            complete: false,
            ..earlier
        };
        return (kept, Vec::new(), flow.clock);
    }
    let members = flow.publish(arena, scopes, earlier.members);
    let solved = flow.save(arena, scopes, earlier.solved);
    let joined = Exposure {
        complete: true,
        members,
        provisional: provisional(arena, scopes),
        rows: earlier.rows,
        levels: flow.levels,
        solved,
    };
    (joined, uncharged, flow.clock)
}
