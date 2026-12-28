//! Generate one equation per open body in its declaring chain. An
//! inline open starts a separate analysis under the prelude. Projection
//! properties have equations, the shared assignment holder does not.

use super::roles::References;
use super::{
    Definition, Equation, Facts, Graph, Index, Ingress, Instance, InvalidFamily, Key, Map, Meter,
    Mode, Pattern, PatternKind, Patterns, Pending, Read, Role, Scopes, Selection, Signature,
    System, Target,
};
use crate::graph::{Deconstruction, Term};

struct Ballot {
    votes: Vec<Option<Pattern>>,
    conflicts: Vec<Vec<super::Name>>,
    seen: Index<()>,
    invalid: Option<InvalidFamily>,
}

fn ordinary(p: Pattern) -> Option<super::Name> {
    if let PatternKind::Bind(b) = p.kind
        && !b.hole
        && matches!(b.mode, Mode::Normal)
    {
        return Some(b.name);
    }
    None
}

impl Ballot {
    fn record(&mut self, arena: &Graph, arm: Patterns) {
        let n = arena.items(arm).len();
        if self.votes.len() != n {
            self.invalid = Some(InvalidFamily::Unnamed(if n < self.votes.len() {
                n
            } else {
                self.votes.len()
            }));
            return;
        }
        for (i, &p) in arena.items(arm).iter().enumerate() {
            if let Some(name) = ordinary(p)
                && self.seen.insert(i, name.0, ())
                && let Some(slot) = self.votes.get_mut(i)
                && let Some(names) = self.conflicts.get_mut(i)
            {
                if slot.is_none() {
                    *slot = Some(p);
                }
                names.push(name);
            }
        }
    }

    fn problem(&self, system: &mut System) -> Option<InvalidFamily> {
        for (i, names) in self.conflicts.iter().enumerate() {
            if names.is_empty() {
                return Some(InvalidFamily::Unnamed(i));
            }
            if names.len() > 1 {
                let mut words = Vec::new();
                for &word in names.iter() {
                    words.push(word);
                }
                let index = system.conflicts.len();
                system.conflicts.push(words);
                return Some(InvalidFamily::Disagreement(i, index));
            }
        }
        None
    }

    fn result(&self, arena: &mut Graph, system: &mut System) -> Signature {
        if let Some(reason) = self.invalid {
            return Signature::Family(reason);
        }
        if let Some(reason) = self.problem(system) {
            return Signature::Family(reason);
        }
        let mut names = Index::new();
        let mut out = Vec::new();
        for (i, &vote) in self.votes.iter().enumerate() {
            if let Some(Pattern {
                kind: PatternKind::Bind(mut b),
                ..
            }) = vote
            {
                if let Some(&j) = names.get(b.name.0, 0) {
                    return Signature::Family(InvalidFamily::Repeated(j, i, b.name));
                }
                names.insert(b.name.0, 0, i);
                // A vote names a slot of the family. It is not a
                // declaration in one distinguished branch.
                b.record = crate::graph::Record::New;
                b.marker = None;
                out.push(Pattern {
                    kind: PatternKind::Bind(b),
                    written: None,
                    origin: None,
                });
            }
        }
        Signature::Known(Target::External(arena.signature(out)))
    }
}

fn ballots(arena: &Graph, id: Instance) -> Ballot {
    let mut election = Ballot {
        votes: Vec::new(),
        conflicts: Vec::new(),
        seen: Index::new(),
        invalid: None,
    };
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    if let Some(&head) = arena.body(id).arms.get(0) {
        for _p in arena.items(head.patterns) {
            election.votes.push(None);
            election.conflicts.push(Vec::new());
        }
    }
    let mut i = 0usize;
    while let Some(&arm) = arena.body(id).arms.get(i) {
        if election.invalid.is_none() {
            election.record(arena, arm.patterns);
        }
        i = i.saturating_add(1);
    }
    election
}

fn family(arena: &mut Graph, system: &mut System, id: Instance) -> Signature {
    ballots(arena, id).result(arena, system)
}

#[derive(Clone, Copy)]
enum Step {
    Visit(Instance),
    Enter(Instance),
}

fn schedule(stack: &mut Pending<Step>, scopes: &Scopes, id: Instance, inline: bool) {
    let children = &scopes.level(id).children;
    let mut i = children.len();
    while i != 0 {
        i = i.saturating_sub(1);
        if let Some(&child) = children.get(i)
            && matches!(scopes.level(child).ingress, Some(Ingress::Inline(_))) == inline
        {
            stack.push(Step::Visit(child));
        }
    }
}

fn ordering(scopes: &Scopes) -> Vec<Instance> {
    let mut stack = Pending::new();
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    if let Some(&root) = scopes.order.get(0) {
        stack.push(Step::Visit(root));
    }
    let mut order = Vec::new();
    while let Some(&step) = stack.pop() {
        match step {
            Step::Visit(id) => {
                stack.push(Step::Enter(id));
                schedule(&mut stack, scopes, id, true);
            }
            Step::Enter(id) => {
                order.push(id);
                schedule(&mut stack, scopes, id, false);
            }
        }
    }
    order
}

fn algorithm_link(arena: &Graph, facts: &Facts, id: Instance) -> bool {
    let summary = facts.summary(id);
    summary.transparent
        && arena.items(arena.body(id).parameters).is_empty()
        && matches!(summary.row,Some(row) if matches!(arena.expr(row).term,Term::Dot{member,arguments:None,..} if member.0==facts.prelude.algorithm.0))
}

/// Whether the body has a parameter list of its own. Lifting never adds
/// a name to such a list.
pub(crate) fn closed(arena: &Graph, id: Instance) -> bool {
    matches!(
        arena.body(id).kind,
        Definition::Written | Definition::Branch
    )
}

/// Whether the body reads one part of a deconstruction. The written right
/// side belongs to the body around it.
pub(super) fn projected(arena: &Graph, id: Instance) -> bool {
    matches!(
        arena.body(id).assignment,
        Some(Deconstruction::Helper(..) | Deconstruction::Projection(..))
    )
}

impl System {
    fn register(&mut self, arena: &mut Graph, facts: &Facts, id: Instance) {
        let own = arena.body(id).parameters;
        let contract = match arena.body(id).kind {
            Definition::Inferred
                if !matches!(arena.body(id).assignment, Some(Deconstruction::Holder(_))) =>
            {
                let key = Key(self.equations.len());
                let link = algorithm_link(arena, facts, id);
                self.equations.push(Equation {
                    owner: id,
                    own,
                    link,
                    reads: Vec::new(),
                });
                Signature::Known(Target::Equation(key))
            }
            Definition::Family => family(arena, self, id),
            Definition::Branch => Signature::Absent,
            Definition::Written
            | Definition::Inferred
            | Definition::Native(_)
            | Definition::Alias { .. } => Signature::Known(Target::External(own)),
        };
        if let Some(slot) = self.signatures.get_mut(id.0) {
            *slot = contract;
        }
    }

    fn declare(&mut self, arena: &mut Graph, scopes: &Scopes, facts: &Facts) {
        self.units.push(Vec::new());
        for _pending in scopes.regions.iter() {
            self.units.push(Vec::new());
        }
        let order = ordering(scopes);
        for &id in order.iter() {
            self.register(arena, facts, id);
            if let Some(k) = self.key(id)
                && let Some(unit) = self.units.get_mut(scopes.level(id).region)
            {
                unit.push(k);
            }
        }
        self.order = order;
    }

    fn record(&mut self, key: Key, reference: crate::graph::Node, known: &mut Index<()>) {
        let here = self.usage(reference);
        let Some(identity) = here.callee else {
            return;
        };
        let Signature::Known(target) = self.signature(identity) else {
            return;
        };
        let (guard, slot) = match here.role {
            Role::Callable => return,
            Role::Value => (None, 0),
            Role::Guarded(k) => (Some(k), k.0.saturating_add(1)),
        };
        if known.get(identity.0, 0).is_none() && known.insert(identity.0, slot, ()) {
            self.edit(key).reads.push(Read {
                reference,
                identity,
                target,
                guard,
            });
        }
    }

    pub(super) fn analyze(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        facts: &Facts,
        meter: &mut Meter,
    ) {
        let size = scopes.fresh();
        if meter.spend(size) && meter.allocate(size) {
            self.declare(arena, scopes, facts);
        }
    }
}

impl Selection {
    fn references(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        id: Instance,
        meter: &mut Meter,
    ) {
        if projected(arena, id) {
            return;
        }
        let refs = References { scopes, facts, map };
        let mut order = Vec::new();
        let mut index = 0usize;
        while let Some(&row) = scopes.level(id).written.get(index) {
            index = index.saturating_add(1);
            let n = map.at(row.value).detected;
            let role = refs.row_role(arena, id, n);
            self.walk(arena, refs, (n, role), &mut order, meter);
        }
        if let Some(k) = self.system.key(id) {
            let mut known = Index::new();
            for &n in order.iter() {
                self.system.record(k, n, &mut known);
            }
        }
        if let Some(slot) = self.system.rows.get_mut(id.0) {
            *slot = order;
        }
    }

    /// The reads of one unit. The loaded body of a clause reads the
    /// selected signatures of the program around it.
    pub(super) fn survey(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        keys: &[Key],
        meter: &mut Meter,
    ) {
        for &k in keys {
            let owner = self.system.equation(k).owner;
            self.references(arena, scopes, facts, map, owner, meter);
        }
    }

    /// The uses inside the bodies that select nothing. They read every
    /// signature as it was selected.
    pub(super) fn close(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        meter: &mut Meter,
    ) {
        let mut i = 0usize;
        while let Some(&id) = self.system.order.get(i) {
            if closed(arena, id)
                && !self.refused(scopes.level(id).region)
                && meter.failure.is_none()
            {
                self.references(arena, scopes, facts, map, id, meter);
            }
            i = i.saturating_add(1);
        }
    }
}
