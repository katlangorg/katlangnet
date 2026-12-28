//! Freeze the occurrence-level [lifting plan][law] before rewriting.
//! No provisional class or trial signature is a plan input.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#signature-selection-b3-5-november-2026-owner-direction-2026-11-05-x-04--plain-a-agree-with-r1-origins-cg4--a-agree

use super::{
    Graph, Index, Instance, Key, Meter, Node, Patterns, Role, Scopes, Selection, Signature, Target,
    shapes,
};

#[derive(Clone, Copy)]
pub struct Demand {
    pub reference: Node,
    pub callee: Instance,
    pub patterns: Patterns,
}

pub struct Plan {
    pub own: Patterns,
    pub parameters: Patterns,
    pub dependencies: Vec<Demand>,
}

impl Selection {
    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    pub(crate) fn contract(&self, id: Instance) -> Option<Patterns> {
        match self.system.signature(id) {
            Signature::Known(Target::External(ps)) => Some(ps),
            Signature::Known(Target::Equation(k)) => match self.answer(k) {
                Some(a) => Some(a.patterns),
                None => None,
            },
            Signature::Family(_) | Signature::Absent => None,
        }
    }

    fn demand(&self, arena: &Graph, reference: Node) -> Option<Demand> {
        let here = self.system.usage(reference);
        if self.value(here.role)
            && let Some(callee) = here.callee
            && let Some(patterns) = self.contract(callee)
            && shapes::requires(arena, patterns)
        {
            return Some(Demand {
                reference,
                callee,
                patterns,
            });
        }
        None
    }

    fn plan(&self, arena: &Graph, key: Key, parameters: Patterns) -> Plan {
        let eq = self.system.equation(key);
        let mut dependencies = Vec::new();
        let mut distinct = Index::new();
        let mut j = 0usize;
        while let Some(&read) = eq.reads.get(j) {
            let role = match read.guard {
                Some(k) => Role::Guarded(k),
                None => Role::Value,
            };
            if self.value(role)
                && distinct.insert(read.identity.0, 0, ())
                && let Some(d) = self.demand(arena, read.reference)
            {
                dependencies.push(d);
            }
            j = j.saturating_add(1);
        }
        Plan {
            own: eq.own,
            parameters,
            dependencies,
        }
    }

    /// A body of a refused unit keeps the parameters it was written with.
    pub(super) fn seal(&mut self, arena: &Graph, scopes: &Scopes, meter: &mut Meter) {
        if meter.failure.is_some() {
            return;
        }
        let mut i = self.plans.len();
        while let Some(&entry) = self.answers.get(i) {
            let eq = self.system.equation(Key(i));
            let mut parameters = eq.own;
            if let Some(answer) = entry
                && !self.refused(scopes.level(eq.owner).region)
            {
                parameters = answer.patterns;
            }
            let plan = self.plan(arena, Key(i), parameters);
            if !meter.allocate(plan.dependencies.len().saturating_add(1)) {
                return;
            }
            self.plans.push(plan);
            i = i.saturating_add(1);
        }
        self.seal_uses(arena, scopes.start);
    }

    fn seal_uses(&mut self, arena: &Graph, start: usize) {
        let mut i = start;
        while i < self.system.uses.len() {
            let n = Node(i);
            let d = self.demand(arena, n);
            self.system.at(n).demand = d;
            i = i.saturating_add(1);
        }
    }
}
