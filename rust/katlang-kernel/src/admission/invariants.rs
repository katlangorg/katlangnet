//! The remaining tree invariants after declaration checks. Family rules
//! run across ALL heads, in rule order, before descending into any arm.

use super::{
    Definition, Failure, Graph, Index, Instance, Name, Patterns, Site, Verdict, Violation,
};
use crate::signature::{self, Inspection, Violation as Rule};

pub(super) struct Heads {
    seen: Index<Inspection>,
}

fn refused(violation: Violation, site: Option<Site>) -> Option<Verdict> {
    Some(Verdict::Refused(Failure { violation, site }))
}

fn count(g: &Graph, arm: crate::graph::Arm, output: bool) -> usize {
    if !output {
        return g.items(arm.patterns).len();
    }
    let body = g.body(arm.body);
    if matches!(body.kind, Definition::Alias { .. }) {
        1
    } else {
        g.bundle_items(body.output).len()
    }
}

#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
#[expect(
    clippy::question_mark,
    reason = "K2: propagation stays explicit for the extraction"
)]
fn arities(g: &Graph, id: Instance, name: Option<Name>, output: bool) -> Option<Verdict> {
    let Some(&head) = g.body(id).arms.get(0) else {
        return None;
    };
    let expected = count(g, head, output);
    let mut actual = expected;
    let mut i = 1usize;
    while actual == expected
        && let Some(&arm) = g.body(id).arms.get(i)
    {
        actual = count(g, arm, output);
        i = i.saturating_add(1);
    }
    if expected == actual {
        return None;
    }
    if output {
        refused(Violation::BranchOutput(name, expected, actual), None)
    } else {
        refused(Violation::BranchArity(name, expected, actual), None)
    }
}

impl Heads {
    pub(super) fn new() -> Self {
        Self { seen: Index::new() }
    }

    fn inspect(&mut self, g: &Graph, id: Patterns) -> Inspection {
        if let Some(&result) = self.seen.get(id.0, 0) {
            return result;
        }
        let result = signature::inspect(g, id);
        self.seen.insert(id.0, 0, result);
        result
    }

    fn family(&mut self, g: &Graph, id: Instance, name: Option<Name>) -> Option<Verdict> {
        let mut unpack = false;
        let mut singleton = None;
        let mut multiple = false;
        let mut direct = false;
        let mut repeated = false;
        let mut meta = false;
        for branch in g.body(id).arms.iter() {
            let found = self.inspect(g, branch.patterns);
            match found.rule {
                Some(Rule::Singleton) => {
                    if singleton.is_none() {
                        singleton = refused(Violation::SingletonSequence, found.singleton);
                    }
                }
                Some(Rule::Multiple(..)) => multiple = true,
                Some(Rule::Repeated(_)) => repeated = true,
                None => {}
            }
            unpack = unpack || found.unpack;
            direct = direct || found.direct;
            meta = meta || found.meta;
        }
        if unpack {
            return Some(Verdict::Malformed);
        }
        if singleton.is_some() {
            return singleton;
        }
        if multiple {
            return refused(Violation::MultipleCollecting, None);
        }
        if direct {
            return refused(Violation::DirectCollector, None);
        }
        if repeated {
            return refused(Violation::RepeatedCollecting, None);
        }
        if meta {
            return refused(Violation::MetaClause, None);
        }
        if let Some(bad) = arities(g, id, name, false) {
            return Some(bad);
        }
        arities(g, id, name, true)
    }

    /// A form that no surface pattern has is malformed before any rule.
    pub(super) fn check(&mut self, g: &Graph, id: Instance, name: Option<Name>) -> Option<Verdict> {
        let b = g.body(id);
        match b.kind {
            Definition::Alias { .. } | Definition::Native(_) => return None,
            Definition::Family => return self.family(g, id, name),
            Definition::Branch | Definition::Written | Definition::Inferred => {}
        }
        let found = self.inspect(g, b.parameters);
        if found.literal {
            return Some(Verdict::Malformed);
        }
        match found.rule {
            Some(Rule::Singleton) => return refused(Violation::SingletonSequence, found.singleton),
            Some(Rule::Multiple(..)) => return refused(Violation::MultipleCollecting, None),
            Some(Rule::Repeated(_)) => return refused(Violation::RepeatedCollecting, None),
            None => {}
        }
        if found.invalid_meta {
            return refused(Violation::InvalidMeta, None);
        }
        if !g.items(b.parameters).is_empty() && g.bundle_items(b.output).is_empty() {
            // An inferred list has no written parameter to point at.
            let site = if matches!(b.kind, Definition::Written) {
                found.first
            } else {
                None
            };
            return refused(Violation::MissingOutput, site);
        }
        None
    }
}
