//! Refusals of [inferred signatures][law] and declaration markers.
//! Keep the reason, offending use and original marker apart from any
//! recovery shape published for inspection.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#inferred-signatures-are-held-to-the-rules-of-written-ones-x-02

#![warn(clippy::arithmetic_side_effects)]

use super::{Graph, Ingress, Key, Phase, Reason, Reports, Scopes, Selection};
use crate::completion::{Completion, Event};
use crate::graph::{Definition, Instance, Member, Mode, Name, Node, PatternKind};
use crate::rewrite::{Problem, Rewrites};
use crate::scope::Index;
use crate::signature::{Demand, Plan, Violation};

#[derive(Clone, Copy)]
pub enum Fault {
    Signature(Key, Violation),
    Alias(Member, Node),
    Runtime(Member),
    Link(Member),
    Bare(Node, Member),
}

/// The first active dependency needing this collecting binding.
pub fn contributor(arena: &Graph, plan: &Plan, name: Name) -> Option<Demand> {
    let mut found = None;
    for &d in plan.dependencies.iter() {
        if found.is_none() && supplies(arena, d, name) {
            found = Some(d);
        }
    }
    found
}

fn supplies(arena: &Graph, d: Demand, name: Name) -> bool {
    for p in arena.items(d.patterns) {
        if let PatternKind::Bind(b) = p.kind
            && b.name.0 == name.0
            && matches!(b.mode, Mode::Collecting)
        {
            return true;
        }
    }
    false
}

fn fault_node(problem: Problem) -> Node {
    match problem {
        Problem::Unsupplied(d, _) => d.reference,
        Problem::Family(n, ..) => n,
    }
}

fn alias(arena: &Graph, choices: &Selection, m: Member) -> Option<Fault> {
    let id = arena.property(m).body;
    match arena.body(id).kind {
        Definition::Alias { runtime: true, .. } => Some(Fault::Runtime(m)),
        Definition::Alias {
            target,
            reference: true,
            ..
        } => Some(Fault::Alias(m, target)),
        Definition::Inferred => {
            if let Some(k) = choices.system.key(id)
                && choices.system.equation(k).link
            {
                Some(Fault::Link(m))
            } else {
                None
            }
        }
        Definition::Written
        | Definition::Branch
        | Definition::Family
        | Definition::Native(_)
        | Definition::Alias { .. } => None,
    }
}

#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
#[expect(
    clippy::question_mark,
    reason = "K2: propagation stays explicit for the extraction"
)]
fn blame(arena: &Graph, choices: &Selection, k: Key, why: Violation) -> Option<Node> {
    let Some(plan) = choices.plans.get(k.0) else {
        return None;
    };
    if let Violation::Multiple(_, second) = why
        && let Some(d) = contributor(arena, plan, second)
    {
        return Some(d.reference);
    }
    if let Some(d) = plan.dependencies.get(0) {
        return Some(d.reference);
    }
    None
}

struct Formation<'a> {
    arena: &'a Graph,
    choices: &'a Selection,
    changes: &'a Rewrites,
    first: &'a Index<usize>,
    refs: crate::signature::References<'a>,
}

impl Formation<'_> {
    fn refuse_marker(&self, n: Node) -> bool {
        if let Some(start) = self.refs.member(self.arena, n)
            && self.arena.property(start).marker.is_some()
            && alias(self.arena, self.choices, start).is_some()
        {
            return true;
        }
        if let Some(endpoint) = self.choices.system.usage(n).callee {
            return matches!(
                self.arena.body(endpoint).kind,
                Definition::Alias { runtime: true, .. }
            );
        }
        false
    }

    /// Whether no module can change what a written reference denotes.
    fn fixed_read(&self, n: Node) -> bool {
        if let Some(raw) = self.refs.map.source(n)
            && let Some(site) = self.refs.scopes.site(raw)
        {
            return self.refs.scopes.fixed_receiver(site.owner, raw);
        }
        true
    }

    fn handle(&self, event: Event, out: &mut Reports) {
        let scopes = self.refs.scopes;
        match event {
            Event::Enter(at) => {
                out.import(Phase::Rewrite, self.arena, at);
                out.clause(self.arena, scopes, self.choices, at.body);
            }
            Event::Signature(id) => {
                if scopes.level(id).fixed_list && !self.choices.refused(scopes.level(id).region) {
                    out.signature_shape(self.arena, self.choices, id);
                }
            }
            Event::Marker(id) => {
                if let Some(row) = self.refs.facts.lone(id)
                    && scopes.fixed_receiver(id, row)
                    && !self.choices.refused(scopes.level(id).region)
                {
                    out.marked(self.arena, self.choices, scopes, id);
                }
            }
            Event::Visit(_, n) => out.lifting(self, n),
            Event::Slot(_, n) => out.slot(self, n),
        }
    }
}

/// Signature discovery installs bodies in a different order from the
/// diagnostic walk. On a stop, admit only the prefix whose work was
/// reached, including a partially reported final occurrence.
struct Progress {
    entered: Index<()>,
    pending: Index<()>,
    last: Instance,
}

impl Progress {
    fn before(choices: &Selection, last: Instance, remaining: Option<usize>) -> Self {
        let mut entered = Index::new();
        let mut pending = Index::new();
        let mut earlier = true;
        for &id in choices.system.order.iter() {
            if id.0 == last.0 {
                earlier = false;
            }
            if earlier {
                entered.insert(id.0, 0, ());
            }
        }
        if let Some(k) = remaining {
            entered.insert(last.0, 0, ());
            if let Some(nodes) = choices.system.rows.get(last.0) {
                let mut j = 0usize;
                while j < k {
                    if let Some(&n) = nodes.get(j) {
                        pending.insert(n.0, 0, ());
                    }
                    j = j.saturating_add(1);
                }
            }
        }
        Self {
            entered,
            pending,
            last,
        }
    }

    fn reached(&self, event: Event) -> bool {
        let id = event.body();
        // An inline open is processed before its containing body is
        // installed. Enter must still anchor the imported document.
        if self.entered.get(id.0, 0).is_none() {
            return matches!(event, Event::Enter(_));
        }
        if id.0 != self.last.0 {
            return true;
        }
        match event {
            Event::Visit(_, n) | Event::Slot(_, n) => self.pending.get(n.0, 0).is_none(),
            Event::Marker(_) => false,
            Event::Enter(_) | Event::Signature(_) => true,
        }
    }
}

impl Reports {
    /// The signatures of a clause that loads a module are selected where
    /// the rewrite reaches the clause.
    fn clause(&mut self, arena: &Graph, scopes: &Scopes, choices: &Selection, body: Instance) {
        if let Some(region) = scopes.starts_region(body) {
            self.refusals(Phase::Rewrite, arena, scopes, choices, region);
        }
    }

    fn signature_shape(&mut self, arena: &Graph, choices: &Selection, id: Instance) {
        if let Some(k) = choices.system.key(id)
            && let Some(answer) = choices.answer(k)
            && let Some(why) = answer.violation
        {
            let site = if let Some(n) = blame(arena, choices, k, why) {
                arena.expr(n).site
            } else {
                None
            };
            self.error(
                Phase::Rewrite,
                site,
                Reason::Formation(Fault::Signature(k, why)),
            );
        }
    }

    fn marked(&mut self, arena: &Graph, choices: &Selection, scopes: &Scopes, id: Instance) {
        if let Some(Ingress::Member(m)) = scopes.level(id).ingress
            && let Some(marker) = arena.property(m).marker
            && let Some(problem) = alias(arena, choices, m)
        {
            self.error(Phase::Rewrite, Some(marker), Reason::Formation(problem));
        }
    }

    fn slot(&mut self, pass: &Formation<'_>, n: Node) {
        let arena = pass.arena;
        let u = pass.choices.system.usage(n);
        if u.spread_requires_call
            && let Some(m) = u.marker
            && pass.fixed_read(n)
            && alias(arena, pass.choices, m).is_none()
            && !pass.refuse_marker(n)
        {
            self.error(
                Phase::Rewrite,
                arena.expr(n).site,
                Reason::Formation(Fault::Bare(n, m)),
            );
        }
    }

    fn lifting(&mut self, pass: &Formation<'_>, n: Node) {
        if let Some(&start) = pass.first.get(n.0, 0) {
            self.forwards(
                pass.changes,
                pass.refs.scopes,
                pass.arena.expr(n).site,
                start,
            );
        }
    }

    // The logical error count is independent of the retained prefix.
    // Once that prefix fills there is no need to revisit omitted names.
    fn forwards(
        &mut self,
        changes: &Rewrites,
        scopes: &Scopes,
        site: Option<super::Site>,
        j: usize,
    ) {
        let Some(&f) = changes.issues.get(j) else {
            return;
        };
        match f.problem {
            Problem::Family(..) => self.error(Phase::Rewrite, site, Reason::Forward(j, 0)),
            Problem::Unsupplied(_, missing) => {
                let mut left = missing.count;
                let mut i = missing.first;
                while left > 0 && i < missing.end && self.prefix.len() < self.available {
                    if changes.omission(scopes, f.owner, i).is_some() {
                        self.error(Phase::Rewrite, site, Reason::Forward(j, i));
                        left = left.saturating_sub(1);
                    }
                    i = i.saturating_add(1);
                }
                if left > 0 {
                    self.errors = self.errors.saturating_add(left);
                    self.count = self.count.saturating_add(left);
                    self.dropped = Some(super::Severity::Error);
                }
            }
        }
    }

    pub(crate) fn rewrite(
        &mut self,
        arena: &Graph,
        choices: &Selection,
        scopes: &Scopes,
        changes: &Rewrites,
        facts: &crate::structure::Facts,
        map: &crate::overlay::Map,
    ) {
        let mut first = Index::new();
        for (i, f) in changes.issues.iter().enumerate() {
            let n = fault_node(f.problem);
            let bindings = matches!(f.problem, Problem::Unsupplied(..));
            if scopes.independent(f.owner)
                || (matches!(map.source(n),Some(raw)
                if facts.fixed_declaration(arena,scopes,f.owner,raw,bindings)))
            {
                first.insert(n.0, 0, i);
            }
        }
        #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
        let progress = match changes.stopped {
            Some((id, j)) => Some(Progress::before(choices, id, j)),
            None => None,
        };
        let mut walk = Completion::new(scopes);
        while let Some(event) = walk.next(arena, scopes, map) {
            if choices.interrupted(scopes.level(event.body()).region)
                || matches!(&progress, Some(p) if !p.reached(event))
            {
                break;
            }
            if let Event::Enter(at) = event
                && let Some(p) = &progress
                && p.entered.get(at.body.0, 0).is_none()
            {
                self.import(Phase::Rewrite, arena, at);
                continue;
            }
            let pass = Formation {
                arena,
                choices,
                changes,
                first: &first,
                refs: crate::signature::References { scopes, facts, map },
            };
            if !scopes.examined(event.body()) {
                pass.handle(event, self);
            }
        }
    }
}
