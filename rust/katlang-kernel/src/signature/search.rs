//! G6 three-valued support. A partial assignment withholds every
//! component that still depends on an undecided guard. An independent
//! computed link forces its own choice. For a counterfactual, it only
//! forces retention when removing it would refute that support.
//!
//! [law](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/lean/KatLangArityLaws/SignatureCompletion.lean)

use super::components::Domain;
use super::rounds::{Reading, nonempty};
use super::{Answer, Graph, Key, Meter, Outcome, Pending, Scopes, System};

struct Frontier {
    before: Option<Assignment>,
    stack: Pending<Assignment>,
}

pub(super) struct Verdict {
    pub(super) failure: Option<Outcome>,
    pub(super) chosen: Vec<Option<Answer>>,
    /// Whether a rejected reading was also met.
    pub(super) others: bool,
}

#[derive(Clone, Copy)]
enum Ground {
    Grounded,
    Undetermined,
    Unsupported,
}

#[derive(Clone, Copy)]
enum Action {
    Reject,
    Again,
    Split(usize),
    Complete,
}

struct Assignment {
    values: Vec<Option<bool>>,
}

impl Assignment {
    fn new(links: &[Key]) -> Self {
        let mut values = Vec::new();
        for _k in links {
            values.push(None);
        }
        Self { values }
    }

    fn reduced(&self) -> Self {
        let mut values = Vec::new();
        for &choice in self.values.iter() {
            if matches!(choice, Some(false)) {
                values.push(Some(false));
            } else {
                values.push(None);
            }
        }
        Self { values }
    }

    fn set(&mut self, i: usize, value: bool) {
        if let Some(slot) = self.values.get_mut(i) {
            *slot = Some(value);
        }
    }

    fn split(&mut self, i: usize) -> Self {
        let mut other = self.copy();
        other.set(i, true);
        self.set(i, false);
        other
    }

    fn copy(&self) -> Self {
        let mut values = Vec::new();
        for &entry in self.values.iter() {
            values.push(entry);
        }
        Self { values }
    }

    fn install(&self, links: &[Key], state: &mut Reading) {
        for (i, &k) in links.iter().enumerate() {
            if let Some(&v) = self.values.get(i) {
                state.fix(k, v);
            }
        }
    }

    fn force(&mut self, links: &[Key], state: &Reading, support: bool) -> Action {
        let mut first = None;
        let mut forced = false;
        for (i, &k) in links.iter().enumerate() {
            let Some(&current) = self.values.get(i) else {
                unreachable!("invariant: one class per guard")
            };
            if current.is_none() && first.is_none() {
                first = Some(i);
            }
            if !state.pending(k)
                && let Some(a) = state.get(k)
            {
                let actual = nonempty(a);
                if let Some(assigned) = current {
                    if assigned != actual && !support {
                        return Action::Reject;
                    }
                } else if !support || actual {
                    self.set(i, actual);
                    forced = true;
                }
            }
        }
        if forced {
            Action::Again
        } else if let Some(position) = first {
            Action::Split(position)
        } else {
            Action::Complete
        }
    }

    /// When no guard is consulted, every remaining bit gives the
    /// same answers. For consistency only meaningless links remain
    /// free. For support, prefer a removal of a known empty link. A
    /// removal with no meaning can witness uncertainty, never lack of
    /// support. Do not mix it into an otherwise definite refutation.
    fn finish_unused(&mut self, links: &[Key], state: &Reading, before: Option<&Self>) {
        let mut definite = false;
        if let Some(original) = before {
            for (i, &k) in links.iter().enumerate() {
                if self.removed(i, original) || (self.vacant(i) && state.get(k).is_some()) {
                    definite = true;
                }
            }
        }
        for (i, &k) in links.iter().enumerate() {
            if self.vacant(i) {
                self.set(i, definite && state.get(k).is_none());
            }
        }
    }

    fn vacant(&self, i: usize) -> bool {
        let Some(&value) = self.values.get(i) else {
            return false;
        };
        value.is_none()
    }

    // A consulted guard is the cause of the delay. The other waiting
    // links may just depend on its answer. The consistency and support
    // searches must branch on the same live read. Keep the vacancy from
    // force for residual choices whose facts have no definite class.
    fn split_at(&self, links: &[Key], needed: Option<Key>, vacancy: usize) -> usize {
        let mut position = vacancy;
        let mut j = 0usize;
        while let Some(&link) = links.get(j) {
            if matches!(needed, Some(guard) if link.0 == guard.0) && self.vacant(j) {
                position = j;
            }
            j = j.saturating_add(1);
        }
        position
    }

    fn is(&self, i: usize, required: bool) -> bool {
        if let Some(&Some(value)) = self.values.get(i) {
            return value == required;
        }
        false
    }

    fn removed(&self, i: usize, before: &Self) -> bool {
        before.is(i, true) && self.is(i, false)
    }

    fn refuted(&self, links: &[Key], state: &Reading, before: &Self) -> bool {
        for (i, &k) in links.iter().enumerate() {
            if self.removed(i, before)
                && !state.pending(k)
                && matches!(state.get(k),Some(a) if nonempty(a))
            {
                return true;
            }
        }
        false
    }

    fn counterfactual(&self, links: &[Key], state: &Reading, before: &Self) -> Ground {
        let mut removed = false;
        for (i, &k) in links.iter().enumerate() {
            if self.removed(i, before) {
                removed = true;
                if state.get(k).is_none() {
                    return Ground::Undetermined;
                }
            }
        }
        if removed {
            Ground::Unsupported
        } else {
            Ground::Grounded
        }
    }
}

struct Rule {
    grounded: usize,
    undetermined: bool,
    unsupported: bool,
    meaningless: bool,
    chosen: Vec<Option<Answer>>,
}

impl Rule {
    fn new() -> Self {
        Self {
            grounded: 0,
            undetermined: false,
            unsupported: false,
            meaningless: false,
            chosen: Vec::new(),
        }
    }

    fn record(&mut self, verdict: Ground, values: Vec<Option<Answer>>) {
        match verdict {
            Ground::Grounded => {
                self.grounded = self.grounded.saturating_add(1);
                self.chosen = values;
            }
            Ground::Undetermined => self.undetermined = true,
            Ground::Unsupported => self.unsupported = true,
        }
    }

    fn failure(&self) -> Option<Outcome> {
        if self.grounded >= 2 {
            Some(Outcome::Ambiguous)
        } else if self.undetermined {
            Some(Outcome::Undetermined)
        } else if self.grounded == 1 {
            None
        } else if self.unsupported {
            Some(Outcome::UngroundedOnly)
        } else if self.meaningless {
            Some(Outcome::NonSettling)
        } else {
            Some(Outcome::Contradiction)
        }
    }
}

impl Frontier {
    fn new(first: Assignment, before: Option<Assignment>) -> Self {
        let mut stack = Pending::new();
        stack.push(first);
        Self { before, stack }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn pop(&mut self) -> Option<Assignment> {
        if let Some(saved) = self.stack.pop() {
            Some(saved.copy())
        } else {
            None
        }
    }

    fn decide(
        &mut self,
        links: &[Key],
        state: &Reading,
        mut trial: Assignment,
    ) -> Option<Assignment> {
        let support = self.before.is_some();
        if let Some(ref assigned) = self.before
            && trial.refuted(links, state, assigned)
        {
            return None;
        }
        match trial.force(links, state, support) {
            Action::Split(i) => {
                if state.consulted.is_none() {
                    if let Some(ref original) = self.before {
                        trial.finish_unused(links, state, Some(original));
                    } else {
                        trial.finish_unused(links, state, None);
                    }
                    return Some(trial);
                }
                let position = trial.split_at(links, state.consulted, i);
                let other = trial.split(position);
                self.stack.push(other);
                self.stack.push(trial);
            }
            Action::Again => self.stack.push(trial),
            Action::Reject => {}
            Action::Complete => return Some(trial),
        }
        None
    }
}

impl Domain {
    fn step(
        &self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        state: &mut Reading,
        meter: &mut Meter,
        frontier: &mut Frontier,
    ) -> Option<Assignment> {
        let width = self.links.len().saturating_add(self.keys.len());
        while let Some(trial) = frontier.pop() {
            if !meter.spend(width.saturating_add(1)) {
                return None;
            }
            trial.install(&self.links, state);
            state.classify(arena, scopes, system, self, meter);
            if meter.failure.is_some() {
                return None;
            }
            if let Some(complete) = frontier.decide(&self.links, state, trial) {
                return Some(complete);
            }
        }
        None
    }

    fn support(
        &self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        state: &mut Reading,
        meter: &mut Meter,
        assigned: &Assignment,
    ) -> Ground {
        let mut frontier = Frontier::new(assigned.reduced(), Some(assigned.copy()));
        let mut verdict = Ground::Grounded;
        while let Some(trial) = self.step(arena, scopes, system, state, meter, &mut frontier) {
            match trial.counterfactual(&self.links, state, assigned) {
                Ground::Grounded => {}
                Ground::Unsupported => return Ground::Unsupported,
                Ground::Undetermined => verdict = Ground::Undetermined,
            }
        }
        verdict
    }

    fn all_calculated(&self, state: &Reading) -> bool {
        for &k in self.keys.iter() {
            if state.get(k).is_none() {
                return false;
            }
        }
        true
    }

    fn enumerate(
        &self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        state: &mut Reading,
        meter: &mut Meter,
        rule: &mut Rule,
    ) {
        let mut frontier = Frontier::new(Assignment::new(&self.links), None);
        while let Some(trial) = self.step(arena, scopes, system, state, meter, &mut frontier) {
            if self.all_calculated(state) {
                let facts = state.snapshot(&self.keys);
                let ground = self.support(arena, scopes, system, state, meter, &trial);
                rule.record(ground, facts);
                if rule.grounded >= 2 {
                    break;
                }
            } else {
                rule.meaningless = true;
            }
        }
    }

    pub(super) fn solve(
        &self,
        arena: &mut Graph,
        scopes: &Scopes,
        system: &System,
        state: &mut Reading,
        meter: &mut Meter,
    ) -> Verdict {
        let mut rule = Rule::new();
        self.enumerate(arena, scopes, system, state, meter, &mut rule);
        Verdict {
            failure: rule.failure(),
            others: rule.unsupported || rule.meaningless,
            chosen: rule.chosen,
        }
    }
}
