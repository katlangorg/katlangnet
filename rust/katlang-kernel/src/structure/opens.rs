//! Q2 and the direct-only namespace projection of Q3. The declaration
//! reached by a written head and the provider reached by following its
//! transparent references are separate observations.

use super::queries::path_head;
use super::solve::Changes;
use super::{
    Facts, Gate, Graph, Index, Instance, Member, Name, Namespace, Node, Open, Provider, Resolution,
    Scopes, Term,
};
use crate::walk::Pending;

/// A scan of this length costs less than a record of its answer.
const SHORT: usize = 8;

/// Two providers already decide that a name is ambiguous.
#[derive(Clone, Copy)]
enum Count {
    None,
    One(Member),
    Several,
}

/// What a level offers for one name, once no target can change it.
#[derive(Clone, Copy)]
pub(super) struct Answer {
    level: Instance,
    name: Name,
    found: Resolution,
}

/// The two sides of an opened name. A level with many targets has few that
/// offer a given name, and a common name has few of its bodies opened at
/// one level. Either side alone would let a program multiply the two.
pub(super) struct Offers {
    /// For each name, the bodies that declare it for an open.
    declaring: Vec<Vec<Instance>>,
    /// The known providers of each level.
    provided: Index<()>,
    answers: Index<Resolution>,
}

impl Offers {
    pub(super) fn new() -> Self {
        Self {
            declaring: Vec::new(),
            provided: Index::new(),
            answers: Index::new(),
        }
    }

    pub(super) fn extend(&mut self, arena: &Graph) {
        while self.declaring.len() < arena.names.words.len() {
            self.declaring.push(Vec::new());
        }
    }

    pub(super) fn declare(&mut self, name: Name, body: Instance) {
        let Some(list) = self.declaring.get_mut(name.0) else {
            unreachable!("invariant: one list per interned name")
        };
        list.push(body);
    }

    /// The bodies whose public declarations include a name.
    pub(super) fn declaring(&self, name: Name) -> &[Instance] {
        let Some(list) = self.declaring.get(name.0) else {
            unreachable!("invariant: one list per interned name")
        };
        list
    }
}

impl Facts {
    fn open_namespace(&self, evidence: Open, changes: &mut Changes) -> Open {
        let Open::Provider(body) = evidence else {
            return evidence;
        };
        match changes.observe(body, self.summary(body).direct) {
            Namespace::Known(id) => Open::Provider(id),
            Namespace::Pending => Open::Pending,
            Namespace::Value | Namespace::Failure | Namespace::Runtime(_) => Open::Invalid,
        }
    }

    fn open_head(&self, arena: &Graph, head: Node) -> Open {
        match arena.expr(head).term {
            Term::Read(_) => match self.reference(head).resolution {
                Resolution::Direct(m) => Open::Provider(arena.property(m).body),
                Resolution::Pending | Resolution::Present => Open::Pending,
                Resolution::Parameter(_) => Open::Parameter(head),
                Resolution::Opened(_, _)
                | Resolution::Ambiguous(_)
                | Resolution::Unused
                | Resolution::Missing => Open::Missing(head),
            },
            Term::Parameter(_) => Open::Parameter(head),
            Term::Block(body) => Open::Provider(body),
            Term::Number(_)
            | Term::Boolean(_)
            | Term::Text(_, _)
            | Term::Empty
            | Term::Hole
            | Term::Grace(..)
            | Term::Capture(_)
            | Term::List(_)
            | Term::Call(..)
            | Term::Dot { .. }
            | Term::Select(..)
            | Term::Spread(..)
            | Term::Unary(..)
            | Term::Binary(..)
            | Term::Comparison(..) => Open::Invalid,
        }
    }

    fn open_step(&self, arena: &Graph, scopes: &Scopes, step: Node, receiver: Open) -> Open {
        let Open::Provider(body) = receiver else {
            return receiver;
        };
        let Term::Dot { member, .. } = arena.expr(step).term else {
            return Open::Invalid;
        };
        if let Some(m) = self.public_member(arena, scopes, body, member) {
            Open::Provider(arena.property(m).body)
        } else if scopes.member(body, member).is_some() {
            Open::Private(step)
        } else {
            Open::Missing(step)
        }
    }

    fn path(arena: &Graph, n: Node) -> (Node, Pending<Node>) {
        let mut steps = Pending::new();
        let mut head = n;
        while let Term::Dot {
            receiver,
            arguments: None,
            ..
        } = arena.expr(head).term
        {
            steps.push(head);
            head = receiver;
        }
        (head, steps)
    }

    // Final Q2 view. Only a transparent reference follows its captured
    // path. A terminal direct miss belongs to that terminal body. When
    // selection produced a calculation there, its own structure is final.
    fn published(&self, arena: &Graph, scopes: &Scopes, input: Open) -> Open {
        let Open::Provider(id) = input else {
            return input;
        };
        // A waiting clause has no completed view of its own bodies. The
        // provider is the one that its text already fixes, if any.
        if scopes.level(id).region != 0
            && let Some(end) = self.completed_structure(arena, scopes, id)
        {
            return Open::Provider(end);
        }
        if !matches!(
            arena.body(id).kind,
            crate::graph::Definition::Alias {
                reference: true,
                ..
            }
        ) {
            return input;
        }
        let decision = self.summary(id);
        if let Some(last) = decision.direct_miss
            && !matches!(
                arena.body(last).kind,
                crate::graph::Definition::Alias {
                    reference: true,
                    ..
                }
            )
        {
            return Open::Provider(last);
        }
        match decision.direct {
            Namespace::Known(key) => Open::Provider(key),
            Namespace::Pending => Open::Pending,
            Namespace::Runtime(_) | Namespace::Value | Namespace::Failure => Open::Invalid,
        }
    }

    /// A transparent alias takes its structure from the end of its row.
    /// The bare module directive gives it none, so no step can go on.
    fn unfinished(&self, arena: &Graph, scopes: &Scopes, input: Open) -> bool {
        if let Open::Provider(id) = input
            && scopes.level(id).region == 0
            && matches!(
                arena.body(id).kind,
                crate::graph::Definition::Alias {
                    reference: true,
                    ..
                }
            )
            && let Namespace::Known(end) = self.summary(id).surface
        {
            return end.0 == arena.property(self.prelude.directive).body.0;
        }
        false
    }

    /// The provider visible on the completed program, including a target
    /// that was unresolved while the signature solver was still running.
    pub fn published_open(&self, arena: &Graph, scopes: &Scopes, n: Node) -> Open {
        let (head, mut steps) = Self::path(arena, n);
        let mut current = self.open_head(arena, head);
        while let Some(&next) = steps.pop() {
            let receiver = if self.unfinished(arena, scopes, current) {
                Open::Pending
            } else {
                self.published(arena, scopes, current)
            };
            current = self.open_step(arena, scopes, next, receiver);
        }
        self.published(arena, scopes, current)
    }

    pub(super) fn target(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        n: Node,
        changes: &mut Changes,
    ) -> Open {
        let (head, mut steps) = Self::path(arena, n);
        let mut current = self.open_namespace(self.open_head(arena, head), changes);
        self.at(head).open = current;
        while let Some(&next) = steps.pop() {
            current = self.open_namespace(self.open_step(arena, scopes, next, current), changes);
            self.at(next).open = current;
        }
        current
    }

    pub(super) fn providers(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        changes: &mut Changes,
    ) {
        if self.summary(id).closed {
            return;
        }
        let mut list = Vec::new();
        let mut seen = Index::new();
        let mut closed = true;
        for &written in arena.bundle_items(arena.body(id).opens) {
            match self.target(arena, scopes, written, changes) {
                Open::Provider(key) => {
                    // A canonical unit has one prelude-rooted body. Each
                    // ordinary source declaration has one declaring chain.
                    if seen.insert(key.0, 0, ()) {
                        list.push(Provider { written, key });
                        self.offers.provided.insert(id.0, key.0, ());
                    }
                }
                Open::Pending => closed = false,
                Open::Parameter(_) | Open::Invalid | Open::Missing(_) | Open::Private(_) => {}
            }
        }
        if closed || self.summary(id).providers.len() != list.len() {
            changes.changed = true;
        }
        let summary = self.edit(id);
        summary.providers = list;
        summary.closed = closed;
    }

    /// A target may not start at an input of the program. The row of a
    /// declaration may, since its head belongs to ordinary lookup. Only
    /// the run knows such a target, so the declaration is a namespace of
    /// its own. Any other head that nothing declares resolves nothing.
    fn captured(
        &self,
        scopes: &Scopes,
        id: Instance,
        name: Name,
        changes: &mut Changes,
    ) -> Namespace {
        if matches!(
            scopes.select(id, name, super::Chain::Lexical),
            Some(super::Declaration::Parameter(..))
        ) {
            return Namespace::Known(id);
        }
        if super::queries::may_gain_parameter(
            self,
            scopes,
            id,
            name,
            super::Chain::Lexical,
            changes,
        ) {
            return Namespace::Pending;
        }
        Namespace::Failure
    }

    // The row of a transparent reference is a fresh direct path in
    // this projection. An ordinary lookup at even one intermediate step
    // would let an open depend on an earlier open.
    fn direct_row(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        row: Node,
        changes: &mut Changes,
    ) -> Namespace {
        // This is a structural projection. An ineffective marker inside
        // a path cannot hide a written binding or truncate its suffix.
        let head = path_head(arena, row);
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "only a name or a block starts a static path"
        )]
        let base = match arena.expr(head).term {
            Term::Parameter(_) => return Namespace::Known(id),
            Term::Block(block) => block,
            Term::Read(name) => match scopes.select(id, name, super::Chain::OpenHead) {
                Some(super::Declaration::Property(_, m)) => {
                    if m.0 == self.prelude.directive.0 {
                        return Namespace::Failure;
                    }
                    arena.property(m).body
                }
                Some(super::Declaration::Parameter(..)) => return Namespace::Known(id),
                None => {
                    // An open may still affect ordinary lookup. Only
                    // the owner chain can affect this direct projection.
                    if super::queries::may_gain_parameter(
                        self,
                        scopes,
                        id,
                        name,
                        super::Chain::OpenHead,
                        changes,
                    ) {
                        return Namespace::Pending;
                    }
                    return self.captured(scopes, id, name, changes);
                }
            },
            _ => return Namespace::Known(id),
        };
        let mut steps = Pending::new();
        let mut n = row;
        while let Term::Dot {
            receiver,
            member,
            arguments: None,
            ..
        } = arena.expr(n).term
        {
            steps.push(member);
            n = super::plain(arena, receiver);
        }
        let mut last = base;
        let mut target = Some(base);
        let mut wait = None;
        let mut current = changes.observe(base, self.summary(base).direct);
        let mut stopped = false;
        while let Some(&member) = steps.pop() {
            target = None;
            if matches!(current, Namespace::Pending) {
                wait = Some(last);
            }
            if !stopped && let Namespace::Known(body) = current {
                if let Some(m) = scopes.member(body, member) {
                    last = arena.property(m).body;
                    target = Some(last);
                    current = changes.observe(last, self.summary(last).direct);
                } else {
                    current = Namespace::Known(id);
                    stopped = true;
                }
            }
        }
        self.edit(id).direct_target = target;
        self.edit(id).direct_wait = wait;
        current
    }

    pub(super) fn direct_namespace(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        changes: &mut Changes,
    ) {
        let summary = self.summary(id);
        if !matches!(summary.direct, Namespace::Pending) {
            return;
        }
        let Some(row) = summary.row else { return };
        let result = if matches!(summary.guard, Gate::Refuse) || summary.has_input {
            Namespace::Known(id)
        } else if summary.complete && matches!(summary.guard, Gate::Allow) {
            self.direct_row(arena, scopes, id, row, changes)
        } else {
            Namespace::Pending
        };
        if !matches!(result, Namespace::Pending) {
            if matches!(result, Namespace::Failure) {
                let mut last = id;
                if let Some(next) = self.summary(id).direct_target
                    && let Some(miss) = self.summary(next).direct_miss
                {
                    last = miss;
                }
                self.edit(id).direct_miss = Some(last);
            }
            self.edit(id).direct = result;
            changes.changed = true;
        }
    }

    /// The length of the shorter side: the providers of the level, or the
    /// bodies that declare the name.
    pub(super) fn breadth(&self, id: Instance, name: Name) -> usize {
        let providers = self.summary(id).providers.len();
        let declaring = self.offers.declaring(name).len();
        if declaring < providers {
            declaring
        } else {
            providers
        }
    }

    /// An entry of the shorter side, if it is on the other one as well.
    pub(super) fn candidate(&self, id: Instance, name: Name, i: usize) -> Option<Instance> {
        let providers = &self.summary(id).providers;
        let declaring = self.offers.declaring(name);
        if declaring.len() < providers.len() {
            if let Some(&body) = declaring.get(i)
                && self.offers.provided.get(id.0, body.0).is_some()
            {
                return Some(body);
            }
        } else if let Some(p) = providers.get(i) {
            return Some(p.key);
        }
        None
    }

    /// The members that the known providers of a level offer for a name.
    /// The answer is None if too little work is left.
    pub(super) fn offered(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        name: Name,
        log: &mut Changes,
    ) -> Option<Vec<Member>> {
        let end = self.breadth(id, name);
        if !log.reserve(end.saturating_add(1)) {
            return None;
        }
        let mut found = Vec::new();
        let mut i = 0usize;
        while i < end {
            if let Some(body) = self.candidate(id, name, i)
                && let Some(m) = self.public_member(arena, scopes, body, name)
            {
                found.push(m);
            }
            i = i.saturating_add(1);
        }
        Some(found)
    }

    fn count(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        name: Name,
        changes: &mut Changes,
    ) -> Count {
        let end = self.breadth(id, name);
        let mut found = Count::None;
        let mut i = 0usize;
        while i < end {
            if !changes.read() {
                return found;
            }
            if let Some(body) = self.candidate(id, name, i)
                && let Some(m) = self.public_member(arena, scopes, body, name)
            {
                if matches!(found, Count::One(_)) {
                    return Count::Several;
                }
                found = Count::One(m);
            }
            i = i.saturating_add(1);
        }
        found
    }

    fn offers(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        name: Name,
        changes: &mut Changes,
    ) -> Resolution {
        if let Some(&known) = self.offers.answers.get(id.0, name.0) {
            return known;
        }
        let closed = self.summary(id).closed || self.absent.get(id.0, name.0).is_some();
        if !closed {
            changes.wait(id);
        }
        let count = self.count(arena, scopes, id, name, changes);
        if !changes.within() {
            return Resolution::Pending;
        }
        let found = match (count, closed) {
            (Count::Several, _) => Resolution::Ambiguous(id),
            (Count::None, true) => Resolution::Missing,
            (Count::None, false) => Resolution::Pending,
            (Count::One(m), true) => Resolution::Opened(id, m),
            (Count::One(_), false) => Resolution::Present,
        };
        if closed && self.breadth(id, name) > SHORT {
            changes.answers.push(Answer {
                level: id,
                name,
                found,
            });
        }
        found
    }

    /// Record the final answers that the last lookup had to count.
    pub(super) fn keep(&mut self, changes: &mut Changes) {
        let mut i = 0usize;
        while let Some(&a) = changes.answers.get(i) {
            if self.offers.answers.insert(a.level.0, a.name.0, a.found) {
                changes.kept = changes.kept.saturating_add(1);
            }
            i = i.saturating_add(1);
        }
        if i != 0 {
            changes.answers = Vec::new();
        }
    }
}

impl Facts {
    pub(super) fn opened(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        start: Instance,
        name: Name,
        changes: &mut Changes,
    ) -> Resolution {
        let mut owner = Some(start);
        let mut earlier_pending = false;
        while let Some(id) = owner {
            if !changes.read() {
                return Resolution::Pending;
            }
            let hit = self.offers(arena, scopes, id, name, changes);
            match hit {
                Resolution::Missing => {}
                Resolution::Pending => earlier_pending = true,
                Resolution::Present
                | Resolution::Direct(_)
                | Resolution::Opened(_, _)
                | Resolution::Ambiguous(_)
                | Resolution::Parameter(_)
                | Resolution::Unused => {
                    if earlier_pending {
                        return Resolution::Present;
                    }
                    return hit;
                }
            }
            owner = scopes.level(id).parent;
        }
        if earlier_pending {
            Resolution::Pending
        } else {
            Resolution::Missing
        }
    }
}
