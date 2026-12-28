//! [Branch agreement][law] at ordinary quiescence. Close a finite set
//! of possible member-bearing namespaces under ordinary and direct path
//! steps. All conclusions are negative observations on that closed cover.
//! The cover cannot supply a binding, a target, or a May/Always decision.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/static-structure-query-contracts-2026-10.md#observer-branch-agreement-implementation-2026-10-28

#![warn(clippy::arithmetic_side_effects)]

use super::solve::{Changes, Queue};
use super::{
    Chain, Declaration, Facts, Graph, Index, Instance, Member, Meter, Name, Namespace, Node, Open,
    Resolution, Route, Scopes, Term, plain,
};
use crate::budget::Stop;
use crate::walk::Pending;

#[derive(Clone, Copy)]
enum Path {
    Open,
    Direct,
    Ordinary,
}

struct Set {
    ids: Vec<Instance>,
    seen: Index<()>,
    runtime: bool,
    // If every runtime alternative depends on a single undecided owner,
    // that owner's pre-existing environment has no such alternative.
    inferred_only: Option<Instance>,
    failure: bool,
}

impl Set {
    fn empty() -> Self {
        Self {
            ids: Vec::new(),
            seen: Index::new(),
            runtime: false,
            inferred_only: None,
            failure: false,
        }
    }

    fn add(&mut self, id: Instance) {
        if self.seen.insert(id.0, 0, ()) {
            self.ids.push(id);
        }
    }

    fn runtime_from(&mut self, cause: Option<Instance>) -> bool {
        if !self.runtime {
            self.runtime = true;
            self.inferred_only = cause;
            return true;
        }
        if let Some(old) = self.inferred_only
            && !matches!(cause, Some(id) if old.0 == id.0)
        {
            self.inferred_only = None;
            return true;
        }
        false
    }

    fn include(&mut self, other: &Self) -> bool {
        let changed = (other.runtime && self.runtime_from(other.inferred_only))
            || (!self.failure && other.failure);
        let before = self.ids.len();
        self.failure |= other.failure;
        for &id in other.ids.iter() {
            self.add(id);
        }
        changed || before != self.ids.len()
    }

    /// The members that these bodies offer for a name. Read the shorter of
    /// the two lists. The answer is None if too little work is left.
    fn offered(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        name: Name,
        log: &mut Changes,
    ) -> Option<Vec<Member>> {
        let declaring = facts.offers.declaring(name);
        let mut found = Vec::new();
        if declaring.len() < self.ids.len() {
            if !log.reserve(declaring.len().saturating_add(1)) {
                return None;
            }
            for &id in declaring {
                if self.seen.get(id.0, 0).is_some()
                    && let Some(m) = facts.public_member(arena, scopes, id, name)
                {
                    found.push(m);
                }
            }
        } else {
            if !log.reserve(self.ids.len().saturating_add(1)) {
                return None;
            }
            for &id in self.ids.iter() {
                if let Some(m) = facts.public_member(arena, scopes, id, name) {
                    found.push(m);
                }
            }
        }
        Some(found)
    }

    /// Several bodies that offer a name make it ambiguous.
    fn provided(&mut self, arena: &Graph, offered: &[Member]) {
        if offered.len() > 1 {
            self.failure = true;
        }
        for &m in offered {
            self.add(arena.property(m).body);
        }
    }

    fn fallback(&self, facts: &Facts, scopes: &Scopes, name: Name) -> bool {
        let mut possible = !self.failure;
        for &id in self.ids.iter() {
            if scopes.member(id, name).is_some() || facts.branch_member(id, name) {
                possible = false;
            }
        }
        possible
    }
}

struct Alternatives {
    direct: Set,
    ordinary: Set,
    opens: Set,
}

/// One entry for each body of the operation. Every other body has given
/// its answers, so its settled facts stand for a closed cover.
struct Cover {
    levels: Vec<Alternatives>,
}

// Only a transparent reference still waits. If selection makes it a
// calculation, its own namespace is empty and supplies no alternative.
fn base(current: Namespace) -> Set {
    let mut out = Set::empty();
    match current {
        Namespace::Known(body) => out.add(body),
        Namespace::Runtime(_) => out.runtime = true,
        Namespace::Failure => out.failure = true,
        Namespace::Pending | Namespace::Value => {}
    }
    out
}

fn binding(arena: &Graph, scopes: &Scopes, id: Instance, name: Name, path: Path) -> Set {
    let mut out = Set::empty();
    let chain = match path {
        Path::Ordinary => Chain::Lexical,
        Path::Open | Path::Direct => Chain::OpenHead,
    };
    match scopes.select(id, name, chain) {
        Some(Declaration::Parameter(..)) => out.runtime = true,
        Some(Declaration::Property(_, m)) => out.add(arena.property(m).body),
        None => {}
    }
    out
}

impl Cover {
    fn new(scopes: &Scopes, facts: &Facts) -> Self {
        let mut levels = Vec::new();
        for &id in scopes.order.iter() {
            let s = facts.summary(id);
            levels.push(Alternatives {
                direct: base(s.direct),
                ordinary: base(s.surface),
                opens: Set::empty(),
            });
        }
        Self { levels }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn at(&self, scopes: &Scopes, id: Instance) -> Option<&Alternatives> {
        let Some(place) = scopes.place(id) else {
            return None;
        };
        self.levels.get(place)
    }

    /// The members that a level can offer for a name.
    fn offered(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        level: Instance,
        name: Name,
        log: &mut Changes,
    ) -> Option<Vec<Member>> {
        if let Some(at) = self.at(scopes, level) {
            at.opens.offered(arena, scopes, facts, name, log)
        } else {
            facts.offered(arena, scopes, level, name, log)
        }
    }

    fn expand(
        &self,
        scopes: &Scopes,
        facts: &Facts,
        targets: &Set,
        path: Path,
        log: &mut Changes,
    ) -> Set {
        let mut result = Set::empty();
        if matches!(path, Path::Ordinary) {
            result.failure = targets.failure;
            result.runtime = targets.runtime;
            result.inferred_only = targets.inferred_only;
        }
        for &id in targets.ids.iter() {
            log.wait(id);
            if let Some(at) = self.at(scopes, id) {
                let possible = match path {
                    Path::Ordinary => &at.ordinary,
                    Path::Open | Path::Direct => &at.direct,
                };
                if log.reserve(possible.ids.len().saturating_add(1)) {
                    result.include(possible);
                }
            } else {
                let settled = facts.summary(id);
                let possible = base(match path {
                    Path::Ordinary => settled.surface,
                    Path::Open | Path::Direct => settled.direct,
                });
                if log.reserve(possible.ids.len().saturating_add(1)) {
                    result.include(&possible);
                }
            }
        }
        result
    }

    fn uncertain(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        id: Instance,
        name: Name,
        log: &mut Changes,
    ) -> Set {
        let mut result = binding(arena, scopes, id, name, Path::Ordinary);
        if !result.ids.is_empty() || result.runtime {
            return result;
        }
        let mut owner = Some(id);
        while let Some(level) = owner {
            // An enclosing body can still supply an owner binding
            // ahead of a proven public hit. Do not lose that alternative.
            if level.0 != id.0
                && facts.candidates.get(level.0, name.0).is_some()
                && !scopes.excluded(level, name)
            {
                result.runtime_from(Some(level));
            }
            log.wait(level);
            if let Some(offered) = self.offered(arena, scopes, facts, level, name, log) {
                result.provided(arena, &offered);
            }
            owner = scopes.level(level).parent;
        }
        result
    }

    fn head(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        at: (Instance, Node),
        path: Path,
        log: &mut Changes,
    ) -> Set {
        let (id, n) = at;
        let mut set = Set::empty();
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other head is a value"
        )]
        match arena.expr(n).term {
            Term::Read(name) => {
                if !matches!(path, Path::Ordinary) {
                    return binding(arena, scopes, id, name, path);
                }
                match facts.reference(n).resolution {
                    Resolution::Direct(m) | Resolution::Opened(_, m) => {
                        set.add(arena.property(m).body)
                    }
                    Resolution::Missing | Resolution::Parameter(_) => set.runtime = true,
                    Resolution::Ambiguous(_) => set.failure = true,
                    Resolution::Pending | Resolution::Present => {
                        return self.uncertain(arena, scopes, facts, id, name, log);
                    }
                    Resolution::Unused => {}
                }
            }
            Term::Block(child) => set.add(child),
            Term::Parameter(_) => set.runtime = true,
            _ => {}
        }
        set
    }

    fn reach(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        at: (Instance, Node),
        path: Path,
        log: &mut Changes,
    ) -> Set {
        let (id, row) = at;
        let mut head = plain(arena, row);
        let mut edges = Pending::new();
        while let Term::Dot {
            receiver,
            member,
            arguments: None,
            ..
        } = arena.expr(head).term
        {
            edges.push(member);
            head = plain(arena, receiver);
        }
        let mut result = self.head(arena, scopes, facts, (id, head), path, log);
        while let Some(&name) = edges.pop() {
            let receivers = self.expand(scopes, facts, &result, path, log);
            result = children(arena, scopes, facts, &receivers, path, name);
        }
        result
    }

    fn openings(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        id: Instance,
        log: &mut Changes,
    ) -> Set {
        let mut out = Set::empty();
        for &n in arena.bundle_items(arena.body(id).opens) {
            match facts.reference(n).open {
                Open::Provider(body) => out.add(body),
                Open::Pending => {
                    let targets = self.reach(arena, scopes, facts, (id, n), Path::Open, log);
                    let choices = self.expand(scopes, facts, &targets, Path::Open, log);
                    out.include(&choices);
                }
                Open::Parameter(_) | Open::Invalid | Open::Missing(_) | Open::Private(_) => {}
            }
        }
        out
    }

    fn options(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        id: Instance,
        path: Path,
        log: &mut Changes,
    ) -> Set {
        let s = facts.summary(id);
        if !s.transparent || s.has_input {
            return Set::empty();
        }
        let kind = match path {
            Path::Open | Path::Direct => s.direct,
            Path::Ordinary => s.surface,
        };
        if !matches!(kind, Namespace::Pending) {
            return Set::empty();
        }
        let Some(n) = s.row else { return Set::empty() };
        let mut targets = self.reach(arena, scopes, facts, (id, n), path, log);
        if let Term::Dot { member, .. } = arena.expr(n).term
            && member.0 == facts.prelude.algorithm.0
        {
            targets.runtime_from(None);
        }
        let mut result = self.expand(scopes, facts, &targets, path, log);
        // Failed row selection retains the body's own namespace.
        result.failure = false;
        result
    }

    fn refine(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        id: Instance,
        log: &mut Changes,
    ) -> bool {
        let openings = self.openings(arena, scopes, facts, id, log);
        let direct = self.options(arena, scopes, facts, id, Path::Direct, log);
        let ordinary = self.options(arena, scopes, facts, id, Path::Ordinary, log);
        let Some(place) = scopes.place(id) else {
            return false;
        };
        let Some(out) = self.levels.get_mut(place) else {
            return false;
        };
        let a = out.opens.include(&openings);
        let b = out.direct.include(&direct);
        let c = out.ordinary.include(&ordinary);
        a || b || c
    }

    // A body is refined again only if one that it reads has grown. The
    // cover is dropped with its listeners, so they have a bound of their own.
    fn close(&mut self, arena: &Graph, scopes: &Scopes, facts: &Facts, meter: &mut Meter) {
        let mut queue = Queue::new(scopes);
        let mut room = meter.apart();
        while let Some(id) = queue.next(scopes) {
            let mut log = Changes::new(meter.unspent());
            let grown = self.refine(arena, scopes, facts, id, &mut log);
            if !log.certify(meter) {
                return;
            }
            queue.subscribe(scopes, id, &log, &mut room);
            if room.failure.is_some() {
                meter.stop(Stop::Storage(room.max_storage));
                return;
            }
            if grown {
                queue.changed(scopes, id);
            }
        }
    }
}

fn children(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    receivers: &Set,
    path: Path,
    name: Name,
) -> Set {
    let mut selected = Set::empty();
    let ordinary = matches!(path, Path::Ordinary);
    if ordinary && receivers.runtime {
        selected.runtime_from(receivers.inferred_only);
    }
    selected.failure = ordinary && receivers.failure;
    for &id in receivers.ids.iter() {
        let found = if matches!(path, Path::Open) {
            facts.public_member(arena, scopes, id, name)
        } else {
            scopes.member(id, name)
        };
        if let Some(m) = found {
            selected.add(arena.property(m).body);
        } else if ordinary && facts.branch_member(id, name) {
            selected.failure = true;
        }
    }
    selected
}

impl Cover {
    fn exclude_open(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &mut Facts,
        at: Instance,
        name: Name,
        log: &mut Changes,
    ) -> bool {
        if facts.summary(at).closed
            || !scopes.current(at)
            || facts.absent.get(at.0, name.0).is_some()
        {
            return false;
        }
        match self.offered(arena, scopes, facts, at, name, log) {
            Some(offered) if offered.is_empty() => facts.absent.insert(at.0, name.0, ()),
            Some(_) | None => false,
        }
    }

    fn rule_out(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &mut Facts,
        id: Instance,
        name: Name,
        log: &mut Changes,
    ) -> bool {
        let mut current = Some(id);
        let mut changed = false;
        while let Some(at) = current {
            if self.exclude_open(arena, scopes, facts, at, name, log) {
                changed = true;
            }
            current = scopes.level(at).parent;
        }
        changed
    }

    fn edge(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &mut Facts,
        id: Instance,
        n: Node,
        log: &mut Changes,
    ) -> bool {
        let Term::Dot {
            receiver, member, ..
        } = arena.expr(n).term
        else {
            return false;
        };
        let targets = self.reach(arena, scopes, facts, (id, receiver), Path::Ordinary, log);
        let possible = self.expand(scopes, facts, &targets, Path::Ordinary, log);
        let mut changed = false;
        // OD-B reads the receiver before the asking body's own inputs.
        // It is asked only while some name of the body is open.
        // Fallback participation below still considers every completion.
        let prior = possible.runtime && !matches!(possible.inferred_only, Some(p) if p.0 == id.0);
        if !prior && !facts.summary(id).complete && !facts.reference(receiver).non_runtime {
            facts.at(receiver).non_runtime = true;
            changed = true;
        }
        if !facts.reference(n).participates && possible.fallback(facts, scopes, member) {
            facts.at(n).participates = true;
            changed = true;
        }
        changed
    }

    fn apply(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &mut Facts,
        id: Instance,
        meter: &mut Meter,
        formation: bool,
    ) -> bool {
        let mut improved = false;
        let mut i = 0usize;
        while let Some(&n) = scopes.level(id).occurrences.get(i) {
            i = i.saturating_add(1);
            let mut log = Changes::new(meter.unspent());
            let fact = facts.reference(n);
            if let Term::Read(name) = arena.expr(n).term
                && matches!(fact.resolution, Resolution::Pending | Resolution::Present)
                && self.rule_out(arena, scopes, facts, id, name, &mut log)
            {
                improved = true;
            }
            if formation
                && matches!(fact.route, Route::Pending)
                && matches!(arena.expr(n).term, Term::Dot { .. })
                && self.edge(arena, scopes, facts, id, n, &mut log)
            {
                improved = true;
            }
            if !log.certify(meter) {
                return improved;
            }
        }
        improved
    }
}

/// Whether a certificate can still answer a question of this body. The
/// order of a complete list asks about each step it could not decide.
fn waits(arena: &Graph, scopes: &Scopes, facts: &Facts, id: Instance, formation: bool) -> bool {
    let s = facts.summary(id);
    let mut found = !s.closed || (formation && !s.complete);
    if formation && !found {
        for &n in scopes.level(id).occurrences.iter() {
            if facts.undecided(arena, n) {
                found = true;
            }
        }
    }
    found
}

pub(super) fn observe(
    arena: &Graph,
    scopes: &Scopes,
    facts: &mut Facts,
    meter: &mut Meter,
    formation: bool,
) -> bool {
    let mut pending = false;
    for &id in scopes.order.iter() {
        if waits(arena, scopes, facts, id, formation) {
            pending = true;
        }
    }
    if !pending || meter.failure.is_some() {
        return false;
    }
    let mut cover = Cover::new(scopes, facts);
    cover.close(arena, scopes, facts, meter);
    let mut changed = false;
    if meter.failure.is_none() {
        for &id in scopes.order.iter() {
            if cover.apply(arena, scopes, facts, id, meter, formation) {
                changed = true;
            }
        }
    }
    changed
}
