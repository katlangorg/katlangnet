//! Can a pending module change this [enclosing parameter list][law]?
//! Only the named uses in the owner's own rows count. Reuse the
//! detector's open targets, resolutions and structural decisions.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/288a6dd1ee8d147fc8dfc33257e1440a02011380/docs/constitution/constitution.md#law-mod-10

use super::{
    Facts, Graph, Index, Instance, Name, Node, Open, Resolution, Route, Scopes, Term, fallback,
    plain, unbraced,
};
use crate::budget::{Meter, Stop};
use crate::walk::{Pending, Position};

#[derive(Clone, Copy)]
enum Check {
    /// An owner does not gain a particular name.
    Absent(Instance, Name),
    /// A receiver head keeps an inferred binding.
    Bound(Instance, Name),
    /// Formation of a reference keeps the same target, including OD-D.
    Row(Instance),
    /// Some open will still provide the name. The provider may change.
    Supplied(Instance, Name),
}

struct Claim {
    fixed: bool,
    dependents: Vec<usize>,
}

/// One sufficient reason to establish a claim. A stable provider and
/// an unchanged set of member routes are independent reasons.
struct Reason {
    claim: usize,
    remaining: usize,
}

/// Positive evidence only. A dependency loop without an independent
/// reason cannot establish itself. Each fact wakes its dependents once.
struct Evidence {
    absent: Index<usize>,
    bound: Index<usize>,
    rows: Index<usize>,
    supplied: Index<usize>,
    claims: Vec<Claim>,
    reasons: Vec<Reason>,
    todo: Pending<(usize, Check)>,
    ready: Pending<usize>,
}

impl Evidence {
    fn new() -> Self {
        Self {
            absent: Index::new(),
            bound: Index::new(),
            rows: Index::new(),
            supplied: Index::new(),
            claims: Vec::new(),
            reasons: Vec::new(),
            todo: Pending::new(),
            ready: Pending::new(),
        }
    }

    fn ask(&mut self, check: Check) -> usize {
        let next = self.claims.len();
        let id = match check {
            Check::Absent(i, n) => intern(&mut self.absent, i.0, n.0, next),
            Check::Bound(i, n) => intern(&mut self.bound, i.0, n.0, next),
            Check::Row(i) => intern(&mut self.rows, i.0, 0, next),
            Check::Supplied(i, n) => intern(&mut self.supplied, i.0, n.0, next),
        };
        if id == next {
            self.claims.push(Claim {
                fixed: false,
                dependents: Vec::new(),
            });
            self.todo.push((id, check));
        }
        id
    }

    fn establish(&mut self, id: usize) {
        if let Some(item) = self.claims.get_mut(id)
            && !item.fixed
        {
            item.fixed = true;
            self.ready.push(id);
        }
    }

    fn support(&mut self, id: usize, needs: &[Check], meter: &mut Meter) {
        if !meter.allocate(needs.len().saturating_add(1)) {
            return;
        }
        let reason = self.reasons.len();
        let mut remaining = 0usize;
        for &check in needs.iter() {
            let at = self.ask(check);
            let Some(item) = self.claims.get_mut(at) else {
                unreachable!("invariant: registered lookup dependency")
            };
            if !item.fixed {
                item.dependents.push(reason);
                remaining = remaining.saturating_add(1);
            }
        }
        if remaining == 0 {
            self.establish(id);
        } else {
            self.reasons.push(Reason {
                claim: id,
                remaining,
            });
        }
    }

    fn propagate(&mut self) {
        while let Some(&known) = self.ready.pop() {
            let mut i = 0usize;
            while let Some(item) = self.claims.get(known)
                && let Some(&edge) = item.dependents.get(i)
            {
                if let Some(reason) = self.reasons.get_mut(edge) {
                    reason.remaining = reason.remaining.saturating_sub(1);
                    if reason.remaining == 0 {
                        let claim = reason.claim;
                        self.establish(claim);
                    }
                }
                i = i.saturating_add(1);
            }
        }
    }
}

fn intern(table: &mut Index<usize>, first: usize, second: usize, next: usize) -> usize {
    if let Some(&id) = table.get(first, second) {
        return id;
    }
    table.insert(first, second, next);
    next
}

/// Index a level the first time a question actually reaches it. An
/// unrelated name never causes another scan of the same output rows.
/// Both kinds of evidence share the index and its budget.
struct Uses {
    seen: Index<()>,
    by_name: Index<usize>,
    edges: Vec<(Option<Node>, Option<usize>)>,
    /// All original spellings of a provider, including a second
    /// spelling that may stay valid when the first one changes.
    by_provider: Index<usize>,
    targets: Vec<(Node, Option<usize>)>,
    /// Each name that an open supplies asks about each target of its
    /// provider. A short program can multiply the two.
    meter: Meter,
}

impl Uses {
    fn new(meter: Meter) -> Self {
        Self {
            seen: Index::new(),
            by_name: Index::new(),
            edges: Vec::new(),
            by_provider: Index::new(),
            targets: Vec::new(),
            meter,
        }
    }

    fn index(&mut self, arena: &Graph, scopes: &Scopes, facts: &Facts, id: Instance) {
        if self.seen.insert(id.0, 0, ()) {
            for &n in scopes.level(id).occurrences.iter() {
                if let Some(site) = scopes.site(n) {
                    if matches!(site.position, Position::Open)
                        && let Open::Provider(provider) = facts.reference(n).open
                    {
                        let before = self.first_target(id, provider);
                        self.by_provider
                            .replace(id.0, provider.0, self.targets.len());
                        self.targets.push((n, before));
                    } else if !site.in_open
                        && let Term::Read(key) = arena.expr(n).term
                    {
                        let edge = fallback(arena, scopes, n);
                        // A structural miss of an intrinsic never reads
                        // its stored fallback. A bare use still counts.
                        if can_promote(facts, key, edge) {
                            let before = self.first_use(id, key);
                            self.by_name.replace(id.0, key.0, self.edges.len());
                            self.edges.push((edge, before));
                        }
                    }
                }
            }
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn first_target(&self, id: Instance, provider: Instance) -> Option<usize> {
        match self.by_provider.get(id.0, provider.0) {
            Some(&i) => Some(i),
            None => None,
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn first_use(&self, id: Instance, name: Name) -> Option<usize> {
        match self.by_name.get(id.0, name.0) {
            Some(&i) => Some(i),
            None => None,
        }
    }
}

fn can_promote(facts: &Facts, key: Name, edge: Option<Node>) -> bool {
    edge.is_none() || facts.intrinsic(key).is_none()
}

/// A module beyond two providers can bind a name at a farther level
/// without changing the original lookup. Keep those questions separate
/// from free names whose lookup consults the whole chain.
pub(crate) struct Gains {
    free: Evidence,
    behind: Evidence,
    uses: Uses,
}

impl Gains {
    /// Evidence for the reports of one operation. Its bounds are those of
    /// the operation, also for the reports that follow a stop.
    pub(crate) fn new(meter: &Meter) -> Self {
        Self {
            free: Evidence::new(),
            behind: Evidence::new(),
            uses: Uses::new(meter.apart()),
        }
    }

    /// The first limit that the evidence reached. What it could not
    /// establish then is no reason to report and no reason to wait.
    pub(crate) fn stopped(&self) -> Option<Stop> {
        self.uses.meter.failure
    }
}

// Branch-only reads, failed receivers and intrinsics cannot infer the
// fallback. A miss can only promote an otherwise unbound name.
fn keeps_member(route: Route) -> bool {
    matches!(
        route,
        Route::Declared(_) | Route::BranchOnly(_) | Route::Failure | Route::Intrinsic(..)
    )
}

impl Facts {
    fn owners(&self, scopes: &Scopes, start: Option<Instance>, name: Name, needs: &mut Vec<Check>) {
        let mut cursor = start;
        while let Some(id) = cursor {
            let level = scopes.level(id);
            if level.region == 0 || level.fixed_list {
                return;
            }
            if self.candidates.get(id.0, name.0).is_some() {
                needs.push(Check::Absent(id, name));
            }
            cursor = level.parent;
        }
    }

    /// The namespace of a carrier ends here. Formation of a reference
    /// through the carrier still depends on the end of its chain.
    fn fixed_body(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        chase: bool,
        needs: &mut Vec<Check>,
    ) -> bool {
        if scopes.level(id).region == 0 {
            return true;
        }
        if self.load_value(arena, scopes, id) {
            return false;
        }
        if self.lone(id).is_some() && (chase || unbraced(arena, id)) {
            needs.push(Check::Row(id));
        }
        true
    }

    fn fixed_head(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        at: (Instance, Node, Name),
        chase: bool,
        needs: &mut Vec<Check>,
    ) -> bool {
        let (site, head, name) = at;
        match self.reference(head).resolution {
            Resolution::Parameter(owner) => {
                if scopes.fixed_binding(arena, owner) {
                    return true;
                }
                if !scopes.fixed_opened(owner, None) {
                    return false;
                }
                needs.push(Check::Bound(owner, name));
                if owner.0 == site.0 {
                    self.owners(scopes, scopes.level(owner).parent, name, needs);
                }
                true
            }
            Resolution::Direct(m) => {
                self.fixed_body(arena, scopes, arena.property(m).body, chase, needs)
            }
            found @ (Resolution::Opened(level, _) | Resolution::Ambiguous(level)) => {
                if !scopes.fixed_opened(site, Some(level)) {
                    return false;
                }
                self.owners(scopes, scopes.level(level).parent, name, needs);
                if let Resolution::Opened(_, m) = found {
                    return self.fixed_body(arena, scopes, arena.property(m).body, chase, needs);
                }
                true
            }
            Resolution::Unused
            | Resolution::Pending
            | Resolution::Present
            | Resolution::Missing => false,
        }
    }

    /// Record every dependency on the path back to its head. Only the
    /// last step can carry an OD-D chase from the caller. An open path
    /// uses Q2's selected provider at each step, a normal path uses Q3.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "only written paths and scalar heads fix a route"
    )]
    fn fixed_route(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        path: Node,
        chase: bool,
        needs: &mut Vec<Check>,
    ) -> bool {
        let mut current = plain(arena, path);
        let mut follow = chase;
        let mut stable = true;
        while stable
            && let Term::Dot {
                receiver,
                arguments: None,
                member,
                ..
            } = arena.expr(current).term
        {
            let selected = if matches!(scopes.site(current), Some(s) if s.in_open) {
                if let Open::Provider(provider) = self.reference(receiver).open {
                    self.public_member(arena, scopes, provider, member)
                } else {
                    stable = false;
                    None
                }
            } else {
                match self.reference(current).route {
                    Route::Pending => {
                        stable = false;
                        None
                    }
                    Route::Declared(m) => Some(m),
                    Route::Extension(_)
                    | Route::BranchOnly(_)
                    | Route::Failure
                    | Route::Intrinsic(..) => None,
                }
            };
            if let Some(m) = selected {
                stable = self.fixed_body(arena, scopes, arena.property(m).body, follow, needs);
            }
            current = plain(arena, receiver);
            follow = false;
        }
        stable
            && match arena.expr(current).term {
                Term::Read(name) => {
                    self.fixed_head(arena, scopes, (site, current, name), follow, needs)
                }
                Term::Block(body) => self.fixed_body(arena, scopes, body, follow, needs),
                Term::Number(_) | Term::Boolean(_) | Term::Text(..) => true,
                _ => false,
            }
    }

    // Q2 indexes providers by level and declarations by name. Consult
    // the shorter side, then follow only the original targets of a
    // matching provider. The graph's opens can already include rewrites.
    fn offers_at(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        uses: &mut Uses,
        proof: &mut Evidence,
        request: (usize, Instance, Name),
    ) -> bool {
        let (claim, at, name) = request;
        let mut supplied = false;
        let mut i = 0usize;
        let end = self.breadth(at, name);
        while !proof.known(claim) && i < end && uses.meter.spend(1) {
            if let Some(provider) = self.candidate(at, name, i)
                && self.public_member(arena, scopes, provider, name).is_some()
            {
                uses.index(arena, scopes, self, at);
                let mut next = uses.first_target(at, provider);
                while !proof.known(claim)
                    && let Some(index) = next
                    && let Some(&(target, following)) = uses.targets.get(index)
                    && uses.meter.spend(1)
                {
                    next = following;
                    supplied = true;
                    let mut needs = Vec::new();
                    if scopes.level(at).region == 0
                        || self.fixed_route(arena, scopes, at, target, false, &mut needs)
                    {
                        proof.support(claim, &needs, &mut uses.meter);
                    }
                }
            }
            i = i.saturating_add(1);
        }
        supplied
    }

    /// Even a shadowed supply can keep the name bound. Use every
    /// spelling leading to a provider. The first spelling alone is
    /// sufficient for diagnostic identity but can disappear on selection.
    fn supplies(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        uses: &mut Uses,
        proof: &mut Evidence,
        request: (usize, Instance, Name),
    ) -> bool {
        let (claim, id, name) = request;
        let mut cursor = Some(id);
        let mut supplied = false;
        while !proof.known(claim)
            && let Some(at) = cursor
            && uses.meter.spend(1)
        {
            if self.offers_at(arena, scopes, uses, proof, (claim, at, name)) {
                supplied = true;
            }
            cursor = scopes.level(at).parent;
        }
        supplied
    }
}

impl Evidence {
    fn known(&self, id: usize) -> bool {
        matches!(self.claims.get(id), Some(item) if item.fixed)
    }

    fn check_uses(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        uses: &mut Uses,
        request: (usize, Instance, Name),
        mode: (bool, bool),
    ) {
        let (claim, id, name) = request;
        let (behind, bound) = mode;
        uses.index(arena, scopes, facts, id);
        let mut next = uses.first_use(id, name);
        if next.is_none() {
            if !bound {
                self.establish(claim);
            }
            return;
        }
        let supplied = behind && !bound && facts.supplies(arena, scopes, uses, self, request);
        let mut needs = Vec::new();
        let mut certain = false;
        let mut stable = behind || scopes.fixed_opened(id, None);
        while let Some(index) = next
            && let Some(&(edge, following)) = uses.edges.get(index)
            && uses.meter.spend(1)
        {
            next = following;
            if let Some(n) = edge
                && let Term::Dot { receiver, .. } = arena.expr(n).term
            {
                let route = facts.reference(n).route;
                if supplied && !keeps_member(route) {
                    stable = false;
                    next = None;
                } else if bound && facts.retains_input(arena, scopes, id, receiver, route) {
                    // One certain miss suffices to retain this parameter.
                    certain = true;
                    next = None;
                } else if stable {
                    let known = needs.len();
                    stable = facts.fixed_route(arena, scopes, id, receiver, false, &mut needs)
                        && uses.meter.allocate(needs.len().saturating_sub(known));
                }
            } else {
                certain = bound;
                stable = false;
                next = None;
            }
        }
        if certain {
            self.establish(claim);
        } else if stable {
            self.support(claim, &needs, &mut uses.meter);
        }
    }

    fn settle(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        uses: &mut Uses,
        behind: bool,
        needs: &[Check],
    ) -> bool {
        if !uses.meter.allocate(needs.len()) {
            return false;
        }
        let mut roots = Vec::new();
        for &check in needs.iter() {
            roots.push(self.ask(check));
        }
        while let Some(&(claim, check)) = self.todo.pop() {
            match check {
                Check::Supplied(id, name) => {
                    facts.supplies(arena, scopes, uses, self, (claim, id, name));
                }
                Check::Row(id) => {
                    let mut dependencies = Vec::new();
                    if let Some(row) = facts.lone(id)
                        && facts.fixed_route(arena, scopes, id, row, true, &mut dependencies)
                    {
                        self.support(claim, &dependencies, &mut uses.meter);
                    }
                }
                Check::Absent(id, name) | Check::Bound(id, name) => {
                    let bound = matches!(check, Check::Bound(..));
                    self.check_uses(
                        arena,
                        scopes,
                        facts,
                        uses,
                        (claim, id, name),
                        (behind, bound),
                    );
                }
            }
        }
        self.propagate();
        let mut fixed = true;
        for &root in roots.iter() {
            fixed = fixed && self.known(root);
        }
        // One alternative can succeed while the search for another
        // exhausts the shared evidence budget. Do not conclude from
        // an interrupted search, even if propagation reached every root.
        fixed && uses.meter.failure.is_none()
    }
}

impl Gains {
    /// Grace reports the kind of binding. A different provider or
    /// another provider at the same level still gives the same reason.
    /// Check that some supply must remain and every enclosing owner
    /// must leave the name to the opens. An ambiguity has its own check.
    pub(crate) fn opened_reason(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        site: Instance,
        name: Name,
        level: Instance,
    ) -> bool {
        if scopes.fixed_opened(site, Some(level)) {
            return self.settled(arena, scopes, facts, site, name, Some(level));
        }
        let mut needs = Vec::new();
        facts.owners(scopes, Some(site), name, &mut needs);
        needs.push(Check::Supplied(site, name));
        self.behind
            .settle(arena, scopes, facts, &mut self.uses, true, &needs)
    }

    /// The closed-body check needs the first use that certainly reads
    /// the name. Never rely on a later pass's confirmation of a miss in
    /// provisional text. A computed value has no members, but a module
    /// replaces the load itself, even at the head of a longer path.
    pub(crate) fn certain_miss(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        site: Instance,
        edge: Option<Node>,
    ) -> bool {
        let Some(n) = edge else {
            return true;
        };
        if scopes.level(site).region == 0 {
            return true;
        }
        let route = facts.reference(n).route;
        let Term::Dot { receiver, .. } = arena.expr(n).term else {
            return false;
        };
        if !matches!(route, Route::Extension(super::Miss::Always)) {
            return false;
        }
        let head = super::queries::path_head(arena, receiver);
        if matches!(
            arena.expr(head).term,
            Term::Read(_) | Term::Block(_) | Term::Parameter(_)
        ) {
            return scopes.independent(site)
                || self.marker_miss(arena, scopes, facts, site, receiver, route);
        }
        let name = arena.property(facts.prelude.directive).name;
        crate::modules::directive(arena, name, head).is_none()
    }

    /// The surrounding list can change while the receiver's own
    /// calculation stays fixed. Follow its written path and require
    /// each input that keeps the row from becoming a reference.
    pub(crate) fn marker_miss(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        site: Instance,
        receiver: Node,
        route: Route,
    ) -> bool {
        if facts.retains_input(arena, scopes, site, receiver, route) {
            return true;
        }
        let mut needs = Vec::new();
        matches!(route, Route::Extension(super::Miss::Always))
            && facts.fixed_route(arena, scopes, site, receiver, false, &mut needs)
            && self
                .free
                .settle(arena, scopes, facts, &mut self.uses, false, &needs)
    }

    /// The rest of the list may still change while an existing input
    /// remains bound through one certain use at its enclosing owner.
    #[expect(clippy::vec_init_then_push, reason = "K2: avoid opaque MaybeUninit")]
    pub(crate) fn enclosing_reason(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        owner: Instance,
        name: Name,
    ) -> bool {
        if scopes.fixed_binding(arena, owner) {
            return true;
        }
        if !scopes.fixed_opened(owner, None) {
            return false;
        }
        let mut needs = Vec::new();
        needs.push(Check::Bound(owner, name));
        self.free
            .settle(arena, scopes, facts, &mut self.uses, false, &needs)
    }

    /// A positive answer from the raw occurrence index is conclusive.
    /// A negative one requires either an intervening module open or a
    /// particular use whose route or supply is still uncertain. After a
    /// stop nothing is settled. A later use must not take the place of one
    /// that the evidence did not reach.
    pub(crate) fn settled(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        site: Instance,
        name: Name,
        through: Option<Instance>,
    ) -> bool {
        if self.stopped().is_some() {
            return false;
        }
        if facts.fixed_lookup(scopes, site, name, through) {
            return true;
        }
        if !scopes.fixed_opened(site, through) {
            return false;
        }
        let mut needs = Vec::new();
        if let Some(level) = through {
            facts.owners(scopes, scopes.level(level).parent, name, &mut needs);
            self.behind
                .settle(arena, scopes, facts, &mut self.uses, true, &needs)
        } else {
            facts.owners(scopes, Some(site), name, &mut needs);
            self.free
                .settle(arena, scopes, facts, &mut self.uses, false, &needs)
        }
    }
}
