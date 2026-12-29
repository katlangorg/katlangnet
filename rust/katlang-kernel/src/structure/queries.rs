//! Q1, Q3, Q4 and Q5. All consumers use the same member step.
//! A branch declaration blocks a fallback even though it has no binding
//! in the family. Dynamic and certainly absent structure differ.

use super::solve::Changes;
use super::{
    Chain, Declaration, Endpoint, Extent, Facts, Gate, Graph, Ingress, Instance, Intrinsic, Link,
    Member, Meter, Miss, Name, Namespace, Node, Resolution, Route, Scopes, Stop, Term, plain,
};

fn receiver_of_binding(
    arena: &Graph,
    facts: &Facts,
    selected: Resolution,
    changes: &mut Changes,
) -> Namespace {
    match selected {
        Resolution::Missing | Resolution::Parameter(_) => Namespace::Runtime(None),
        Resolution::Direct(m) | Resolution::Opened(_, m) => {
            let body = arena.property(m).body;
            changes.observe(body, facts.summary(body).surface)
        }
        Resolution::Ambiguous(_) => Namespace::Failure,
        Resolution::Unused => Namespace::Value,
        Resolution::Pending | Resolution::Present => Namespace::Pending,
    }
}

pub(super) fn may_gain_parameter(
    facts: &Facts,
    scopes: &Scopes,
    owner: Instance,
    name: Name,
    chain: Chain,
    changes: &mut Changes,
) -> bool {
    // At this level inference asks about the binding *before* promotion.
    // Outer levels, on the other hand, may still acquire the name. The
    // head of a target asks about the inputs of its own body as well.
    let mut outer = if matches!(chain, Chain::OpenHead) {
        Some(owner)
    } else {
        scopes.level(owner).parent
    };
    while let Some(p) = outer {
        let level = scopes.level(p);
        if !(matches!(chain, Chain::OpenHead) && matches!(level.ingress, Some(Ingress::Root)))
            && !facts.summary(p).complete
            && !scopes.excluded(p, name)
            && facts.candidates.get(p.0, name.0).is_some()
        {
            changes.wait(p);
            return true;
        }
        outer = level.parent;
    }
    false
}

impl Facts {
    fn resolve(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        owner: Instance,
        name: Name,
        chain: Chain,
        changes: &mut Changes,
    ) -> Resolution {
        match scopes.select(owner, name, chain) {
            Some(Declaration::Parameter(id, _)) => return Resolution::Parameter(id),
            Some(Declaration::Property(_, m)) => {
                if matches!(chain, Chain::OpenHead) && m.0 == self.prelude.directive.0 {
                    return Resolution::Missing;
                }
                return Resolution::Direct(m);
            }
            None => {}
        }
        let pending = may_gain_parameter(self, scopes, owner, name, chain, changes);
        if matches!(chain, Chain::OpenHead) {
            if pending {
                Resolution::Pending
            } else {
                Resolution::Missing
            }
        } else {
            let opened = self.opened(arena, scopes, owner, name, changes);
            if pending {
                if matches!(opened, Resolution::Missing | Resolution::Pending) {
                    Resolution::Pending
                } else {
                    Resolution::Present
                }
            } else {
                opened
            }
        }
    }

    /// The meaning of a name in an expression that no pass has resolved.
    /// A lifted name belongs to the callee that needs it, so it is not
    /// what a written name reads.
    /// Select against the bindings that the front end published. Unlike
    /// detection this question cannot wait for another inferred parameter.
    pub fn finished(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        name: Name,
        meter: &mut Meter,
    ) -> Resolution {
        match scopes.select(site, name, Chain::Lexical) {
            Some(Declaration::Parameter(id, _)) => Resolution::Parameter(id),
            Some(Declaration::Property(_, m)) => Resolution::Direct(m),
            None => {
                let mut changes = Changes::new(meter.unread());
                let found = self.opened(arena, scopes, site, name, &mut changes);
                changes.settle(meter);
                found
            }
        }
    }

    /// The receiver that a resolved name gives to the first step of a path.
    pub(crate) fn selected(&self, arena: &Graph, found: Resolution) -> Namespace {
        receiver_of_binding(arena, self, found, &mut Changes::new(1))
    }

    /// The receiver that one step gives to the next.
    pub(crate) fn stepped(&self, arena: &Graph, via: Route) -> Namespace {
        self.navigated(arena, via, &mut Changes::new(1))
    }

    fn reads(&mut self, arena: &Graph, scopes: &Scopes, id: Instance, changes: &mut Changes) {
        for &n in scopes.level(id).occurrences.iter() {
            if let Term::Read(name) | Term::Parameter(name) = arena.expr(n).term
                && let Some(site) = scopes.site(n)
            {
                let chain = if site.in_open {
                    Chain::OpenHead
                } else {
                    Chain::Lexical
                };
                let selected = self.resolve(arena, scopes, id, name, chain, changes);
                // The semantic prelude carries a signature for the
                // module directive. A bare use consults the runtime
                // namespace, which has no such member. A recovered
                // public declaration can therefore supply it.
                let runtime = if matches!(selected, Resolution::Direct(m) if m.0 == self.prelude.directive.0)
                    && !matches!(site.position, crate::walk::Position::Callee)
                {
                    match self.opened(arena, scopes, id, name, changes) {
                        Resolution::Missing => selected,
                        Resolution::Ambiguous(_) => Resolution::Present,
                        found @ (Resolution::Unused
                        | Resolution::Pending
                        | Resolution::Present
                        | Resolution::Parameter(_)
                        | Resolution::Direct(_)
                        | Resolution::Opened(..)) => found,
                    }
                } else {
                    selected
                };
                self.at(n).resolution = runtime;
                self.keep(changes);
            }
        }
    }

    pub(crate) fn dot(&self, scopes: &Scopes, receiver: Namespace, name: Name) -> Route {
        let miss = match receiver {
            Namespace::Pending => return Route::Pending,
            Namespace::Failure => return Route::Failure,
            Namespace::Known(id) => {
                if let Some(m) = scopes.member(id, name) {
                    return Route::Declared(m);
                }
                if self.branch_member(id, name) {
                    return Route::BranchOnly(id);
                }
                Miss::Always
            }
            Namespace::Runtime(_) => Miss::May,
            Namespace::Value => Miss::Always,
        };
        self.miss_route(name, miss)
    }

    pub(crate) fn miss_route(&self, name: Name, miss: Miss) -> Route {
        match self.intrinsic(name) {
            Some(what) => Route::Intrinsic(miss, what),
            None => Route::Extension(miss),
        }
    }

    // Only argumentless routes have a further structural channel.
    fn navigated(&self, arena: &Graph, via: Route, changes: &mut Changes) -> Namespace {
        match via {
            Route::Pending => Namespace::Pending,
            Route::Failure | Route::BranchOnly(_) => Namespace::Failure,
            Route::Declared(m) => {
                let body = arena.property(m).body;
                changes.observe(body, self.summary(body).surface)
            }
            Route::Intrinsic(Miss::May, _) | Route::Extension(Miss::May) => {
                Namespace::Runtime(None)
            }
            Route::Intrinsic(Miss::Always, _) | Route::Extension(Miss::Always) => Namespace::Value,
        }
    }

    fn written_path(&self, arena: &Graph, scopes: &Scopes, n: Node) -> Option<Instance> {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "only a name, a block or a step denotes a body"
        )]
        match arena.expr(n).term {
            Term::Read(_) => {
                if let Some(m) = self.reference(n).resolution.member() {
                    return Some(arena.property(m).body);
                }
            }
            Term::Block(body) => return Some(body),
            Term::Grace(inner, ..) => return self.reference(inner).written,
            Term::Dot {
                receiver,
                member,
                arguments: None,
                ..
            } => {
                if let Some(id) = self.reference(receiver).written
                    && let Some(m) = scopes.member(id, member)
                {
                    return Some(arena.property(m).body);
                }
            }
            _ => {}
        }
        None
    }

    fn expression(&mut self, arena: &Graph, scopes: &Scopes, n: Node, changes: &mut Changes) {
        let result = match arena.expr(n).term {
            Term::Read(_) => {
                receiver_of_binding(arena, self, self.reference(n).resolution, changes)
            }
            Term::Block(id) => Namespace::Known(id),
            Term::Parameter(_) => Namespace::Runtime(None),
            Term::Dot {
                receiver,
                member,
                arguments,
                ..
            } => {
                let via = self.dot(scopes, self.reference(receiver).receiver, member);
                self.at(n).route = via;
                if arguments.is_some() {
                    Namespace::Value
                } else {
                    self.navigated(arena, via, changes)
                }
            }
            Term::Grace(inner, _, _) => self.reference(inner).receiver,
            Term::Number(_)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Text(_, _)
            | Term::Hole
            | Term::Capture(_)
            | Term::List(_)
            | Term::Call(_, _)
            | Term::Select(_, _)
            | Term::Spread(_, _)
            | Term::Unary(_, _)
            | Term::Binary(_, _, _)
            | Term::Comparison(_, _) => Namespace::Value,
        };
        self.at(n).receiver = result;
        self.at(n).written = self.written_path(arena, scopes, n);
    }

    /// The preorder indexes the source tree only. Splicing a module adds a
    /// block edge. The referenced unit is a separate, prelude-rooted region.
    pub(super) fn project(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        changes: &mut Changes,
    ) {
        self.reads(arena, scopes, id, changes);
        let nodes = &scopes.level(id).occurrences;
        let mut i = nodes.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = nodes.get(i) {
                self.expression(arena, scopes, n, changes);
            }
        }
    }

    pub(super) fn member_reference(&self, arena: &Graph, id: Instance) -> Option<bool> {
        // A sole assignment RHS is a written row but it is not an
        // output and cannot turn the enclosing body into a member reference.
        if arena.only(arena.body(id).output).is_none() {
            return Some(false);
        }
        let Some(row) = self.summary(id).row else {
            return Some(false);
        };
        let Term::Dot { receiver, .. } = arena.expr(row).term else {
            return Some(false);
        };
        let head = path_head(arena, receiver);
        match arena.expr(head).term {
            Term::Parameter(_) => return Some(true),
            Term::Read(_) => match self.reference(head).resolution {
                Resolution::Parameter(owner) => return Some(owner.0 != id.0),
                Resolution::Pending | Resolution::Present => return None,
                Resolution::Direct(_) | Resolution::Opened(_, _) => {}
                Resolution::Missing | Resolution::Unused | Resolution::Ambiguous(_) => {
                    return Some(false);
                }
            },
            Term::Block(_) => {}
            Term::Dot { .. }
            | Term::Grace(..)
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Hole
            | Term::Capture(_)
            | Term::List(_)
            | Term::Call(..)
            | Term::Select(..)
            | Term::Spread(..)
            | Term::Unary(..)
            | Term::Binary(..)
            | Term::Comparison(..) => return Some(false),
        }
        if self.reference(receiver).non_runtime {
            return Some(false);
        }
        match self.reference(receiver).receiver {
            Namespace::Runtime(_) => Some(true),
            Namespace::Pending => None,
            Namespace::Value | Namespace::Failure | Namespace::Known(_) => Some(false),
        }
    }

    /// The nearest body on a path whose declaration is known.
    pub(super) fn stop(&self, arena: &Graph, row: Node) -> Option<Stop> {
        let mut node = plain(arena, row);
        let mut step = None;
        loop {
            if let Some(body) = self.known(arena, node) {
                return Some(Stop { body, step });
            }
            if let Term::Dot {
                receiver,
                arguments: None,
                ..
            } = arena.expr(node).term
            {
                step = Some(node);
                node = plain(arena, receiver);
            } else {
                return None;
            }
        }
    }

    fn extent(&self, arena: &Graph, id: Instance, row: Node, changes: &mut Changes) -> Extent {
        let Some(stop) = self.stop(arena, row) else {
            let head = self.reference(path_head(arena, row)).resolution;
            if matches!(head, Resolution::Pending | Resolution::Present) {
                return Extent::Waiting;
            }
            return Extent::Ends;
        };
        let s = self.summary(id);
        if s.has_input {
            return Extent::Ends;
        }
        if !s.complete {
            return Extent::Waiting;
        }
        match self.summary(stop.body).extent {
            Extent::Waiting => {
                changes.wait(stop.body);
                Extent::Waiting
            }
            Extent::Endless => Extent::Endless,
            Extent::Ends => {
                if let Some(step) = stop.step
                    && matches!(self.reference(step).route, Route::Pending)
                {
                    Extent::Waiting
                } else {
                    Extent::Ends
                }
            }
        }
    }

    /// The link of a path whose receiver only a run knows. Such a path
    /// can still run into a loop of references, which gives it nothing.
    fn runtime_link(&self, arena: &Graph, id: Instance, row: Node) -> Link {
        match self.member_reference(arena, id) {
            None => Link::Pending,
            Some(false) => Link::Calculation,
            Some(true) => match self.summary(id).extent {
                Extent::Waiting => Link::Pending,
                Extent::Ends => Link::Runtime(row),
                Extent::Endless => Link::Calculation,
            },
        }
    }

    pub(super) fn successor(&self, arena: &Graph, id: Instance, row: Node) -> Link {
        if self.summary(id).returned {
            if let Term::Dot { member, .. } = arena.expr(row).term
                && member.0 == self.prelude.algorithm.0
            {
                return Link::Runtime(row);
            }
            return Link::Calculation;
        }
        if let Some(target) = self.known(arena, row) {
            return Link::Target(target);
        }
        let fact = self.reference(row);
        if matches!(arena.expr(row).term, Term::Dot { .. }) {
            return match fact.route {
                Route::Pending => Link::Pending,
                Route::Declared(m) => Link::Target(arena.property(m).body),
                Route::Intrinsic(_, Intrinsic::Algorithm) => Link::Runtime(row),
                Route::Extension(Miss::May) | Route::Intrinsic(Miss::May, _) => {
                    self.runtime_link(arena, id, row)
                }
                Route::BranchOnly(_)
                | Route::Failure
                | Route::Extension(Miss::Always)
                | Route::Intrinsic(Miss::Always, _) => Link::Calculation,
            };
        }
        match fact.resolution {
            Resolution::Parameter(_) => Link::Runtime(row),
            Resolution::Present | Resolution::Pending => Link::Pending,
            Resolution::Direct(m) | Resolution::Opened(_, m) => {
                Link::Target(arena.property(m).body)
            }
            Resolution::Missing | Resolution::Unused | Resolution::Ambiguous(_) => {
                Link::Calculation
            }
        }
    }

    // A lower stratum can refute a cycle without choosing an edge.
    // Ineligibility has no successor. If the ungated successor also
    // has no cycle, both alternatives agree.
    fn cycle_alternatives(
        &self,
        arena: &Graph,
        id: Instance,
        row: Node,
        changes: &mut Changes,
    ) -> Endpoint {
        match self.successor(arena, id, row) {
            Link::Calculation | Link::Runtime(_) => Endpoint::Body(id),
            Link::Target(target) => match self.summary(target).endpoint {
                Endpoint::Refused => Endpoint::Pending,
                Endpoint::Pending => {
                    changes.wait(target);
                    Endpoint::Pending
                }
                Endpoint::Body(_) | Endpoint::Runtime(_) => Endpoint::Body(id),
            },
            Link::Pending => Endpoint::Pending,
        }
    }

    /// The written reference that names a callable. A callable that this
    /// operation does not complete has a separate list for each spelling.
    /// Its identity does not depend on the spelling. Completion reads the
    /// last of several declarations with one name. An alias on the way
    /// still leads to the first.
    pub(crate) fn completed_naming(&self, arena: &Graph, n: Node) -> Option<Node> {
        if let Resolution::Direct(first) = self.reference(n).resolution {
            return self.named_by(arena, n, self.recovered_member(arena, first));
        }
        self.naming(arena, n)
    }

    fn naming(&self, arena: &Graph, n: Node) -> Option<Node> {
        let r = self.reference(n);
        if let Some(m) = r.resolution.member() {
            return self.named_by(arena, n, m);
        }
        if let Route::Declared(m) = r.route {
            return self.named_by(arena, n, m);
        }
        None
    }

    fn named_by(&self, arena: &Graph, n: Node, m: Member) -> Option<Node> {
        let target = self.summary(arena.property(m).body);
        if target.naming.is_some() {
            return target.naming;
        }
        Some(n)
    }

    pub(super) fn set_endpoint(&mut self, arena: &Graph, id: Instance, row: Node, end: Endpoint) {
        if let Endpoint::Body(target) = end
            && target.0 != id.0
        {
            self.edit(id).naming = self.naming(arena, row);
        }
        self.edit(id).endpoint = end;
    }

    fn destination(
        &self,
        arena: &Graph,
        id: Instance,
        row: Node,
        formation: bool,
        changes: &mut Changes,
    ) -> Endpoint {
        let s = self.summary(id);
        if formation {
            if s.hoisted {
                return Endpoint::Body(id);
            }
            match s.guard {
                Gate::Refuse => return Endpoint::Refused,
                Gate::Waiting => return Endpoint::Pending,
                Gate::Allow => {}
            }
        }
        match s.link {
            Link::Pending => {
                if formation {
                    Endpoint::Pending
                } else {
                    self.cycle_alternatives(arena, id, row, changes)
                }
            }
            Link::Calculation => Endpoint::Body(id),
            Link::Runtime(_) => Endpoint::Runtime(id),
            Link::Target(target) => {
                let end = self.summary(target).endpoint;
                match end {
                    Endpoint::Pending => {
                        changes.wait(target);
                        Endpoint::Pending
                    }
                    Endpoint::Refused if formation => Endpoint::Body(target),
                    Endpoint::Refused | Endpoint::Body(_) | Endpoint::Runtime(_) => end,
                }
            }
        }
    }

    /// Detection has removed the marker. Only now may this row provide
    /// a target for publication. The signature equations keep the raw
    /// endpoint, so this cannot insert a call in an unselected clause.
    fn recovered_marker(&self, arena: &Graph, id: Instance, row: Node) -> (Link, Endpoint) {
        let first = self.successor(arena, id, row);
        let mut at = id;
        let mut next = first;
        let mut seen = super::Index::new();
        loop {
            if !seen.insert(at.0, 0, ()) {
                return (Link::Calculation, Endpoint::Refused);
            }
            match next {
                Link::Runtime(_) => return (first, Endpoint::Runtime(at)),
                Link::Calculation => return (first, Endpoint::Body(at)),
                Link::Pending => return (first, Endpoint::Pending),
                Link::Target(target) => {
                    let end = self.summary(target).endpoint;
                    let Endpoint::Body(body) = end else {
                        return (first, end);
                    };
                    let s = self.summary(body);
                    if s.held_marker
                        && !s.has_input
                        && let Some(n) = s.row
                    {
                        at = body;
                        next = self.successor(arena, body, n);
                    } else {
                        return (first, end);
                    }
                }
            }
        }
    }

    /// The transport that alias formation reads from the detected row.
    /// The equations stop at a body whose receiver leads back to it. Its
    /// row still names a callable that the run supplies.
    pub(crate) fn formation(&self, arena: &Graph, id: Instance) -> (Link, Endpoint) {
        let s = self.summary(id);
        if s.hoisted {
            return (Link::Calculation, Endpoint::Body(id));
        }
        if s.held_marker
            && !s.has_input
            && let Some(row) = s.row
        {
            return self.recovered_marker(arena, id, row);
        }
        if let Some(row) = s.row
            && !s.has_input
            && self.runtime_row(arena, row, matches!(s.link, Link::Pending))
        {
            return (Link::Runtime(row), Endpoint::Runtime(id));
        }
        (s.link, s.endpoint)
    }

    fn parameter(&self, arena: &Graph, n: Node) -> bool {
        matches!(arena.expr(n).term, Term::Parameter(_))
            || matches!(self.reference(n).resolution, Resolution::Parameter(_))
    }

    // A module can still decide the names of a waiting clause. Its
    // provisional view completes the row as it stands. An undecided edge
    // is a run-time reference there, and an undecided name is none.
    fn runtime_row(&self, arena: &Graph, row: Node, waiting: bool) -> bool {
        let head = path_head(arena, row);
        if self.parameter(arena, head) {
            return true;
        }
        let Term::Dot { member, .. } = arena.expr(row).term else {
            return false;
        };
        let algorithm = member.0 == self.prelude.algorithm.0;
        let named = matches!(arena.expr(head).term, Term::Read(_) | Term::Block(_));
        match self.reference(row).route {
            Route::Pending => waiting && (algorithm || named),
            Route::Extension(Miss::May) | Route::Intrinsic(Miss::May, _) => algorithm || named,
            Route::Intrinsic(Miss::Always, _) => algorithm,
            Route::Extension(Miss::Always)
            | Route::Declared(_)
            | Route::BranchOnly(_)
            | Route::Failure => false,
        }
    }

    /// The lone name or path of an alias candidate, without a marker.
    pub(crate) fn lone(&self, id: Instance) -> Option<Node> {
        self.summary(id).row
    }

    // The Q3 receiver of an argumentless Algorithm link remains
    // conditional through selection, even on a failed head. That head
    // cannot itself publish an alias.
    fn conditional_receiver(&self, arena: &Graph, id: Instance) -> bool {
        let s = self.summary(id);
        if s.has_input {
            return false;
        }
        let Some(row) = s.row else {
            return false;
        };
        let Term::Dot { member, .. } = arena.expr(row).term else {
            return false;
        };
        member.0 == self.prelude.algorithm.0
            && matches!(
                self.reference(row).route,
                Route::Failure | Route::BranchOnly(_)
            )
    }

    fn structural(&self, arena: &Graph, id: Instance, changes: &mut Changes) -> Namespace {
        let s = self.summary(id);
        if s.returned && !matches!(s.link, Link::Runtime(_)) {
            return Namespace::Known(id);
        }
        match s.guard {
            Gate::Waiting => Namespace::Pending,
            Gate::Refuse => Namespace::Known(id),
            Gate::Allow => match s.link {
                Link::Pending => Namespace::Pending,
                Link::Calculation => {
                    if self.conditional_receiver(arena, id) {
                        Namespace::Runtime(Some(id))
                    } else {
                        Namespace::Known(id)
                    }
                }
                Link::Runtime(_) => Namespace::Runtime(Some(id)),
                Link::Target(target) => changes.observe(target, self.summary(target).surface),
            },
        }
    }

    pub(super) fn transport(
        &mut self,
        arena: &Graph,
        id: Instance,
        formation: bool,
        changes: &mut Changes,
    ) {
        let Some(row) = self.summary(id).row else {
            return;
        };
        if matches!(self.summary(id).extent, Extent::Waiting) {
            let extent = self.extent(arena, id, row, changes);
            if !matches!(extent, Extent::Waiting) {
                self.edit(id).extent = extent;
                changes.changed = true;
            }
        }
        if matches!(self.summary(id).link, Link::Pending) {
            let next = if self.summary(id).has_input {
                Link::Calculation
            } else if self.summary(id).complete {
                self.successor(arena, id, row)
            } else {
                Link::Pending
            };
            if !matches!(next, Link::Pending) {
                self.edit(id).link = next;
                changes.changed = true;
            }
        }
        if matches!(self.summary(id).endpoint, Endpoint::Pending) {
            let end = self.destination(arena, id, row, formation, changes);
            if !matches!(end, Endpoint::Pending) {
                self.set_endpoint(arena, id, row, end);
                changes.changed = true;
            }
        }
        // Braced carriers already have structure at the bottom.
        if matches!(self.summary(id).surface, Namespace::Pending) {
            let surface = self.structural(arena, id, changes);
            if !matches!(surface, Namespace::Pending) {
                self.edit(id).surface = surface;
                changes.changed = true;
            }
        }
    }
}

/// Structural queries look through Grace. The fixed-verdict check for
/// a written reference also needs the head before marker removal.
pub(super) fn path_head(arena: &Graph, from: Node) -> Node {
    head(arena, from, true)
}

pub(super) fn head(arena: &Graph, from: Node, skip_grace: bool) -> Node {
    let mut head = if skip_grace { plain(arena, from) } else { from };
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = arena.expr(head).term
    {
        head = if skip_grace {
            plain(arena, receiver)
        } else {
            receiver
        };
    }
    head
}
