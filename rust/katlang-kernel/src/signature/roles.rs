//! The one [lifting role][law] walk. Roles are local to the immediate
//! consumer. A selection guard belongs to that read only. A compound
//! expression in a guarded or neutral slot supplies its own child roles.
//! conformance: formula-lifting-follows-the-consumers-role,
//! hunt-forwarding-closed-list-without-source-is-a-demand.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-unified-formula-lifting-law-september-30-2026

mod markers;
mod potential;
use super::equations::{closed, projected};
use super::shapes::requires;
use super::{
    Contract, Definition, Endpoint, Facts, Graph, Ingress, Instance, Key, Map, Member, Meter, Miss,
    Namespace, Node, Patterns, Pending, Role, Route, Rows, Scopes, Selection, System,
};
use crate::graph::Term;
use crate::walk;

#[derive(Clone, Copy)]
pub(crate) struct References<'a> {
    pub(crate) scopes: &'a Scopes,
    pub(crate) facts: &'a Facts,
    pub(crate) map: &'a Map,
}

fn bare(term: Term) -> bool {
    matches!(
        term,
        Term::Read(_)
            | Term::Dot {
                arguments: None,
                ..
            }
    )
}

pub(super) fn invocation(facts: &Facts, body: Instance) -> Option<Instance> {
    match facts.summary(body).endpoint {
        Endpoint::Body(id) | Endpoint::Runtime(id) => Some(id),
        Endpoint::Refused => Some(body),
        Endpoint::Pending => None,
    }
}

impl References<'_> {
    pub(crate) fn member(&self, arena: &Graph, n: Node) -> Option<Member> {
        if let Some(raw) = self.map.source(n) {
            let at = self.facts.reference(raw);
            if matches!(arena.expr(n).term, Term::Read(_)) {
                if let crate::structure::Resolution::Direct(m) = at.resolution {
                    return Some(self.facts.recovered_member(arena, m));
                }
                return at.resolution.member();
            }
            if matches!(arena.expr(n).term, Term::Dot { .. })
                && let Route::Declared(m) = at.route
            {
                return Some(m);
            }
        }
        None
    }

    /// The module directive has a signature but no callable, so its own
    /// name reads nothing. A property whose row is that name forwards
    /// the signature.
    fn callable(&self, arena: &Graph, n: Node) -> Option<Instance> {
        if let Some(m) = self.member(arena, n)
            && m.0 != self.facts.prelude.directive.0
        {
            return invocation(self.facts, arena.property(m).body);
        }
        None
    }

    /// The callee that the structural queries read. They take the first
    /// of several declarations with one name.
    fn first(&self, arena: &Graph, n: Node) -> Option<Instance> {
        if let Some(raw) = self.map.source(n)
            && let Some(m) = self.facts.reference(raw).resolution.member()
        {
            return invocation(self.facts, arena.property(m).body);
        }
        None
    }

    pub(super) fn row_role(&self, arena: &Graph, id: Instance, n: Node) -> Role {
        if !bare(arena.expr(n).term) {
            return Role::Value;
        }
        let level = self.scopes.level(id);
        if matches!(level.ingress, Some(Ingress::Root)) {
            if self.callable(arena, n).is_some()
                && let Some(raw) = self.map.source(n)
                && let Some(site) = self.scopes.site(raw)
                && site.container.0 == id.0
            {
                return Role::Callable;
            }
        } else if level.written.len() == 1 && arena.only(arena.body(id).output).is_some() {
            return Role::Callable;
        }
        Role::Value
    }

    // Completion reads the last of several declarations with one name.
    // A member path still selects the first.
    fn redeclared(&self, arena: &Graph, callee: Node) -> Option<Namespace> {
        if matches!(arena.expr(callee).term, Term::Read(_))
            && let crate::structure::Resolution::Direct(m) = self.facts.reference(callee).resolution
        {
            let last = self.facts.recovered_member(arena, m);
            if last.0 != m.0 {
                return Some(self.facts.summary(arena.property(last).body).surface);
            }
        }
        None
    }

    fn structure(&self, arena: &Graph, callee: Node) -> Namespace {
        if let Some(last) = self.redeclared(arena, callee) {
            return last;
        }
        self.facts.callee_structure(arena, callee)
    }

    /// A marked argument can be a written call before lifting. An
    /// argumentless extension invokes its fallback. A bare member stays
    /// a reference even while its callable is undecided.
    fn marked_call(&self, arena: &Graph, n: Node) -> bool {
        !bare(arena.expr(n).term) || self.member(arena, n).is_none()
    }

    /// The declaration whose output marker a call obeys.
    fn declaration(&self, arena: &Graph, callee: Node) -> Option<Member> {
        self.facts
            .declaration(self.scopes, self.structure(arena, callee))
    }

    fn marker_of(&self, arena: &Graph, n: Node) -> Option<Member> {
        if let Some(raw) = self.map.source(n) {
            let callee = if bare(arena.expr(n).term)
                && self.facts.reference(raw).lowered.is_none()
                && self.member(arena, n).is_some()
            {
                Some(crate::structure::plain(arena, raw))
            } else {
                self.facts.invoked(arena, raw)
            };
            if let Some(f) = callee
                && let Some(m) = self.declaration(arena, f)
                && arena.property(m).marker.is_some()
            {
                return Some(m);
            }
        }
        None
    }

    fn route(&self, n: Node) -> Route {
        if let Some(raw) = self.map.source(n) {
            return self.facts.reference(raw).route;
        }
        Route::Pending
    }

    /// Whether nothing decides the body that a call of a name or path
    /// invokes. It rests on an inference that waits for a module.
    fn undecided(&self, arena: &Graph, n: Node) -> bool {
        if let Some(m) = self.member(arena, n)
            && m.0 != self.facts.prelude.directive.0
        {
            let end = self.facts.summary(arena.property(m).body).endpoint;
            return matches!(end, Endpoint::Pending);
        }
        false
    }

    /// Whether a value reference or a callee stays as it is written, since
    /// its callable is undecided.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form names no callable itself"
    )]
    pub(crate) fn waits(&self, arena: &Graph, n: Node, slot: Role) -> bool {
        match arena.expr(n).term {
            Term::Read(_) => {
                if matches!(slot, Role::Callable) {
                    return false;
                }
                self.undecided(arena, n)
            }
            Term::Call(function, _) => self.undecided(arena, function),
            Term::Dot {
                arguments,
                fallback,
                ..
            } => {
                if matches!(self.route(n), Route::Extension(_)) {
                    return self.undecided(arena, fallback);
                }
                if matches!(slot, Role::Callable) && arguments.is_none() {
                    return false;
                }
                self.undecided(arena, n)
            }
            _ => false,
        }
    }
}

#[expect(
    clippy::question_mark,
    reason = "K2: propagation stays explicit for the extraction"
)]
fn link_guard(
    arena: &Graph,
    system: &System,
    facts: &Facts,
    map: &Map,
    start: Node,
) -> Option<Key> {
    let mut current = start;
    loop {
        let Some(raw) = map.source(current) else {
            return None;
        };
        if let Namespace::Runtime(Some(id)) = facts.reference(raw).receiver
            && let Some(link) = system.key(id)
            && system.equation(link).link
        {
            return Some(link);
        }
        if let Term::Dot {
            receiver,
            arguments: None,
            ..
        } = arena.expr(current).term
            && matches!(
                facts.reference(raw).route,
                Route::Extension(Miss::May) | Route::Intrinsic(Miss::May, _)
            )
        {
            current = receiver;
        } else {
            return None;
        }
    }
}

#[derive(Clone, Copy)]
enum Slots {
    Values,
    Callback,
    Loop,
    Neutral,
}

fn slots(arena: &Graph, callee: Option<Instance>) -> Slots {
    let Some(id) = callee else {
        return Slots::Neutral;
    };
    match arena.body(id).kind {
        Definition::Native(Contract::Callback) => Slots::Callback,
        Definition::Native(Contract::Loop) => Slots::Loop,
        Definition::Native(Contract::Math | Contract::Host | Contract::Values)
        | Definition::Family => Slots::Values,
        Definition::Native(Contract::Namespace | Contract::Load)
        | Definition::Written
        | Definition::Inferred
        | Definition::Alias { .. }
        | Definition::Branch => Slots::Neutral,
    }
}

fn position(kind: Slots, index: usize, known: bool) -> bool {
    match kind {
        Slots::Values => true,
        Slots::Callback => known && index != 1,
        Slots::Loop => known && index != 0,
        Slots::Neutral => false,
    }
}

fn role(value: bool, guard: Option<Key>) -> Role {
    if !value {
        Role::Callable
    } else if let Some(key) = guard {
        Role::Guarded(key)
    } else {
        Role::Value
    }
}

#[derive(Clone, Copy)]
struct Argument {
    kind: Slots,
    guard: Option<Key>,
    known: bool,
    index: usize,
}

#[derive(Clone, Copy)]
enum Step {
    Visit(Node, Role),
    Children(Node, usize),
    Slot(Rows, usize, Argument),
}

/// The roles that a dot edge gives. A link guards an edge whose miss its
/// selected class decides. The miss is then `decisive` when it gives the
/// receiver or an argument a value role.
#[derive(Clone, Copy)]
struct Edge {
    receiver: Role,
    args: Argument,
    guard: Option<Key>,
    decisive: bool,
}

fn arguments(kind: Slots, guard: Option<Key>, index: usize, known: bool) -> Argument {
    Argument {
        kind,
        guard,
        known,
        index,
    }
}

fn neutral(guard: Option<Key>) -> Edge {
    Edge {
        receiver: Role::Callable,
        args: arguments(Slots::Neutral, None, 0, true),
        guard,
        decisive: false,
    }
}

fn decisive(arena: &Graph, refs: References<'_>, fallback: Node, args: Option<Rows>) -> bool {
    match slots(arena, refs.first(arena, fallback)) {
        Slots::Values | Slots::Callback => true,
        Slots::Loop => matches!(args, Some(rows) if !arena.bundle_items(rows).is_empty()),
        Slots::Neutral => false,
    }
}

impl Selection {
    /// The equation of a callee that is selected together with its reader.
    /// D2 asks whether this operation can still infer the signature.
    /// Provisional clauses and their enclosing bodies share one operation.
    /// A later materialization inherits the earlier operation's answers.
    fn peer(&self, id: Instance) -> Option<Key> {
        if let Some(k) = self.system.key(id)
            && self.system.current(k)
        {
            return Some(k);
        }
        None
    }

    /// The list of a callee before its reader's unit is selected. Every
    /// other callee already has its final list.
    fn early(&self, id: Instance) -> Option<Patterns> {
        if let Some(k) = self.peer(id) {
            return Some(self.system.equation(k).own);
        }
        self.contract(id)
    }

    /// Whether the closed body around a value reference keeps it a read.
    /// A body asks once for each list.
    fn blocks(&mut self, arena: &Graph, refs: References<'_>, n: Node, meter: &mut Meter) -> bool {
        if let Some(raw) = refs.map.source(n)
            && let Some(place) = refs.scopes.site(raw)
            && closed(arena, place.owner)
            && let Some(id) = refs.callable(arena, n)
            && let Some(ps) = self.contract(id)
            && requires(arena, ps)
        {
            if let Some(&supplied) = self.gates.get(place.owner.0, ps.0) {
                return !supplied;
            }
            let supplied = refs.scopes.supplies(arena, place.owner, ps, meter);
            self.gates.insert(place.owner.0, ps.0, supplied);
            return !supplied;
        }
        false
    }

    /// Whether a marked reference becomes a call before selection ends.
    fn lifts(&mut self, arena: &Graph, refs: References<'_>, n: Node, meter: &mut Meter) -> bool {
        if let Some(raw) = refs.map.source(n)
            && refs.scopes.site(raw).is_some()
            && let Some(id) = refs.callable(arena, n)
            && let Some(ps) = self.early(id)
            && requires(arena, ps)
        {
            return !self.blocks(arena, refs, n, meter);
        }
        false
    }

    fn breaks_positions(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        n: Node,
        slot: Role,
        meter: &mut Meter,
    ) -> bool {
        let term = arena.expr(n).term;
        if matches!(term, Term::Spread(..)) {
            return true;
        }
        if refs.marker_of(arena, n).is_none() {
            return false;
        }
        if refs.marked_call(arena, n) {
            return true;
        }
        if matches!(slot, Role::Callable) {
            return false;
        }
        self.lifts(arena, refs, n, meter)
    }

    /// Whether the positions after a receiver are known. Detection has
    /// turned an edge with a marked call as its receiver into a call. A
    /// call that is left spreads nothing. Neither does the receiver of an
    /// edge that waits for a link.
    fn receiver_known(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        n: Node,
        slot: Role,
        unsure: bool,
        meter: &mut Meter,
    ) -> bool {
        let term = arena.expr(n).term;
        if matches!(term, Term::Spread(..)) {
            return false;
        }
        if unsure || !bare(term) || refs.member(arena, n).is_none() {
            return true;
        }
        !self.breaks_positions(arena, refs, n, slot, meter)
    }

    fn edge(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        n: Node,
        receiver: Node,
        call: (Node, Option<Rows>),
        meter: &mut Meter,
    ) -> Edge {
        let (fallback, args) = call;
        let route = refs.route(n);
        let unsure = matches!(
            route,
            Route::Extension(Miss::May) | Route::Intrinsic(Miss::May, _)
        );
        let guard = if unsure {
            link_guard(arena, &self.system, refs.facts, refs.map, receiver)
        } else {
            None
        };
        if unsure && guard.is_none() {
            return neutral(None);
        }
        match route {
            Route::Declared(_) => Edge {
                receiver: Role::Callable,
                args: arguments(slots(arena, refs.callable(arena, n)), None, 0, true),
                guard: None,
                decisive: false,
            },
            Route::Extension(_) => {
                if unsure && !decisive(arena, refs, fallback, args) {
                    return neutral(guard);
                }
                let kind = slots(arena, refs.callable(arena, fallback));
                let input = role(position(kind, 0, true), guard);
                let known = self.receiver_known(arena, refs, receiver, input, unsure, meter);
                Edge {
                    receiver: input,
                    args: arguments(kind, guard, 1, known),
                    guard,
                    decisive: true,
                }
            }
            Route::Intrinsic(_, _) => Edge {
                receiver: role(true, guard),
                args: arguments(Slots::Neutral, None, 0, true),
                guard,
                decisive: true,
            },
            Route::Failure | Route::BranchOnly(_) | Route::Pending => neutral(None),
        }
    }

    fn visit(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        n: Node,
        slot: Role,
        stack: &mut Pending<Step>,
        meter: &mut Meter,
    ) {
        let term = arena.expr(n).term;
        let mut blocked = false;
        if bare(term) && !matches!(slot, Role::Callable) {
            blocked = self.blocks(arena, refs, n, meter);
        }
        let here = self.system.at(n);
        here.role = slot;
        here.blocked = blocked;
        here.marker = refs.marker_of(arena, n);
        if bare(term) {
            here.callee = refs.callable(arena, n);
        }
        match term {
            Term::Read(_)
            | Term::Hole
            | Term::Parameter(_)
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Block(_) => {}
            Term::Call(function, args) => {
                let kind = slots(arena, refs.callable(arena, function));
                stack.push(Step::Slot(args, 0, arguments(kind, None, 0, true)));
                stack.push(Step::Visit(function, Role::Callable));
            }
            Term::Dot {
                receiver,
                fallback,
                arguments: args,
                ..
            } => {
                let edge = self.edge(arena, refs, n, receiver, (fallback, args), meter);
                let here = self.system.at(n);
                here.miss_guard = edge.guard;
                here.decisive = edge.decisive;
                if let Some(list) = args {
                    stack.push(Step::Slot(list, 0, edge.args));
                }
                stack.push(Step::Visit(fallback, Role::Callable));
                stack.push(Step::Visit(receiver, edge.receiver));
            }
            Term::Grace(inner, _, _) => stack.push(Step::Visit(inner, slot)),
            Term::List(_)
            | Term::Capture(_)
            | Term::Select(..)
            | Term::Comparison(..)
            | Term::Unary(..)
            | Term::Binary(..)
            | Term::Spread(..) => stack.push(Step::Children(n, 0)),
        }
    }

    pub(super) fn walk(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        start: (Node, Role),
        order: &mut Vec<Node>,
        meter: &mut Meter,
    ) {
        let mut pending = Pending::new();
        pending.push(Step::Visit(start.0, start.1));
        while let Some(&step) = pending.pop() {
            match step {
                Step::Visit(n, mode) => {
                    order.push(n);
                    self.visit(arena, around, n, mode, &mut pending, meter);
                }
                Step::Children(n, i) => {
                    if let Some((child, _)) = walk::child(arena, arena.expr(n).term, i) {
                        pending.push(Step::Children(n, i.saturating_add(1)));
                        pending.push(Step::Visit(child, Role::Value));
                    }
                }
                Step::Slot(list, i, arg) => {
                    if let Some(&n) = arena.bundle_items(list).get(i) {
                        let mode = role(position(arg.kind, arg.index, arg.known), arg.guard);
                        let known =
                            arg.known && !self.breaks_positions(arena, around, n, mode, meter);
                        let next =
                            arguments(arg.kind, arg.guard, arg.index.saturating_add(1), known);
                        pending.push(Step::Slot(list, i.saturating_add(1), next));
                        pending.push(Step::Visit(n, mode));
                    }
                }
            }
        }
    }
}
