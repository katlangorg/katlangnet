//! Apply the selected [formula lifting][law] decisions. One argument
//! bundle can serve calls in several bodies. Its binding is always read
//! in the consuming owner, never cached on the generated expression.
//! conformance: hunt-lifting-cycle-settles-as-one-signature,
//! hunt-output-spread-zero-supply-call-spreads, hunt-output-spread-bare-read-is-one-value.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#formula-lifting-is-by-binding-name-september-2026

#![warn(clippy::arithmetic_side_effects)]

mod forward;
pub use forward::{Fault, Missing, Omission, Problem};

use crate::budget::Meter;
use crate::catalog::{Catalog, Key, Table};
use crate::graph::{
    Definition, Graph, Instance, Mode, Name, Node, PatternKind, Patterns, Rows, Term,
};
use crate::overlay::{Map, Origin};
use crate::scope::{Chain, Declaration, Index, Scopes};
use crate::signature::{Demand, Form, Selection};
use crate::structure::{Endpoint, Facts, Intrinsic, Link, Miss, Route};
use crate::walk::{PatternWalk, Pending, Position};

#[derive(Clone, Copy)]
pub struct Application {
    pub owner: Instance,
    pub demand: Demand,
    pub call: Node,
    pub arguments: Rows,
    pub forwarding: bool,
}

#[derive(Clone, Copy)]
pub struct Source {
    pub owner: Instance,
    pub mode: Mode,
}

pub struct Rewrites {
    pub applications: Vec<Application>,
    pub complete: bool,
    /// The first interrupted body and, on entry, the number of nodes
    /// still pending at the front of its reverse walk.
    pub(crate) stopped: Option<(Instance, Option<usize>)>,
    pub issues: Vec<Fault>,
    omissions: Vec<Omission>,
    ordinary: Index<forward::Ordinary>,
    lifted: Index<Source>,
    /// The arguments that one body gives to one callee list.
    arranged: Table<Rows>,
    calls: Catalog,
    bundles: Vec<Rows>,
}

fn generated(arena: &mut Graph, map: &mut Map, term: Term, origin: Origin) -> Node {
    let n = arena.expression(term, None);
    map.associate(n, origin);
    n
}

fn put(arena: &mut Graph, container: Rows, n: Node) {
    if let Some(items) = arena.rows.get_mut(container.0) {
        items.push(n);
    }
}

fn group(arena: &mut Graph, map: &mut Map, items: Rows, list: bool) -> Node {
    if list {
        return generated(arena, map, Term::List(items), Origin::Rebuilt);
    }
    if arena.bundle_items(items).is_empty() {
        return generated(arena, map, Term::Empty, Origin::Rebuilt);
    }
    if let Some(n) = arena.only(items)
        && !matches!(arena.expr(n).term, Term::Spread(..))
    {
        return n;
    }
    generated(arena, map, Term::Capture(items), Origin::Rebuilt)
}

#[derive(Clone, Copy)]
enum Step {
    Item(Patterns, usize, Rows),
    Close(Rows, Rows, bool),
}

struct Builder {
    source: Index<Source>,
    key: Key,
    /// The names that the key has already.
    ordinary: Index<()>,
    work: Pending<Step>,
    /// Forwarding rebuilds a nested pattern of the body itself. Each
    /// binder there supplies its own occurrence.
    own: bool,
}

impl Builder {
    fn new(own: bool) -> Self {
        let key = Key::new();
        Self {
            key,
            source: Index::new(),
            ordinary: Index::new(),
            work: Pending::new(),
            own,
        }
    }

    fn emit(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        kind: PatternKind,
        own: bool,
        parent: Rows,
    ) {
        match kind {
            PatternKind::Bind(b) => {
                // A collecting destination with no supplier takes the
                // empty slice, contributing no written argument.
                let slot = if own { 1 } else { 0 };
                let Some(&src) = self.source.get(b.name.0, slot) else {
                    return;
                };
                let origin = Origin::Forwarding(b.name);
                let mut n = generated(arena, map, Term::Parameter(b.name), origin);
                if matches!(b.mode, Mode::Collecting)
                    && (own || matches!(src.mode, Mode::Collecting))
                {
                    n = generated(arena, map, Term::Spread(n, None), origin);
                }
                put(arena, parent, n);
            }
            PatternKind::Sequence(items)
            | PatternKind::List(items)
            | PatternKind::Unpack(items) => {
                let children = arena.bundle(Vec::new());
                self.work.push(Step::Close(
                    children,
                    parent,
                    !matches!(kind, PatternKind::Sequence(_)),
                ));
                self.work.push(Step::Item(items, 0, children));
            }
            PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {}
        }
    }

    fn build(&mut self, arena: &mut Graph, map: &mut Map, patterns: Patterns) -> Rows {
        self.part(arena, map, patterns, 0, arena.items(patterns).len())
    }

    fn part(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        patterns: Patterns,
        from: usize,
        until: usize,
    ) -> Rows {
        let output = arena.bundle(Vec::new());
        self.work.push(Step::Item(patterns, from, output));
        while let Some(&next) = self.work.pop() {
            match next {
                Step::Item(list, i, parent) => {
                    if (list.0 != patterns.0 || i < until)
                        && let Some(&p) = arena.items(list).get(i)
                    {
                        self.work
                            .push(Step::Item(list, i.saturating_add(1), parent));
                        self.emit(arena, map, p.kind, self.own && list.0 != patterns.0, parent);
                    }
                }
                Step::Close(children, parent, list) => {
                    let rebuilt = group(arena, map, children, list);
                    put(arena, parent, rebuilt);
                }
            }
        }
        output
    }
}

/// The expressions and argument rows of a program.
fn records(arena: &Graph) -> usize {
    arena.nodes.len().saturating_add(arena.rows.len())
}

fn invoke(arena: &mut Graph, map: &mut Map, n: Node, arguments: Rows) -> Node {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other callee takes a written call"
    )]
    let term = match arena.expr(n).term {
        Term::Dot {
            receiver,
            member,
            site,
            fallback,
            ..
        } => Term::Dot {
            receiver,
            member,
            site,
            arguments: Some(arguments),
            fallback,
        },
        _ => Term::Call(n, arguments),
    };
    map.from(arena, n, term)
}

impl Rewrites {
    pub(crate) fn empty() -> Self {
        Self {
            applications: Vec::new(),
            complete: false,
            stopped: None,
            issues: Vec::new(),
            omissions: Vec::new(),
            ordinary: Index::new(),
            lifted: Index::new(),
            arranged: Table::new(),
            calls: Catalog::new(),
            bundles: Vec::new(),
        }
    }

    /// Each name of a lifted list counts once for each body with that list.
    fn install(&mut self, arena: &mut Graph, choices: &Selection, id: Instance, meter: &mut Meter) {
        if let Some(k) = choices.system.key(id)
            && let Some(plan) = choices.plans.get(k.0)
        {
            let ps = plan.parameters;
            arena.edit(id).parameters = ps;
            if plan.own.0 != ps.0 {
                let mut cursor = PatternWalk::start(ps);
                while let Some(p) = cursor.next(arena) {
                    if let PatternKind::Bind(b) = p.kind
                        && self.lifted.get(id.0, b.name.0).is_none()
                        && meter.allocate(1)
                    {
                        self.lifted.insert(
                            id.0,
                            b.name.0,
                            Source {
                                owner: id,
                                mode: b.mode,
                            },
                        );
                    }
                }
            }
        }
    }

    /// The current body's final signature is available. An enclosing
    /// signature contributes bindings from detection only (Q-04).
    pub fn binding(&self, scopes: &Scopes, owner: Instance, name: Name) -> Option<Source> {
        if let Some(&source) = self.lifted.get(owner.0, name.0) {
            return Some(source);
        }
        if let Some(Declaration::Parameter(id, b)) = scopes.select(owner, name, Chain::Lexical) {
            return Some(Source {
                owner: id,
                mode: b.capture.mode,
            });
        }
        None
    }

    fn cached(&self, key: &Key) -> Option<Rows> {
        if let Some(i) = self.calls.find(key)
            && let Some(&list) = self.bundles.get(i)
        {
            return Some(list);
        }
        None
    }

    fn register(&mut self, key: Key, rows: Rows) {
        self.calls.intern(key);
        self.bundles.push(rows);
    }

    fn suffix(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        b: &mut Builder,
        patterns: Patterns,
        t: Form,
    ) -> Rows {
        let key = crate::scope::pair(0, t.shared.0);
        if let Some(rows) = self.cached(&key) {
            return rows;
        }
        let rows = b.part(arena, map, patterns, t.head, arena.items(patterns).len());
        self.register(key, rows);
        rows
    }

    fn composed(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        b: &mut Builder,
        patterns: Patterns,
        t: Form,
    ) -> Rows {
        let first = b.part(arena, map, patterns, 0, t.head);
        let tail = self.suffix(arena, map, b, patterns, t);
        let mut j = 0usize;
        while let Some(&n) = arena.bundle_items(tail).get(j) {
            put(arena, first, n);
            j = j.saturating_add(1);
        }
        first
    }

    fn share(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        mut builder: Builder,
        choices: &Selection,
        owner: Instance,
        d: Demand,
    ) -> Rows {
        // Calls share by the callee's exact list and by its collecting
        // names with an ordinary source. The first body that completes
        // such a call gives the arguments their form. A closed body
        // shares only with itself.
        let mut key = crate::scope::pair(0, d.patterns.0);
        if choices.system.key(owner).is_none() {
            key = crate::scope::pair(1, owner.0);
            key.symbols.push(d.patterns.0);
        }
        if !choices.uniform(d) {
            map.view_key(arena, d.reference, &mut key);
        }
        for &ordinary in builder.key.symbols.iter() {
            key.symbols.push(ordinary);
        }
        if let Some(args) = self.cached(&key) {
            return args;
        }
        let args = if choices.divided(&key)
            && let Some(part) = choices.composed(d.patterns)
        {
            self.composed(arena, map, &mut builder, d.patterns, part)
        } else {
            builder.build(arena, map, d.patterns)
        };
        self.register(key, args);
        args
    }

    /// The call that completes one lifted reference. A body that demands
    /// a list again gives it the arguments of the first call.
    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn demanded(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        scopes: &Scopes,
        choices: &Selection,
        at: (Instance, Node),
        meter: &mut Meter,
    ) -> Option<(Demand, Rows)> {
        let (owner, n) = at;
        let usage = choices.system.usage(n);
        let Some(d) = usage.demand else {
            return None;
        };
        if usage.blocked {
            return None;
        }
        let mut key = crate::scope::pair(owner.0, d.patterns.0);
        if !choices.uniform(d) {
            map.view_key(arena, d.reference, &mut key);
        }
        if !meter.spend(key.symbols.len()) {
            return None;
        }
        if let Some(&rows) = self.arranged.get(&key) {
            return Some((d, rows));
        }
        let Some(b) = self.sources(arena, scopes, owner, d, meter) else {
            return None;
        };
        let rows = self.share(arena, map, b, choices, owner, d);
        self.arranged.insert(key, rows);
        Some((d, rows))
    }

    fn insert_call(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        id: Instance,
        demand: Demand,
        callee: Node,
        arguments: Rows,
    ) -> Node {
        let call = invoke(arena, map, callee, arguments);
        self.applications.push(Application {
            owner: id,
            demand,
            call,
            arguments,
            forwarding: false,
        });
        call
    }

    fn lifted_receiver(
        arena: &mut Graph,
        map: &mut Map,
        choices: &Selection,
        n: Node,
        out: Node,
    ) -> Node {
        let Term::Dot {
            receiver: before, ..
        } = arena.expr(n).term
        else {
            return out;
        };
        let Term::Dot {
            receiver,
            fallback,
            arguments,
            ..
        } = arena.expr(out).term
        else {
            return out;
        };
        if !matches!(map.at(n).route, Route::Extension(Miss::Always)) {
            return out;
        }
        let Some(marker) = choices.system.usage(before).marker else {
            return out;
        };
        // A name or a declared member path. Detection has already decided
        // about a receiver that was written as a call.
        let path = matches!(
            arena.expr(before).term,
            Term::Dot {
                arguments: None,
                ..
            }
        ) && matches!(map.at(before).route, Route::Declared(_));
        if !path && !matches!(arena.expr(before).term, Term::Read(_)) {
            return out;
        }
        if !matches!(
            arena.expr(receiver).term,
            Term::Call(..)
                | Term::Dot {
                    arguments: Some(_),
                    ..
                }
        ) {
            return out;
        }
        let mut slots = Vec::new();
        slots.push(map.spread(arena, receiver, marker));
        if let Some(rows) = arguments {
            for &arg in arena.bundle_items(rows) {
                slots.push(arg);
            }
        }
        let bundle = arena.bundle(slots);
        map.from(arena, out, Term::Call(fallback, bundle))
    }

    fn marked_call(arena: &Graph, map: &Map, out: Node) -> bool {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form is no call"
        )]
        match arena.expr(out).term {
            Term::Call(..)
            | Term::Dot {
                arguments: Some(_), ..
            } => true,
            Term::Dot {
                arguments: None, ..
            } => matches!(map.at(out).route, Route::Extension(Miss::Always)),
            _ => false,
        }
    }

    fn occurrence(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        scopes: &Scopes,
        choices: &Selection,
        at: (Instance, Node),
        meter: &mut Meter,
    ) {
        let (owner, n) = at;
        let before = records(arena);
        let usage = choices.system.usage(n);
        let mut certain = false;
        if let Some(k) = usage.miss_guard
            && choices.value(crate::signature::Role::Guarded(k))
        {
            map.confirm(n);
            certain = usage.decisive;
        }
        let mut out = self.forward(arena, map, scopes, choices, at, meter);
        if out.0 == n.0 {
            out = map.children(arena, n);
        }
        if certain {
            let place = map.at(out);
            let route = match place.route {
                Route::Extension(Miss::May) => Route::Extension(Miss::Always),
                Route::Intrinsic(Miss::May, kind) => Route::Intrinsic(Miss::Always, kind),
                Route::Pending
                | Route::Declared(_)
                | Route::BranchOnly(_)
                | Route::Failure
                | Route::Intrinsic(Miss::Always, _)
                | Route::Extension(Miss::Always) => place.route,
            };
            map.stamp(out, route, place.fallback);
        }
        if let Some((d, args)) = self.demanded(arena, map, scopes, choices, at, meter) {
            out = self.insert_call(arena, map, owner, d, out, args);
        }
        out = Self::lifted_receiver(arena, map, choices, n, out);
        if let Some(marker) = usage.marker
            && Self::marked_call(arena, map, out)
            && let Some(raw) = map.source(n)
            && matches!(
                scopes.position(raw),
                Some(
                    Position::Output(_)
                        | Position::Assignment
                        | Position::Argument(_)
                        | Position::Selector
                        | Position::Expanded
                        | Position::Item
                )
            )
        {
            out = map.spread(arena, out, marker);
        }
        map.replace(n, out);
        // Each new expression and argument row counts. A shared one is free.
        meter.allocate(records(arena).saturating_sub(before));
    }

    fn body(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        scopes: &Scopes,
        choices: &Selection,
        id: Instance,
        meter: &mut Meter,
    ) {
        self.install(arena, choices, id, meter);
        if let Some(order) = choices.system.rows.get(id.0) {
            let mut j = order.len();
            if meter.failure.is_some() {
                self.stopped = Some((id, Some(j)));
            }
            while j > 0 && meter.failure.is_none() {
                j = j.saturating_sub(1);
                if let Some(&n) = order.get(j) {
                    self.occurrence(arena, map, scopes, choices, (id, n), meter);
                    if meter.failure.is_some() {
                        self.stopped = Some((id, Some(j)));
                    }
                }
            }
        }
        let mut previous = id;
        for row in scopes.level(id).written.iter() {
            if row.container.0 != id.0 && previous.0 != row.container.0 {
                map.publish(arena, row.container);
            }
            previous = row.container;
        }
        map.publish(arena, id);
    }
}

/// The run supplies the callable of a body whose detected row is a run-time
/// reference and whose final signature is empty.
fn runtime(arena: &Graph, facts: &Facts, selected: &Selection, end: Endpoint) -> bool {
    match end {
        Endpoint::Body(b) | Endpoint::Runtime(b) => {
            matches!(facts.formation(arena, b), (Link::Runtime(_), _))
                && !matches!(selected.contract(b), Some(ps) if !arena.items(ps).is_empty())
        }
        Endpoint::Pending | Endpoint::Refused => false,
    }
}

/// Completion reads the last of several declarations with one name. The
/// structural queries read the first.
fn completed(arena: &Graph, facts: &Facts, id: Instance, first: Endpoint) -> Endpoint {
    if let Some(row) = facts.lone(id)
        && let crate::structure::Resolution::Direct(m) = facts.reference(row).resolution
    {
        let last = facts.recovered_member(arena, m);
        if last.0 != m.0 {
            return facts.summary(arena.property(last).body).endpoint;
        }
    }
    first
}

/// Whether the run supplies the callable of a completed row. Selection
/// can make its miss certain or lift the head of its path. The row is
/// then an ordinary calculation, although detection left it open.
fn supplied(arena: &Graph, map: &Map, row: Node) -> bool {
    let mut head = row;
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = arena.expr(head).term
    {
        head = receiver;
    }
    let start = arena.expr(head).term;
    if matches!(start, Term::Parameter(_)) {
        return true;
    }
    match map.at(row).route {
        Route::Intrinsic(_, Intrinsic::Algorithm) => true,
        Route::Extension(Miss::May) | Route::Intrinsic(Miss::May, _) => {
            matches!(start, Term::Read(_) | Term::Block(_))
        }
        Route::Extension(Miss::Always)
        | Route::Intrinsic(Miss::Always, _)
        | Route::Declared(_)
        | Route::BranchOnly(_)
        | Route::Failure
        | Route::Pending => false,
    }
}

/// The module directive has no callable for a row to transport.
fn directive(arena: &Graph, facts: &Facts, id: Instance) -> bool {
    if let Some(row) = facts.lone(id) {
        let found = facts.reference(crate::structure::plain(arena, row));
        return matches!(found.resolution, crate::structure::Resolution::Direct(m)
            if m.0 == facts.prelude.directive.0);
    }
    false
}

fn alias(arena: &mut Graph, map: &Map, facts: &Facts, selected: &Selection, id: Instance) {
    let (link, end) = facts.formation(arena, id);
    let Some(target) = arena.only(arena.body(id).output) else {
        return;
    };
    let open = match link {
        Link::Target(_) => true,
        Link::Runtime(_) => supplied(arena, map, target),
        Link::Calculation | Link::Pending => false,
    };
    if !open || !arena.items(arena.body(id).parameters).is_empty() {
        return;
    }
    let runtime = runtime(arena, facts, selected, completed(arena, facts, id, end));
    if !runtime && matches!(end, Endpoint::Pending | Endpoint::Refused) {
        return;
    }
    if directive(arena, facts, id) {
        return;
    }
    arena.edit(id).kind = Definition::Alias {
        target,
        reference: crate::structure::unbraced(arena, id),
        runtime,
    };
    arena.edit(id).output = Rows(0);
}

/// Rewrite entries with a prepared plan. The caller decides whether
/// this is the complete operation or only its diagnostic prefix.
pub(crate) fn prepared(
    arena: &mut Graph,
    map: &mut Map,
    scopes: &Scopes,
    facts: &Facts,
    choices: &Selection,
    meter: &mut Meter,
    result: &mut Rewrites,
) {
    for &id in choices.system.order.iter() {
        if !choices.refused(scopes.level(id).region) {
            if !meter.spend(1) {
                result.stopped = Some((id, None));
                break;
            }
            result.body(arena, map, scopes, choices, id, meter);
            alias(arena, map, facts, choices, id);
            if meter.failure.is_some() {
                break;
            }
        }
    }
}

pub(crate) fn apply(
    arena: &mut Graph,
    map: &mut Map,
    scopes: &Scopes,
    facts: &Facts,
    choices: &Selection,
    meter: &mut Meter,
) -> Rewrites {
    let mut result = Rewrites::empty();
    if choices.finished && !choices.refused(0) {
        prepared(arena, map, scopes, facts, choices, meter, &mut result);
        result.complete = meter.failure.is_none();
    }
    result
}
