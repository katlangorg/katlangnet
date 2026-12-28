//! Whether a body [may read a lifted call][law]. This is decided before
//! any signature is known, so it is conservative. A reference that is one
//! value now, but whose signature could still gain a parameter, counts.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#declaration-level-output-spreading

use super::{
    Argument, Facts, Graph, Instance, Key, Map, Meter, Miss, Namespace, Node, Pending, References,
    Route, Rows, Scopes, Selection, Slots, Term, arguments, invocation, position, projected,
    requires, slots,
};
use crate::walk;

struct Entry {
    readers: Vec<Key>,
    possible: bool,
}

pub(super) struct Potential {
    entries: Vec<Entry>,
    work: Pending<Key>,
}

/// The callee that the structural queries read, and whether the run
/// chooses its callable.
fn reading(arena: &Graph, refs: References<'_>, n: Node) -> Option<(Instance, bool)> {
    if let Some(m) = refs.member(arena, n)
        && m.0 == refs.facts.prelude.directive.0
    {
        return None;
    }
    if let Some(raw) = refs.map.source(n) {
        let head = crate::structure::plain(arena, raw);
        return match refs.facts.callee_structure(arena, head) {
            Namespace::Known(id) => paired(refs.facts, id, false),
            Namespace::Runtime(Some(id)) => paired(refs.facts, id, true),
            Namespace::Runtime(None)
            | Namespace::Value
            | Namespace::Failure
            | Namespace::Pending => None,
        };
    }
    None
}

fn paired(facts: &Facts, id: Instance, runtime: bool) -> Option<(Instance, bool)> {
    if let Some(callee) = invocation(facts, id) {
        return Some((callee, runtime));
    }
    None
}

fn kind(arena: &Graph, refs: References<'_>, callee: Node) -> Slots {
    match reading(arena, refs, callee) {
        Some((id, _)) => slots(arena, Some(id)),
        None => Slots::Neutral,
    }
}

#[derive(Clone, Copy)]
enum Step {
    /// Whether the consumer reads the value of the expression.
    Visit(Node, bool),
    Children(Node, usize),
    Slot(Rows, usize, Argument),
}

struct Walk {
    work: Pending<Step>,
    found: Vec<Node>,
}

impl Walk {
    /// A miss that is still open is read as a certain one.
    fn edge(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        n: Node,
        receiver: Node,
        call: (Node, Option<Rows>),
    ) {
        let (fallback, args) = call;
        let mut route = refs.route(n);
        if matches!(route, Route::Pending)
            && let Term::Dot { member, .. } = arena.expr(n).term
        {
            route = refs.facts.miss_route(member, Miss::May);
        }
        let mut value = false;
        let mut input = arguments(Slots::Neutral, None, 0, true);
        match route {
            Route::Extension(_) => {
                let slot = kind(arena, refs, fallback);
                value = position(slot, 0, true);
                let spread = matches!(arena.expr(receiver).term, Term::Spread(..));
                input = arguments(slot, None, 1, !spread);
            }
            Route::Intrinsic(..) => value = true,
            Route::Declared(_) => input = arguments(kind(arena, refs, n), None, 0, true),
            Route::Pending | Route::BranchOnly(_) | Route::Failure => {}
        }
        if let Some(list) = args {
            self.work.push(Step::Slot(list, 0, input));
        }
        self.work.push(Step::Visit(receiver, value));
    }

    fn visit(&mut self, arena: &Graph, refs: References<'_>, n: Node, value: bool) {
        let term = arena.expr(n).term;
        match term {
            Term::Read(_) => {
                if value {
                    self.found.push(n);
                }
            }
            Term::Parameter(_)
            | Term::Hole
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Block(_) => {}
            Term::Call(function, args) => {
                let input = arguments(kind(arena, refs, function), None, 0, true);
                self.work.push(Step::Slot(args, 0, input));
                self.work.push(Step::Visit(function, false));
            }
            Term::Dot {
                receiver,
                fallback,
                arguments: args,
                ..
            } => {
                if value && args.is_none() && matches!(refs.route(n), Route::Declared(_)) {
                    self.found.push(n);
                }
                self.edge(arena, refs, n, receiver, (fallback, args));
            }
            Term::Grace(inner, _, _) => self.work.push(Step::Visit(inner, value)),
            Term::List(_)
            | Term::Capture(_)
            | Term::Select(..)
            | Term::Comparison(..)
            | Term::Unary(..)
            | Term::Binary(..)
            | Term::Spread(..) => self.work.push(Step::Children(n, 0)),
        }
    }

    fn advance(&mut self, arena: &Graph, refs: References<'_>, step: Step) {
        match step {
            Step::Visit(n, value) => self.visit(arena, refs, n, value),
            Step::Children(n, i) => {
                if let Some((child, _)) = walk::child(arena, arena.expr(n).term, i) {
                    self.work.push(Step::Children(n, i.saturating_add(1)));
                    self.work.push(Step::Visit(child, true));
                }
            }
            Step::Slot(list, i, arg) => {
                if let Some(&n) = arena.bundle_items(list).get(i) {
                    let known = arg.known && !matches!(arena.expr(n).term, Term::Spread(..));
                    let next = arguments(arg.kind, None, arg.index.saturating_add(1), known);
                    self.work.push(Step::Slot(list, i.saturating_add(1), next));
                    let value = position(arg.kind, arg.index, arg.known);
                    self.work.push(Step::Visit(n, value));
                }
            }
        }
    }
}

/// The references of one body in a value position, in every written row.
/// The parts of a deconstruction read nothing of their own.
fn demands(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    id: Instance,
    meter: &mut Meter,
) -> Vec<Node> {
    let mut cursor = Walk {
        work: Pending::new(),
        found: Vec::new(),
    };
    if projected(arena, id) {
        return cursor.found;
    }
    let mut i = 0usize;
    while let Some(&row) = scopes.level(id).written.get(i) {
        cursor
            .work
            .push(Step::Visit(map.at(row.value).detected, true));
        i = i.saturating_add(1);
    }
    let refs = References { scopes, facts, map };
    while let Some(&step) = cursor.work.pop() {
        if !meter.spend(1) {
            break;
        }
        cursor.advance(arena, refs, step);
    }
    cursor.found
}

impl Potential {
    fn record(&mut self, key: Key) {
        if let Some(e) = self.entries.get_mut(key.0)
            && !e.possible
        {
            e.possible = true;
            self.work.push(key);
        }
    }

    fn trace(&mut self, reader: Key, source: Key) {
        if let Some(e) = self.entries.get_mut(source.0) {
            e.readers.push(reader);
        }
    }

    fn propagate(&mut self, key: Key) {
        let mut i = 0usize;
        while let Some(e) = self.entries.get(key.0) {
            if let Some(&next) = e.readers.get(i) {
                self.record(next);
                i = i.saturating_add(1);
            } else {
                return;
            }
        }
    }

    fn reference(
        &mut self,
        arena: &Graph,
        choices: &Selection,
        refs: References<'_>,
        key: Key,
        n: Node,
    ) {
        let Some((id, runtime)) = reading(arena, refs, n) else {
            return;
        };
        if let Some(k) = choices.peer(id) {
            if runtime || requires(arena, choices.system.equation(k).own) {
                self.record(key);
            } else {
                self.trace(key, k);
            }
        } else if let Some(ps) = choices.contract(id)
            && requires(arena, ps)
        {
            self.record(key);
        }
    }

    pub(super) fn new(
        arena: &Graph,
        choices: &Selection,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        meter: &mut Meter,
    ) -> Self {
        let mut entries = Vec::new();
        for _eq in choices.system.equations.iter() {
            entries.push(Entry {
                readers: Vec::new(),
                possible: false,
            });
        }
        let mut result = Self {
            entries,
            work: Pending::new(),
        };
        let refs = References { scopes, facts, map };
        let mut i = choices.system.earlier;
        while let Some(eq) = choices.system.equations.get(i) {
            let owner = eq.owner;
            if !choices.refused(scopes.level(owner).region) {
                let found = demands(arena, scopes, facts, map, owner, meter);
                for &n in found.iter() {
                    result.reference(arena, choices, refs, Key(i), n);
                }
            }
            i = i.saturating_add(1);
        }
        while let Some(&k) = result.work.pop() {
            result.propagate(k);
        }
        result
    }

    pub(super) fn possible(&self, key: Key) -> bool {
        if let Some(e) = self.entries.get(key.0) {
            e.possible
        } else {
            false
        }
    }
}
