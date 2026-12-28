//! Publish a transformed source tree. Nodes are immutable. Replacements
//! are keyed by identity, never by structural equality. One pass publishes
//! each bundle at most once per operation on a source region.
//!
//! [law](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee)

#![warn(clippy::arithmetic_side_effects)]

use crate::graph::{Chain, Graph, Instance, Link, Member, Name, Node, Rows, Term};
use crate::scope::Scopes;
use crate::structure::{Facts, Miss, Resolution, Route};

#[derive(Clone, Copy)]
pub enum Origin {
    Written(Node),
    Spread(Member),
    Forwarding(Name),
    Rebuilt,
}

#[derive(Clone, Copy)]
pub struct Place {
    pub origin: Origin,
    pub detected: Node,
    pub rewritten: Node,
    pub route: Route,
    pub confirmed: bool,
    pub fallback: Option<crate::graph::Site>,
}

pub struct Map {
    pub places: Vec<Place>,
    named: crate::scope::Index<Node>,
}

impl Map {
    pub(crate) fn empty() -> Self {
        Self {
            places: Vec::new(),
            named: crate::scope::Index::new(),
        }
    }

    /// Make room for the expressions that the graph has gained. No pass
    /// has changed one of them yet.
    pub(crate) fn extend(&mut self, arena: &Graph) {
        while self.places.len() < arena.nodes.len() {
            let n = Node(self.places.len());
            self.associate(n, Origin::Written(n));
        }
    }

    /// # Panics
    /// The node must belong to this operation.
    pub fn at(&self, n: Node) -> Place {
        let Some(&v) = self.places.get(n.0) else {
            unreachable!("invariant: one place per expression")
        };
        v
    }

    pub(crate) fn associate(&mut self, n: Node, origin: Origin) {
        if n.0 != self.places.len() {
            unreachable!("invariant: newly appended expression")
        }
        self.places.push(Place {
            origin,
            detected: n,
            rewritten: n,
            route: Route::Pending,
            confirmed: false,
            fallback: None,
        });
    }

    fn naming(&self, arena: &Graph, n: Node) -> Option<Term> {
        if let Some(&name) = self.named.get(n.0, 0) {
            let row = crate::structure::plain(arena, name);
            return Some(arena.expr(row).term);
        }
        None
    }

    /// The spelling that names the callee, from its last name back.
    pub(crate) fn view_key(&self, arena: &Graph, n: Node, key: &mut crate::catalog::Key) {
        let mut next = self.naming(arena, n);
        while let Some(term) = next {
            next = None;
            if let Term::Read(name) = term {
                key.symbols.push(1);
                key.symbols.push(name.0);
            } else if let Term::Dot {
                receiver,
                member,
                arguments: None,
                ..
            } = term
            {
                key.symbols.push(1);
                key.symbols.push(member.0);
                let head = crate::structure::plain(arena, receiver);
                next = Some(arena.expr(head).term);
            }
        }
        key.symbols.push(0);
    }

    pub(crate) fn qualified(&self, arena: &Graph, n: Node) -> bool {
        matches!(self.naming(arena, n), Some(Term::Dot { .. }))
    }

    pub(crate) fn confirm(&mut self, n: Node) {
        if let Some(place) = self.places.get_mut(n.0) {
            place.confirmed = true;
        }
    }

    pub(crate) fn replace(&mut self, old: Node, new: Node) {
        let Some(v) = self.places.get_mut(old.0) else {
            unreachable!("invariant: retained expression")
        };
        v.rewritten = new;
    }

    pub(crate) fn output(&self, n: Node) -> Node {
        self.at(n).rewritten
    }

    /// Find a source occurrence. Generated slots have no written spelling.
    /// # Panics
    /// The node must belong to this operation.
    pub fn source(&self, n: Node) -> Option<Node> {
        match self.at(n).origin {
            Origin::Written(from) => Some(from),
            Origin::Spread(_) | Origin::Forwarding(_) | Origin::Rebuilt => None,
        }
    }

    pub(crate) fn stamp(&mut self, n: Node, route: Route, fallback: Option<crate::graph::Site>) {
        if let Some(v) = self.places.get_mut(n.0) {
            v.route = route;
            v.fallback = fallback;
        }
    }

    pub(crate) fn from(&mut self, arena: &mut Graph, n: Node, term: Term) -> Node {
        let mut copy = arena.expr(n);
        copy.term = term;
        let new = Node(arena.nodes.len());
        arena.nodes.push(copy);
        let previous = self.at(n);
        self.associate(new, previous.origin);
        self.stamp(new, previous.route, previous.fallback);
        new
    }

    pub(crate) fn spread(&mut self, arena: &mut Graph, receiver: Node, marker: Member) -> Node {
        let site = arena.expr(receiver).site;
        let new = arena.expression(Term::Spread(receiver, None), site);
        self.associate(new, Origin::Spread(marker));
        new
    }

    fn bundle(&self, arena: &mut Graph, rows: Rows) -> Rows {
        let mut changed = false;
        let mut list = Vec::new();
        for &n in arena.bundle_items(rows) {
            let out = self.output(n);
            if out.0 != n.0 {
                changed = true;
            }
            list.push(out);
        }
        if changed { arena.bundle(list) } else { rows }
    }

    fn comparison(&self, arena: &mut Graph, tail: Chain) -> Chain {
        let mut changed = false;
        let mut list = Vec::new();
        if let Some(links) = arena.links.get(tail.0) {
            for link in links.iter() {
                let out = self.output(link.operand);
                if out.0 != link.operand.0 {
                    changed = true;
                }
                list.push(Link {
                    op: link.op,
                    operand: out,
                });
            }
        }
        if changed {
            let id = Chain(arena.links.len());
            arena.links.push(list);
            id
        } else {
            tail
        }
    }

    // Child mapping leaves the occurrence's own span untouched. The
    // distinction between a rewritten dot and a new call is intentional.
    pub(crate) fn children(&mut self, arena: &mut Graph, n: Node) -> Node {
        let out = match arena.expr(n).term {
            Term::Read(_)
            | Term::Hole
            | Term::Parameter(_)
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Block(_) => return n,
            Term::Grace(inner, _, _) => return self.output(inner),
            Term::List(rows) => Term::List(self.bundle(arena, rows)),
            Term::Capture(rows) => Term::Capture(self.bundle(arena, rows)),
            Term::Unary(op, x) => Term::Unary(op, self.output(x)),
            Term::Binary(op, x, y) => Term::Binary(op, self.output(x), self.output(y)),
            Term::Comparison(first, tail) => {
                Term::Comparison(self.output(first), self.comparison(arena, tail))
            }
            Term::Spread(x, s) => Term::Spread(self.output(x), s),
            Term::Select(x, args) => Term::Select(self.output(x), self.bundle(arena, args)),
            Term::Call(x, args) => Term::Call(self.output(x), self.bundle(arena, args)),
            Term::Dot {
                receiver,
                member,
                site,
                arguments,
                fallback,
            } => {
                let mut slots = None;
                if let Some(args) = arguments {
                    slots = Some(self.bundle(arena, args));
                }
                Term::Dot {
                    receiver: self.output(receiver),
                    member,
                    site,
                    arguments: slots,
                    fallback: self.output(fallback),
                }
            }
        };
        self.from(arena, n, out)
    }

    pub(crate) fn publish(&self, arena: &mut Graph, body: Instance) {
        let opens = arena.body(body).opens;
        let output = arena.body(body).output;
        let targets = self.bundle(arena, opens);
        let rows = self.bundle(arena, output);
        let a = arena.edit(body);
        a.opens = targets;
        a.output = rows;
    }

    fn lowered(
        &mut self,
        arena: &mut Graph,
        n: Node,
        m: Member,
        receiver: Node,
        fallback: Node,
        arguments: Option<Rows>,
    ) -> Node {
        let callee = self.output(fallback);
        let mut slots = Vec::new();
        slots.push(self.spread(arena, self.output(receiver), m));
        if let Some(written) = arguments {
            for &arg in arena.bundle_items(written) {
                slots.push(self.output(arg));
            }
        }
        let args = arena.bundle(slots);
        self.from(arena, n, Term::Call(callee, args))
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn fallback_site(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        owner: Instance,
        fallback: Node,
    ) -> Option<crate::graph::Site> {
        let Term::Parameter(name) = arena.expr(self.output(fallback)).term else {
            return None;
        };
        let Some(b) = scopes.binding(owner, name) else {
            return None;
        };
        if let crate::graph::Record::Detected(first) = b.capture.record
            && first.0 == crate::structure::plain(arena, fallback).0
        {
            return b.origin;
        }
        None
    }

    fn detect_edge(&mut self, arena: &mut Graph, facts: &Facts, scopes: &Scopes, n: Node) -> Node {
        let Term::Dot {
            member,
            receiver,
            arguments,
            fallback,
            ..
        } = arena.expr(n).term
        else {
            return n;
        };
        let selected = facts.reference(n);
        if let Some(m) = selected.lowered {
            return self.lowered(arena, n, m, receiver, fallback, arguments);
        }
        let out = self.children(arena, n);
        if let Some(site) = scopes.site(n)
            && !site.in_open
        {
            // An unknown structural decision on the detected recovery
            // tree has no proof of a hit or of a certain fallback.
            let stamp = match selected.route {
                Route::Pending => facts.miss_route(member, Miss::May),
                Route::Declared(_)
                | Route::BranchOnly(_)
                | Route::Failure
                | Route::Intrinsic(..)
                | Route::Extension(_) => selected.route,
            };
            let provider = facts.reference(receiver);
            let provenance = if matches!(stamp, Route::Extension(_))
                && (matches!(provider.receiver, crate::structure::Namespace::Known(_))
                    || (matches!(stamp, Route::Extension(Miss::May)) && provider.written.is_some()))
            {
                self.fallback_site(arena, scopes, site.owner, fallback)
            } else {
                None
            };
            self.stamp(out, stamp, provenance);
        }
        out
    }

    fn detector(&mut self, arena: &mut Graph, facts: &Facts, scopes: &Scopes, n: Node) -> Node {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form keeps its shape"
        )]
        match arena.expr(n).term {
            Term::Read(name)
                if matches!(facts.reference(n).resolution, Resolution::Parameter(_))
                    && (!matches!(scopes.site(n),Some(site) if site.in_open)
                        || matches!(
                            facts.reference(n).open,
                            crate::structure::Open::Parameter(_)
                        )) =>
            {
                self.from(arena, n, Term::Parameter(name))
            }
            Term::Dot { .. } => self.detect_edge(arena, facts, scopes, n),
            _ => self.children(arena, n),
        }
    }

    fn level(&mut self, arena: &mut Graph, facts: &Facts, scopes: &Scopes, id: Instance) {
        let level = scopes.level(id);
        let mut i = level.occurrences.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&source) = level.occurrences.get(i) {
                let new = self.detector(arena, facts, scopes, source);
                if let Some(name) = facts.completed_naming(arena, source) {
                    self.named.insert(new.0, 0, name);
                }
                if let Some(place) = self.places.get_mut(source.0) {
                    place.detected = new;
                }
                self.replace(source, new);
            }
        }
        let mut previous = id;
        for row in level.written.iter() {
            if row.container.0 != id.0 && previous.0 != row.container.0 {
                self.publish(arena, row.container);
            }
            previous = row.container;
        }
        self.publish(arena, id);
        if !facts.summary(id).inputs.is_empty() {
            let mut patterns = Vec::new();
            for input in facts.summary(id).inputs.iter() {
                if let Some(binding) = scopes.binding(id, input.name) {
                    patterns.push(crate::graph::Pattern {
                        kind: crate::graph::PatternKind::Bind(binding.capture),
                        written: None,
                        origin: binding.origin,
                    });
                }
            }
            let list = arena.signature(patterns);
            arena.edit(id).parameters = list;
        }
    }

    pub(crate) fn detect(&mut self, arena: &mut Graph, facts: &Facts, scopes: &Scopes) {
        for &id in scopes.order.iter() {
            self.level(arena, facts, scopes, id);
        }
    }
}
