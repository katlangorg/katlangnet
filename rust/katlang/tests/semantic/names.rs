//! Which declaration each name, member and open target [selects][law]. A
//! declaration is recorded as its owner and its place in that owner, so
//! two declarations with one name never give the same record.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-resolution-model-in-one-place

use super::tape::Ids;
use super::{Analysis, Json, word};
use katlang_kernel::budget::{Meter, Policy};
use katlang_kernel::graph::{Deconstruction, Definition, Instance, Member, Name, Node, Rows, Term};
use katlang_kernel::scope::{Chain, Declaration, Ingress};
use katlang_kernel::structure::{Intrinsic, Miss, Open, Resolution, Route};
use serde_json::json;
use std::collections::BTreeSet;

/// Keep the decisions taken in the pipeline apart from the questions
/// asked after it stopped. Both records use the graph's declaration ids.
#[derive(Default)]
pub(super) struct Decisions {
    pub(super) names: Vec<Json>,
    pub(super) lookup: Vec<Json>,
}

struct Names<'a> {
    a: &'a Analysis,
    ids: &'a Ids,
    bodies: BTreeSet<usize>,
    rows: Vec<Json>,
    lookup: Vec<Json>,
    meter: Meter,
}

impl Names<'_> {
    fn owner(&self, id: Instance) -> Json {
        match self.a.scopes.level(id).ingress {
            Some(Ingress::Prelude) => json!("Prelude"),
            Some(Ingress::Math) => json!("Math"),
            _ if matches!(self.a.program.body(id).kind, Definition::Native(_)) => {
                let g = &self.a.program;
                let prelude = &self.a.facts.prelude;
                for (space, owner) in [("Math", prelude.math), ("Prelude", prelude.owner)] {
                    for &m in &g.body(owner).properties {
                        let p = g.property(m);
                        if p.body.0 == id.0 {
                            return json!([space, word(g, p.name)]);
                        }
                    }
                }
                panic!("native provider outside the registered prelude")
            }
            _ => json!(self.ids.written(self.a, id)),
        }
    }

    /// The members outside the source have no order that both sides share.
    fn declared(&self, m: Member) -> [Json; 2] {
        let g = &self.a.program;
        let p = g.property(m);
        let owner = self.owner(p.owner);
        let place = if owner.is_string() {
            json!(word(g, p.name))
        } else {
            let list = &g.body(p.owner).properties;
            json!(list.iter().position(|other| other.0 == m.0).unwrap())
        };
        [owner, place]
    }

    fn binding(&self, found: Resolution) -> Json {
        match found {
            Resolution::Unused => json!(["Unused"]),
            Resolution::Pending => json!(["Pending"]),
            Resolution::Present => json!(["Present"]),
            Resolution::Missing => json!(["Missing"]),
            Resolution::Parameter(id) => json!(["Parameter", self.owner(id)]),
            Resolution::Ambiguous(id) => json!(["Ambiguous", self.owner(id)]),
            Resolution::Direct(m) => {
                let [owner, place] = self.declared(m);
                json!(["Property", owner, place])
            }
            Resolution::Opened(level, m) => {
                let [owner, place] = self.declared(m);
                json!(["Opened", self.owner(level), owner, place])
            }
        }
    }

    /// A pending index can outlive a refused signature. Ask the same
    /// question on each level's published targets, in lexical order.
    /// No target selected by the detector is replaced by this query.
    fn recovered(&self, site: Instance, name: Name) -> Resolution {
        let a = self.a;
        let g = &a.program;
        let mut current = Some(site);
        while let Some(level) = current {
            let mut first: Option<(Instance, Member)> = None;
            for &n in g.bundle_items(g.body(level).opens) {
                let raw = a.map.source(n).unwrap_or(n);
                let Open::Provider(id) = a.facts.published_open(g, &a.scopes, raw) else {
                    continue;
                };
                if let Some(m) = a.facts.public_member(g, &a.scopes, id, name) {
                    if let Some((prior, _)) = first
                        && prior.0 != id.0
                    {
                        return Resolution::Ambiguous(level);
                    }
                    first = Some((id, m));
                }
            }
            if let Some((_, m)) = first {
                return Resolution::Opened(level, m);
            }
            current = a.scopes.level(level).parent;
        }
        Resolution::Missing
    }

    fn selected(&mut self, site: Instance, n: Node, name: Name) -> Json {
        let a = self.a;
        let number = self.ids.expression(n);
        let text = word(&a.program, name);
        let Some(raw) = a.map.source(n) else {
            let source = a.rewrites.binding(&a.scopes, site, name).unwrap();
            let target = self.binding(Resolution::Parameter(source.owner));
            self.lookup
                .push(json!(["Name", number, text, "Inserted", target]));
            return target;
        };
        assert_eq!(a.scopes.site(raw).unwrap().owner.0, site.0);
        let actual = a.facts.reference(raw).resolution;
        let (mode, result) = if let Some(Declaration::Property(_, m)) =
            a.scopes.select(site, name, Chain::Lexical)
            && m.0 == a.facts.prelude.directive.0
        {
            // The bound-tree query sees the directive's signature. For a
            // bare use the detector also asks the runtime namespace.
            ("Directive", Resolution::Direct(m))
        } else if matches!(actual, Resolution::Pending | Resolution::Present) {
            // A rejected inference can have undecided ancestors. The
            // recovered graph contains only the bindings already known.
            let fixed = a
                .facts
                .finished(&a.program, &a.scopes, site, name, &mut self.meter);
            assert!(self.meter.failure.is_none());
            if matches!(fixed, Resolution::Pending | Resolution::Present) {
                ("Published", self.recovered(site, name))
            } else {
                ("Recovered", fixed)
            }
        } else {
            ("Selected", actual)
        };
        self.lookup
            .push(json!(["Name", number, text, mode, self.binding(actual)]));
        self.binding(result)
    }

    fn bundle(&mut self, site: Instance, rows: Rows, seen: &mut BTreeSet<usize>) {
        for &n in self.a.program.bundle_items(rows) {
            self.expression(site, n, seen);
        }
    }

    fn route(&self, route: Route) -> Json {
        let when = |miss| match miss {
            Miss::May => "Conditional",
            Miss::Always => "Always",
        };
        match route {
            Route::Pending => json!(["Pending"]),
            Route::Declared(m) => self.binding(Resolution::Direct(m)),
            Route::BranchOnly(id) => json!(["BranchOnly", self.owner(id)]),
            Route::Failure => json!(["Failure"]),
            Route::Intrinsic(miss, op) => {
                let name = match op {
                    Intrinsic::String => "string",
                    Intrinsic::Algorithm => "Algorithm",
                    Intrinsic::Arguments => "Arguments",
                    Intrinsic::Invoke => "Invoke",
                };
                json!(["Intrinsic", when(miss), name])
            }
            Route::Extension(miss) => json!(["Extension", when(miss)]),
        }
    }

    /// The completed query can see through the provisional member of
    /// another pending body. Its conditional route is still on the tape.
    fn completed(&self, receiver: Node, name: Name, route: Route) -> Option<Member> {
        let a = self.a;
        match route {
            Route::Declared(m) => return Some(m),
            Route::Extension(Miss::May) | Route::Intrinsic(Miss::May, _) => {}
            Route::Pending
            | Route::BranchOnly(_)
            | Route::Failure
            | Route::Intrinsic(Miss::Always, _)
            | Route::Extension(Miss::Always) => return None,
        }
        let Term::Dot {
            arguments: None, ..
        } = a.program.expr(receiver).term
        else {
            return None;
        };
        let Route::Declared(m) = a.map.at(receiver).route else {
            return None;
        };
        // Use the alias edges of the actual rewritten graph. Following
        // the earlier receiver summary here would ask the provisional
        // question again. In particular S = n can select an opened n.
        let mut body = a.program.property(m).body;
        let mut seen = BTreeSet::new();
        while let Definition::Alias {
            reference: true,
            target,
            runtime,
        } = a.program.body(body).kind
        {
            if runtime || !seen.insert(body.0) {
                return None;
            }
            let member = if let Route::Declared(inner) = a.map.at(target).route {
                inner
            } else {
                a.facts
                    .reference(a.map.source(target)?)
                    .resolution
                    .member()?
            };
            body = a.program.property(member).body;
        }
        a.scopes.member(body, name)
    }

    fn expression(&mut self, site: Instance, n: Node, seen: &mut BTreeSet<usize>) {
        if !seen.insert(n.0) {
            return;
        }
        let g = &self.a.program;
        match g.expr(n).term {
            Term::Read(name) | Term::Parameter(name) => {
                let row = json!(["Name", self.ids.expression(n), self.selected(site, n, name)]);
                self.rows.push(row);
            }
            Term::Block(child) => self.body(child, None),
            Term::Hole | Term::Number(_) | Term::Boolean(_) | Term::Text(..) | Term::Empty => {}
            Term::Call(x, rows) | Term::Select(x, rows) => {
                self.expression(site, x, seen);
                self.bundle(site, rows, seen);
            }
            Term::Capture(rows) | Term::List(rows) => self.bundle(site, rows, seen),
            Term::Grace(x, ..) | Term::Spread(x, _) | Term::Unary(_, x) => {
                self.expression(site, x, seen);
            }
            Term::Binary(_, x, y) => {
                self.expression(site, x, seen);
                self.expression(site, y, seen);
            }
            Term::Comparison(first, tail) => {
                self.expression(site, first, seen);
                for link in &g.links[tail.0] {
                    self.expression(site, link.operand, seen);
                }
            }
            Term::Dot {
                receiver,
                member: name,
                arguments,
                fallback,
                ..
            } => {
                self.expression(site, receiver, seen);
                let route = self.a.map.at(n).route;
                let number = self.ids.expression(n);
                let fallback_id = self.ids.expression(fallback);
                self.lookup.push(json!([
                    "Member",
                    number,
                    word(g, name),
                    self.route(route),
                    fallback_id
                ]));
                let member = if let Some(m) = self.completed(receiver, name, route) {
                    let [owner, place] = self.declared(m);
                    json!(["Property", owner, place])
                } else {
                    Json::Null
                };
                self.rows
                    .push(json!(["Member", self.ids.expression(n), member]));
                // The fallback is a reference only where the member can be missing.
                if matches!(
                    route,
                    Route::Intrinsic(Miss::May | Miss::Always, _)
                        | Route::Extension(Miss::May | Miss::Always)
                ) {
                    self.expression(site, fallback, seen);
                }
                if let Some(rows) = arguments {
                    self.bundle(site, rows, seen);
                }
            }
        }
    }

    fn open(&self, choice: Open) -> Json {
        match choice {
            Open::Provider(id) => json!(["Provider", self.owner(id)]),
            Open::Pending => json!(["Pending"]),
            Open::Invalid => json!(["Invalid"]),
            Open::Parameter(n) => json!(["Parameter", n.0]),
            Open::Missing(n) => json!(["Missing", n.0]),
            Open::Private(n) => json!(["Private", n.0]),
        }
    }

    /// A direct path through an erroneous body can be unresolved when
    /// opens are checked. If that body survived as a calculation, its
    /// structural miss is now visible. Record both decisions and the step
    /// that separates them (Lean openNavigateWith and openStructure).
    fn missed_step(&self, raw: Node) -> Option<Json> {
        let a = self.a;
        let g = &a.program;
        let Resolution::Direct(m) = a.facts.reference(raw).resolution else {
            return None;
        };
        let id = g.property(m).body;
        let Definition::Alias {
            target,
            reference: true,
            ..
        } = g.body(id).kind
        else {
            return None;
        };
        let Term::Dot {
            receiver,
            member,
            arguments: None,
            ..
        } = g.expr(target).term
        else {
            return None;
        };
        let Term::Read(name) = g.expr(receiver).term else {
            return None;
        };
        let Declaration::Property(_, base) = a.scopes.select(id, name, Chain::OpenHead)? else {
            return None;
        };
        let receiver_id = g.property(base).body;
        if base.0 == a.facts.prelude.directive.0
            || matches!(
                g.body(receiver_id).kind,
                Definition::Alias {
                    reference: true,
                    ..
                }
            )
            || a.scopes.member(receiver_id, member).is_some()
        {
            return None;
        }
        Some(json!([
            self.owner(id),
            self.owner(receiver_id),
            self.ids.expression(target),
            word(g, member)
        ]))
    }

    fn target(&mut self, n: Node) {
        let raw = self.a.map.source(n).unwrap_or(n);
        let final_open = self
            .a
            .facts
            .published_open(&self.a.program, &self.a.scopes, raw);
        let mut missed = None;
        let provider = match final_open {
            Open::Provider(id) => self.owner(id),
            Open::Invalid => {
                missed = self.missed_step(raw);
                missed.as_ref().map_or(Json::Null, |v| v[0].clone())
            }
            Open::Pending | Open::Parameter(_) | Open::Missing(_) | Open::Private(_) => Json::Null,
        };
        self.rows.push(json!(["Open", provider]));
        self.lookup.push(json!([
            "Open",
            self.open(self.a.facts.reference(raw).open),
            self.open(final_open),
            missed
        ]));
        let mut head = n;
        while let Term::Dot { receiver, .. } = self.a.program.expr(head).term {
            head = receiver;
        }
        if let Term::Block(id) = self.a.program.expr(head).term {
            self.body(id, None);
        }
    }

    fn body(&mut self, id: Instance, declaring: Option<Instance>) {
        if !self.bodies.insert(id.0) {
            return;
        }
        let g = &self.a.program;
        let body = g.body(id);
        self.rows
            .push(json!(["Body", self.ids.written(self.a, id)]));
        for &n in g.bundle_items(body.opens) {
            self.target(n);
        }
        for &m in &body.properties {
            self.body(g.property(m).body, Some(id));
        }
        for arm in &body.arms {
            self.body(arm.body, None);
        }
        // The right side of a deconstruction is written in the body that
        // declares its targets.
        let site = match body.assignment {
            Some(Deconstruction::Holder(_)) => declaring.unwrap(),
            _ => id,
        };
        let mut seen = BTreeSet::new();
        if let Definition::Alias { target, .. } = body.kind {
            self.expression(site, target, &mut seen);
        }
        self.bundle(site, body.output, &mut seen);
    }
}

/// Read the names of a body whose graph was recorded just before.
pub(super) fn observe(a: &Analysis, ids: &Ids, body: Instance) -> Decisions {
    let mut names = Names {
        a,
        ids,
        bodies: BTreeSet::new(),
        rows: Vec::new(),
        lookup: Vec::new(),
        meter: Meter::new(&a.program, Policy::standard()),
    };
    names.body(body, None);
    Decisions {
        names: names.rows,
        lookup: names.lookup,
    }
}
