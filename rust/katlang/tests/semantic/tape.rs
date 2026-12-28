//! First-encounter identities in the [published front-end graph][law].
//! Every repeated reference is encoded by its earlier ordinal. Splitting
//! and merging a declaration, binder or expression both change this tape.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#elaboration-boundary

use super::systems::{at, mode};
use super::{Analysis, Json, names, word};
use katlang_kernel::graph::{
    Deconstruction, Definition, Instance, Member, Node, Number, Pattern, PatternKind, Patterns,
    Record, Rows, Site, Term,
};
use katlang_kernel::lexer::Kind;
use katlang_kernel::overlay::Origin;
use katlang_kernel::signature::{Signature, Target};
use katlang_kernel::structure::{Miss, Route};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "only an operator reaches the tape"
)]
fn op(k: Kind, unary: bool) -> &'static str {
    match k {
        Kind::Plus => "Add",
        Kind::Minus if unary => "Minus",
        Kind::Minus => "Sub",
        Kind::Star => "Mul",
        Kind::Slash => "Div",
        Kind::Caret => "Pow",
        Kind::KeywordAnd => "And",
        Kind::KeywordOr => "Or",
        Kind::KeywordXor => "Xor",
        Kind::KeywordDiv => "IDiv",
        Kind::KeywordMod => "Mod",
        Kind::KeywordNot => "Not",
        Kind::LessThan => "Lt",
        Kind::LessEqual => "Le",
        Kind::GreaterThan => "Gt",
        Kind::GreaterEqual => "Ge",
        Kind::EqualEqual => "Eq",
        Kind::BangEqual => "Ne",
        _ => panic!("invalid operator"),
    }
}

fn number(n: Number) -> Json {
    let coefficient = n.0 & ((1u128 << 113) - 1);
    let biased = i32::try_from((n.0 >> 113) & 0x3fff).unwrap();
    json!([n.0 >> 127 != 0, coefficient.to_string(), biased - 6176])
}

/// Every reading numbers its nodes anew. Declarations, binders and groups
/// keep their numbers, because a later body can hold them again.
#[derive(Default)]
pub(super) struct Ids {
    instances: BTreeMap<usize, usize>,
    declarations: BTreeMap<usize, usize>,
    expressions: BTreeMap<usize, usize>,
    binders: BTreeMap<(u8, usize, usize), usize>,
    helpers: BTreeMap<usize, usize>,
}

fn identity<K: Ord>(ids: &mut BTreeMap<K, usize>, key: K) -> usize {
    let next = ids.len();
    *ids.entry(key).or_insert(next)
}

impl Ids {
    fn binder(&mut self, record: Record) -> usize {
        let key = match record {
            Record::New => panic!("unregistered parameter"),
            Record::Formal(ps, j) => (0, ps.0, j),
            Record::Detected(n) => (1, n.0, 0),
            Record::Cycle(i) => (2, i, 0),
            Record::Adapted(ps, j) => (3, ps.0, j),
            Record::Qualified(ps, j) => (4, ps.0, j),
        };
        identity(&mut self.binders, key)
    }

    pub(super) fn written(&self, a: &Analysis, id: Instance) -> usize {
        self.declarations[&a.program.body(id).written.0]
    }

    pub(super) fn expression(&self, n: Node) -> usize {
        self.expressions[&n.0]
    }

    /// The binders that no clause writes. They belong to the signature by
    /// which a formula lifts a clause family.
    pub(super) fn families(&self, a: &Analysis) -> Vec<usize> {
        let derived: BTreeSet<_> = a
            .program
            .bodies
            .iter()
            .zip(&a.selection.system.signatures)
            .filter_map(|(body, signature)| match (body.kind, signature) {
                (Definition::Family, Signature::Known(Target::External(ps))) => Some(ps.0),
                _ => None,
            })
            .collect();
        self.binders
            .iter()
            .filter(|((kind, list, _), _)| *kind == 4 || *kind == 0 && derived.contains(list))
            .map(|(_, &id)| id)
            .collect()
    }
}

struct Tape<'a> {
    a: &'a Analysis,
    text: &'a [u16],
    ids: &'a mut Ids,
    records: Vec<Json>,
    waiting: Vec<Instance>,
}

impl Tape<'_> {
    fn span(&self, site: Option<Site>) -> Json {
        at(self.text, site)
    }

    fn pattern(&mut self, p: Pattern, head: bool) {
        let g = &self.a.program;
        let s = self.span(p.written);
        match p.kind {
            PatternKind::Bind(b) => {
                let mut row = json!([
                    if head { "Pattern" } else { "Bind" },
                    word(g, b.name),
                    mode(b.mode),
                    s,
                    self.span(b.marker),
                    b.hole
                ]);
                if !head {
                    let data = row.as_array_mut().unwrap();
                    data.push(self.span(p.origin));
                    data.push(json!(self.ids.binder(b.record)));
                    data.push(json!(self.ids.binder(b.original.unwrap_or(b.record))));
                }
                self.records.push(row);
            }
            PatternKind::Number(n) => self.records.push(json!(["NumberPattern", number(n)])),
            PatternKind::Text(n) => self.records.push(json!(["TextPattern", word(g, n)])),
            PatternKind::Boolean(b) => self.records.push(json!(["BooleanPattern", b])),
            PatternKind::Sequence(items)
            | PatternKind::List(items)
            | PatternKind::Unpack(items) => {
                let count = g.items(items).len();
                let row = match p.kind {
                    PatternKind::Sequence(_) if head => json!(["SequencePattern", count, s]),
                    PatternKind::Sequence(_) => json!(["Sequence", count, s, self.span(p.origin)]),
                    PatternKind::List(_) if head => json!(["ListPattern", count, s]),
                    PatternKind::List(_) => json!(["List", count, s, self.span(p.origin)]),
                    PatternKind::Unpack(_)
                    | PatternKind::Bind(_)
                    | PatternKind::Number(_)
                    | PatternKind::Text(_)
                    | PatternKind::Boolean(_) => json!(["Unpack", count]),
                };
                self.records.push(row);
                self.patterns(items, head);
            }
        }
    }

    fn patterns(&mut self, ps: Patterns, head: bool) {
        for &p in self.a.program.items(ps) {
            self.pattern(p, head);
        }
    }

    fn bundle(&mut self, rows: Rows) {
        for &n in self.a.program.bundle_items(rows) {
            self.expression(n);
        }
    }

    fn dot(&self, n: Node) -> (Option<&'static str>, Json) {
        let place = self.a.map.at(n);
        let route = place.route;
        let state = match route {
            Route::Pending => None,
            Route::Failure | Route::Declared(_) | Route::BranchOnly(_) => Some("Never"),
            Route::Intrinsic(Miss::Always, _) | Route::Extension(Miss::Always) => Some("Always"),
            Route::Intrinsic(Miss::May, _) | Route::Extension(Miss::May) => Some("Conditional"),
        };
        (state, self.span(place.fallback))
    }

    fn expression(&mut self, n: Node) {
        if let Some(id) = self.ids.expressions.get(&n.0) {
            self.records.push(json!(["SameExpression", id]));
            return;
        }
        let g = &self.a.program;
        let id = identity(&mut self.ids.expressions, n.0);
        let e = g.expr(n);
        let s = self.span(e.site);
        match e.term {
            Term::Read(name) => self.records.push(json!([
                "Resolve",
                id,
                s,
                word(g, name),
                self.a.selected().is_some_and(|s| {
                    // Generated names have no use of their own.
                    s.system
                        .uses
                        .get(n.0)
                        .is_some_and(|u| u.blocked && u.demand.is_some())
                })
            ])),
            Term::Parameter(name) => self.records.push(json!(["Param", id, s, word(g, name)])),
            // C# publishes numeric zero for a recovered expression.
            // Rust retains the recovery bit and the original source index.
            Term::Hole => self.records.push(json!(["Num", id, s, [false, "0", 0]])),
            Term::Number(v) => self.records.push(json!(["Num", id, s, number(v)])),
            Term::Boolean(b) => self.records.push(json!(["Bool", id, s, b])),
            Term::Text(k, b) => self.records.push(json!(["String", id, s, word(g, k), b])),
            Term::Empty => self.records.push(json!(["Empty", id, s])),
            Term::Block(child) => {
                self.records.push(json!(["Block", id, s]));
                self.body(child, None);
            }
            Term::Call(x, rows) | Term::Select(x, rows) => {
                let label = if matches!(e.term, Term::Call(..)) {
                    "Call"
                } else {
                    "Select"
                };
                self.records
                    .push(json!([label, id, s, g.bundle_items(rows).len()]));
                self.expression(x);
                self.bundle(rows);
            }
            Term::Capture(rows) | Term::List(rows) => {
                let label = if matches!(e.term, Term::List(_)) {
                    "List"
                } else {
                    "Capture"
                };
                self.records
                    .push(json!([label, id, s, g.bundle_items(rows).len()]));
                self.bundle(rows);
            }
            Term::Grace(x, left, right) => {
                let weight = i64::try_from(right).unwrap() - i64::try_from(left).unwrap();
                self.records.push(json!(["Grace", id, s, weight]));
                self.expression(x);
            }
            Term::Spread(x, marker) => {
                let generated = if let Origin::Spread(m) = self.a.map.at(n).origin {
                    Some(g.property(m))
                } else {
                    None
                };
                self.records.push(json!([
                    "Spread",
                    id,
                    s,
                    self.span(marker),
                    generated.map(|p| word(g, p.name)),
                    self.span(generated.and_then(|p| p.marker))
                ]));
                self.expression(x);
            }
            Term::Unary(k, x) => {
                self.records.push(json!(["Unary", id, s, op(k, true)]));
                self.expression(x);
            }
            Term::Binary(k, x, y) => {
                self.records.push(json!(["Binary", id, s, op(k, false)]));
                self.expression(x);
                self.expression(y);
            }
            Term::Comparison(first, tail) => {
                let links = &g.links[tail.0];
                self.records.push(json!(["Comparison", id, s, links.len()]));
                self.expression(first);
                for link in links {
                    self.records.push(json!(["Link", op(link.op, false)]));
                    self.expression(link.operand);
                }
            }
            Term::Dot {
                receiver,
                member,
                site,
                arguments,
                fallback,
            } => {
                let (state, provenance) = self.dot(n);
                let slots = arguments.map(|r| g.bundle_items(r).len());
                self.records.push(json!([
                    "Dot",
                    id,
                    s,
                    word(g, member),
                    self.span(site),
                    slots,
                    true,
                    state,
                    provenance
                ]));
                self.expression(receiver);
                self.expression(fallback);
                if let Some(rows) = arguments {
                    self.bundle(rows);
                }
            }
        }
    }

    fn declare(&mut self, m: Member) {
        let g = &self.a.program;
        let p = g.property(m);
        let b = g.body(p.body);
        let spans = if matches!(b.kind, Definition::Family) {
            b.arms
                .iter()
                .filter_map(|arm| arm.name.filter(|s| s.in_document()))
                .map(|site| self.span(Some(site)))
                .collect::<Vec<_>>()
        } else {
            p.site
                .filter(|s| s.in_document())
                .into_iter()
                .map(|s| self.span(Some(s)))
                .collect::<Vec<_>>()
        };
        let captures = self.a.exposure.requirements(m);
        let mut names = Vec::new();
        if let Some(list) = captures {
            for c in list {
                let name = word(g, c.name);
                if names.last() != Some(&name) {
                    names.push(name);
                }
            }
        }
        let verdict = if names.is_empty() {
            "Exported"
        } else {
            "LocalOnlyCapturedAncestorParameters"
        };
        let depths = captures.map(|list| {
            list.iter()
                .map(|r| json!([word(g, r.name), r.depth]))
                .collect::<Vec<_>>()
        });
        self.records.push(json!([
            "Property",
            word(g, p.name),
            p.public,
            spans,
            verdict,
            names,
            depths
        ]));
        self.body(p.body, Some(m));
    }

    fn body(&mut self, id: Instance, member: Option<Member>) {
        if let Some(seen) = self.ids.instances.get(&id.0) {
            self.records.push(json!(["SameInstance", seen]));
            return;
        }
        let g = &self.a.program;
        let a = g.body(id);
        if a.pending {
            self.waiting.push(id);
        }
        let marker = member.map(|m| g.property(m)).filter(|p| p.marker.is_some());
        let index = identity(&mut self.ids.instances, id.0);
        let declaration = identity(&mut self.ids.declarations, a.identity.0);
        let source = identity(&mut self.ids.declarations, a.written.0);
        self.records.push(json!([
            "Identity",
            index,
            declaration,
            source,
            marker.map(|p| word(g, p.name)),
            self.span(marker.and_then(|p| p.marker))
        ]));
        let targets = g.bundle_items(a.opens).len();
        match a.kind {
            Definition::Native(_) => panic!("prelude in source"),
            Definition::Alias {
                reference,
                target,
                runtime,
            } => {
                self.records.push(json!([
                    "Alias",
                    reference,
                    runtime,
                    targets,
                    a.properties.len(),
                    a.module.is_some()
                ]));
                self.bundle(a.opens);
                for &m in &a.properties {
                    self.declare(m);
                }
                self.expression(target);
            }
            Definition::Family => {
                self.records.push(json!(["Family", a.arms.len(), targets]));
                self.bundle(a.opens);
                for arm in &a.arms {
                    self.records.push(json!(["Branch", arm.recovered]));
                    let count = g.items(arm.patterns).len();
                    if count != 1
                        || matches!(
                            g.items(arm.patterns),
                            [Pattern {
                                kind: PatternKind::Sequence(_) | PatternKind::List(_),
                                ..
                            }]
                        )
                    {
                        self.records.push(json!(["SequencePattern", count, null]));
                    }
                    self.patterns(arm.patterns, true);
                    self.body(arm.body, None);
                }
            }
            Definition::Inferred | Definition::Written | Definition::Branch => {
                let (row, group, position) = match a.assignment {
                    Some(Deconstruction::Helper(ps, i)) => {
                        (None, Some(identity(&mut self.ids.helpers, ps.0)), Some(i))
                    }
                    Some(Deconstruction::Holder(before)) => (Some(before), None, None),
                    _ => (None, None, None),
                };
                let begin = self.a.selected().and_then(|s| {
                    if let Signature::Known(Target::Equation(k)) = s.system.signature(id) {
                        let p = s.plans.get(k.0)?;
                        if p.parameters.0 != p.own.0 {
                            return Some(g.items(p.own).len());
                        }
                    }
                    None
                });
                self.records.push(json!([
                    "User",
                    a.block,
                    matches!(a.kind, Definition::Written),
                    row,
                    group,
                    position,
                    g.items(a.parameters).len(),
                    targets,
                    a.properties.len(),
                    g.bundle_items(a.output).len(),
                    begin,
                    null
                ]));
                self.patterns(a.parameters, false);
                self.bundle(a.opens);
                for &m in &a.properties {
                    self.declare(m);
                }
                self.bundle(a.output);
            }
        }
    }
}

/// Record one body, and the clauses inside it that wait for a module.
fn read(a: &Analysis, text: &[u16], ids: &mut Ids, body: Instance) -> (Vec<Json>, Vec<Instance>) {
    ids.instances.clear();
    ids.expressions.clear();
    let mut trace = Tape {
        a,
        text,
        ids,
        records: Vec::new(),
        waiting: Vec::new(),
    };
    trace.body(body, None);
    (trace.records, trace.waiting)
}

/// The recording of the finished tree recurses. The analysis does not.
pub(super) fn observe(
    a: &Analysis,
    text: &[u16],
    ids: &mut Ids,
    body: Instance,
) -> (Vec<Json>, names::Decisions, Vec<Instance>) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(scope, || {
                let (graph, waiting) = read(a, text, ids, body);
                (graph, names::observe(a, ids, body), waiting)
            })
            .unwrap()
            .join()
            .unwrap()
    })
}
