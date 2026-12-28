//! Lift the [parser's arenas][law] into one program. Each document
//! reserves disjoint intervals. Rebase existing edges exactly once, including
//! edges shared by redundant grouping. The later owner walk starts at the
//! retained root, so scratch bodies in those intervals are never declarations.
//! conformance: family-list-pattern-collects-tail, decon-unpacks-stored-value,
//! empty-parameter-list-rejects-a-misspelled-name.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns

#![warn(clippy::arithmetic_side_effects)]

use crate::graph::{
    Arm, Capture, Chain, Deconstruction, Definition, Expression, Graph, Instance, Link, Mode, Name,
    Names, Node, Number, Pattern, PatternKind, Patterns, Property, Rows, Site, Term, Unit,
};
use crate::lexer::NumberId;
use crate::raw::{self, Declaration, Document, Form, Grouping, Tree};
use crate::source::Span;

#[derive(Clone, Copy)]
pub struct Region {
    pub unit: Unit,
    pub nodes: usize,
    pub bodies: usize,
    pub bundles: usize,
    pub patterns: usize,
    pub chains: usize,
}

impl Region {
    fn locate(self, span: Span) -> Site {
        Site {
            unit: self.unit,
            span,
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn at(self, span: Option<Span>) -> Option<Site> {
        match span {
            Some(s) => Some(self.locate(s)),
            None => None,
        }
    }

    fn node(self, n: raw::Node) -> Node {
        Node(self.nodes.saturating_add(n.0))
    }

    fn rows(self, b: raw::Bundle) -> Rows {
        Rows(self.bundles.saturating_add(b.0))
    }

    fn body(self, a: raw::Body) -> Instance {
        Instance(self.bodies.saturating_add(a.0))
    }

    fn signature(self, p: raw::Patterns) -> Patterns {
        Patterns(self.patterns.saturating_add(p.0))
    }

    fn part(self, span: Span, text: &[u16], names: &mut Names) -> Name {
        let Some(s) = text.get(span.start.0..span.end.0) else {
            unreachable!("invariant: spellings belong to this unit")
        };
        names.intern(s)
    }

    fn binding(self, b: raw::Binding, text: &[u16], names: &mut Names) -> Capture {
        let (mode, marker) = match b.binder {
            raw::Binder::Fixed => (Mode::Normal, None),
            raw::Binder::Meta => (Mode::Meta, None),
            raw::Binder::Collect(s) => (Mode::Collecting, Some(self.locate(s))),
        };
        Capture {
            name: self.part(b.name, text, names),
            mode,
            marker,
            record: crate::graph::Record::New,
            original: None,
            hole: false,
            entry: 0,
        }
    }

    fn pattern(self, p: raw::Pattern, text: &[u16], doc: &Document, names: &mut Names) -> Pattern {
        let (kind, span) = match p {
            raw::Pattern::Bind(b) => (
                PatternKind::Bind(self.binding(b, text, names)),
                Some(b.name),
            ),
            raw::Pattern::Hole(n) => (
                PatternKind::Bind(Capture {
                    name: names.synthetic(self.unit, n, false),
                    mode: Mode::Normal,
                    marker: None,
                    record: crate::graph::Record::New,
                    original: None,
                    hole: true,
                    entry: 0,
                }),
                None,
            ),
            raw::Pattern::Number {
                index,
                negative,
                extent,
            } => (
                PatternKind::Number(number(doc, index, negative)),
                Some(extent),
            ),
            raw::Pattern::Text { content, extent } => (
                PatternKind::Text(self.part(content, text, names)),
                Some(extent),
            ),
            raw::Pattern::Boolean(b, span) => (PatternKind::Boolean(b), Some(span)),
            raw::Pattern::Sequence(items, span) => {
                (PatternKind::Sequence(self.signature(items)), span)
            }
            raw::Pattern::List(items, span) => (PatternKind::List(self.signature(items)), span),
        };
        let written = self.at(span);
        Pattern {
            kind,
            written,
            origin: written,
        }
    }

    fn pattern_list(self, ps: &[raw::Pattern], text: &[u16], doc: &Document, arena: &mut Graph) {
        let mut list = Vec::new();
        for &p in ps {
            list.push(self.pattern(p, text, doc, &mut arena.names));
        }
        arena.signature(list);
    }

    fn expression(self, form: Form, text: &[u16], doc: &Document, names: &mut Names) -> Term {
        match form {
            Form::Number(index) => Term::Number(number(doc, index, false)),
            Form::Text { content, recovered } => {
                Term::Text(self.part(content, text, names), recovered)
            }
            Form::Boolean(b) => Term::Boolean(b),
            Form::Empty => Term::Empty,
            Form::Resolve(name) => Term::Read(self.part(name, text, names)),
            Form::Load => Term::Read(names.ascii(b"load")),
            Form::Placeholder => Term::Hole,
            Form::Grace(n, g) => Term::Grace(self.node(n), g.prefix, g.suffix),
            Form::Block(a) => Term::Block(self.body(a)),
            Form::Capture(b) => Term::Capture(self.rows(b)),
            Form::List(b) => Term::List(self.rows(b)),
            Form::Call(n, b) => Term::Call(self.node(n), self.rows(b)),
            Form::Dot {
                receiver,
                member,
                arguments,
                fallback,
            } => {
                #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
                let args = match arguments {
                    None => None,
                    Some(b) => Some(self.rows(b)),
                };
                Term::Dot {
                    receiver: self.node(receiver),
                    member: self.part(member, text, names),
                    site: Some(self.locate(member)),
                    arguments: args,
                    fallback: self.node(fallback),
                }
            }
            Form::Select(n, b) => Term::Select(self.node(n), self.rows(b)),
            Form::Spread(n, s) => Term::Spread(self.node(n), Some(self.locate(s))),
            Form::Unary(op, n) => Term::Unary(op, self.node(n)),
            Form::Binary(op, a, b) => Term::Binary(op, self.node(a), self.node(b)),
            Form::Comparison(n, c) => {
                Term::Comparison(self.node(n), Chain(self.chains.saturating_add(c.0)))
            }
        }
    }

    fn bundle(self, items: &[raw::Node], arena: &mut Graph) {
        let mut rows = Vec::new();
        for &n in items {
            rows.push(self.node(n));
        }
        arena.rows.push(rows);
    }

    fn links(self, items: &[raw::Link], arena: &mut Graph) {
        let mut links = Vec::new();
        for link in items {
            links.push(Link {
                op: link.operator,
                operand: self.node(link.operand),
            });
        }
        arena.links.push(links);
    }

    fn arm(self, branch: raw::Clause) -> Arm {
        Arm {
            patterns: self.signature(branch.parameters),
            body: self.body(branch.body),
            name: Some(self.locate(branch.name)),
            head: Some(self.locate(branch.head)),
            extent: Some(self.locate(branch.extent)),
            recovered: branch.recovered,
        }
    }

    fn family(self, owner: Instance, group: &raw::Clauses, text: &[u16], arena: &mut Graph) {
        #[expect(
            clippy::get_first,
            reason = "K2: the pinned extraction models slice.get"
        )]
        let Some(&head) = group.branches.get(0) else {
            unreachable!("invariant: a group is created by its first clause")
        };
        let body = match group.grouping {
            Grouping::Ordinary => {
                let b = self.body(head.body);
                let a = arena.edit(b);
                a.kind = Definition::Written;
                a.parameters = self.signature(head.parameters);
                a.arms.push(self.arm(head));
                b
            }
            Grouping::Conditional => {
                let family = arena.slot(Definition::Family);
                for &branch in group.branches.iter() {
                    let arm = self.arm(branch);
                    arena.edit(arm.body).kind = Definition::Branch;
                    arena.edit(family).arms.push(arm);
                }
                family
            }
        };
        let name = self.part(head.name, text, &mut arena.names);
        arena.declare(Property {
            owner,
            name,
            site: Some(self.locate(head.name)),
            body,
            public: group.public,
            marker: self.at(group.marker),
        });
    }

    // One shared unpacking signature per assignment. Every projection has
    // its own wrapper and helper, with no manufactured identifier span.
    #[expect(clippy::vec_init_then_push, reason = "K2: avoid opaque MaybeUninit")]
    fn unpack(self, targets: &[raw::Pattern], text: &[u16], arena: &mut Graph) -> Patterns {
        let mut captures = Vec::new();
        for &pattern in targets {
            let raw::Pattern::Bind(binding) = pattern else {
                unreachable!("invariant: assignment targets are flat names")
            };
            let capture = self.binding(binding, text, &mut arena.names);
            captures.push(Pattern {
                kind: PatternKind::Bind(capture),
                written: None,
                origin: None,
            });
        }
        let contents = arena.signature(captures);
        let mut items = Vec::new();
        items.push(Pattern {
            kind: PatternKind::Unpack(contents),
            written: None,
            origin: None,
        });
        arena.signature(items)
    }

    fn assignment(
        self,
        owner: Instance,
        source: Property,
        targets: &[raw::Pattern],
        text: &[u16],
        arena: &mut Graph,
    ) {
        let signature = self.unpack(targets, text, arena);
        for (index, &target) in targets.iter().enumerate() {
            let raw::Pattern::Bind(b) = target else {
                unreachable!("invariant: assignment targets are flat names")
            };
            let name = self.part(b.name, text, &mut arena.names);
            let helper = arena.slot(Definition::Written);
            let value = arena.expression(Term::Read(name), None);
            let output = arena.single(value);
            let binding = arena.edit(helper);
            binding.parameters = signature;
            binding.output = output;
            binding.assignment = Some(Deconstruction::Helper(signature, index));
            let projection = arena.slot(Definition::Inferred);
            let callee = arena.expression(Term::Block(helper), None);
            let arg = arena.expression(Term::Read(source.name), None);
            let args = arena.single(arg);
            let call = arena.expression(Term::Call(callee, args), None);
            let rows = arena.single(call);
            let wrapper = arena.edit(projection);
            wrapper.output = rows;
            wrapper.assignment = Some(Deconstruction::Projection(source.body, index));
            arena.declare(Property {
                owner,
                name,
                site: Some(self.locate(b.name)),
                body: projection,
                public: false,
                marker: None,
            });
        }
    }

    fn members(
        self,
        owner: Instance,
        scope: &raw::Scope,
        text: &[u16],
        tree: &Tree,
        arena: &mut Graph,
    ) {
        for &d in scope.declarations.iter() {
            match d {
                Declaration::Property {
                    name,
                    body,
                    public,
                    marker,
                } => {
                    let key = self.part(name, text, &mut arena.names);
                    arena.declare(Property {
                        owner,
                        name: key,
                        site: Some(self.locate(name)),
                        body: self.body(body),
                        public,
                        marker: self.at(marker),
                    });
                }
                Declaration::Clauses(group) => {
                    let Some(clauses) = tree.groups.get(group.0) else {
                        unreachable!("invariant: completed group belongs to the unit")
                    };
                    self.family(owner, clauses, text, arena);
                }
                Declaration::Assignment {
                    serial,
                    written_row,
                    targets,
                    body,
                } => {
                    let name = arena.names.synthetic(self.unit, serial, true);
                    let holder = self.body(body);
                    arena.edit(holder).assignment = Some(Deconstruction::Holder(written_row));
                    let source = Property {
                        owner,
                        name,
                        site: None,
                        body: holder,
                        public: false,
                        marker: None,
                    };
                    arena.declare(source);
                    self.assignment(owner, source, tree.pattern_list(targets), text, arena);
                }
            }
        }
    }
}

// Finite BID encoding. The parser already bounded the magnitude to
// 34 digits and the biased quantum to 0..=12287. Sign is independent
// of the coefficient, including on a negative zero in a clause head.
fn number(doc: &Document, id: NumberId, negative: bool) -> Number {
    let Some(value) = doc.numbers.get(id.0) else {
        unreachable!("invariant: literal record was emitted by this lexer")
    };
    stored(*value, negative)
}

pub(crate) fn stored(value: crate::decimal::Magnitude, negative: bool) -> Number {
    let sign = if negative { 1u128 << 127 } else { 0 };
    Number(sign | ((value.quantum as u128) << 113) | value.coefficient)
}

pub(crate) fn append(unit: Unit, text: &[u16], doc: &Document, arena: &mut Graph) -> Region {
    let region = Region {
        unit,
        nodes: arena.nodes.len(),
        bodies: arena.bodies.len(),
        bundles: arena.rows.len(),
        patterns: arena.patterns.len(),
        chains: arena.links.len(),
    };
    let tree = &doc.tree;
    for &e in tree.nodes.iter() {
        let term = region.expression(e.form, text, doc, &mut arena.names);
        arena.nodes.push(Expression {
            term,
            site: region.at(e.span),
            extent: region.at(e.written),
        });
    }
    for items in tree.bundles.iter() {
        region.bundle(items, arena);
    }
    for items in tree.links.iter() {
        region.links(items, arena);
    }
    for items in tree.patterns.iter() {
        region.pattern_list(items, text, doc, arena);
    }
    for scope in tree.bodies.iter() {
        let id = arena.slot(Definition::Inferred);
        let body = arena.edit(id);
        body.block = scope.written_block;
        body.opens = region.rows(scope.opens);
        body.output = region.rows(scope.output);
    }
    for (i, scope) in tree.bodies.iter().enumerate() {
        region.members(region.body(raw::Body(i)), scope, text, tree, arena);
    }
    region
}

#[expect(clippy::manual_map, reason = "K2, K5: neither Try nor a closure")]
pub(crate) fn root(region: Region, document: &Document) -> Option<Instance> {
    match document.root {
        None => None,
        Some(id) => Some(region.body(id)),
    }
}
