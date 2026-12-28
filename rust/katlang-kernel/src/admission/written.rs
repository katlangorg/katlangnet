//! Structural equality of written data, bottom up. A nested block is
//! opaque except for its declaration identity and pre-wired parent.
//! Compare the keys themselves, never fingerprints. Distinguish sharing
//! of expressions (irrelevant) from sharing of declarations (relevant).

use super::{Access, Definition, Graph, Index, Instance, Member, Node, Part, Patterns, Term};
use crate::catalog::{Catalog, Key};
use crate::graph::{Mode, Pattern, PatternKind, Rows};

fn optional(key: &mut Key, value: Option<usize>) {
    if let Some(n) = value {
        key.symbols.push(1);
        key.symbols.push(n);
    } else {
        key.symbols.push(0);
    }
}

fn block(g: &Graph, key: &mut Key, id: Instance) {
    let b = g.body(id);
    key.symbols
        .push(if matches!(b.kind, Definition::Native(_)) {
            1
        } else {
            0
        });
    key.symbols.push(b.identity.0);
    if let Some(p) = b.parent {
        key.symbols.push(1);
        key.symbols.push(p.0);
    } else {
        key.symbols.push(0);
    }
}

fn metadata(key: &mut Key, access: &[Access], member: Member) {
    match access.get(member.0) {
        None | Some(Access::Exported) => key.symbols.push(0),
        Some(Access::Conditional) => key.symbols.push(1),
        Some(Access::Captured { names, owners }) => {
            key.symbols.push(2);
            key.symbols.push(names.len());
            for n in names.iter() {
                key.symbols.push(n.0);
            }
            if let Some(details) = owners
                && (!details.is_empty() || !names.is_empty())
            {
                key.symbols.push(1);
                key.symbols.push(details.len());
                for item in details.iter() {
                    key.symbols.push(item.name.0);
                    optional(key, item.depth);
                }
            } else {
                key.symbols.push(0);
            }
        }
    }
}

fn declarations(g: &Graph, access: &[Access], id: Instance) -> Key {
    let mut key = Key::new();
    for &m in g.body(id).properties.iter() {
        let p = g.property(m);
        key.symbols.push(p.name.0);
        key.symbols.push(if p.public { 1 } else { 0 });
        metadata(&mut key, access, m);
        block(g, &mut key, p.body);
    }
    key
}

pub(super) struct Shapes {
    classes: Catalog,
    table: Index<usize>,
}

fn tag(key: &mut Key, id: usize, value: usize) {
    key.symbols.push(id);
    key.symbols.push(value);
}

impl Shapes {
    pub(super) fn new() -> Self {
        Self {
            classes: Catalog::new(),
            table: Index::new(),
        }
    }

    fn put(&mut self, tag: usize, index: usize, key: Key) {
        let (class, _) = self.classes.intern(key);
        self.table.insert(tag, index, class);
    }

    fn at(&self, tag: usize, index: usize) -> usize {
        let Some(&v) = self.table.get(tag, index) else {
            unreachable!("invariant: ordered postvisit")
        };
        v
    }

    pub(super) fn node(&self, n: Node) -> usize {
        self.at(0, n.0)
    }
    pub(super) fn rows(&self, r: Rows) -> usize {
        self.at(1, r.0)
    }
    pub(super) fn list(&self, p: Patterns) -> usize {
        self.at(2, p.0)
    }
    pub(super) fn members(&self, id: Instance) -> usize {
        self.at(3, id.0)
    }
    pub(super) fn branches(&self, id: Instance) -> usize {
        self.at(4, id.0)
    }

    fn pattern(&self, key: &mut Key, p: Pattern) {
        match p.kind {
            PatternKind::Bind(b) => {
                let mode = match b.mode {
                    Mode::Normal => 0,
                    Mode::Collecting => 1,
                    Mode::Meta => 2,
                };
                tag(key, mode, b.name.0);
            }
            PatternKind::Sequence(items) => tag(key, 3, self.list(items)),
            PatternKind::List(items) => tag(key, 4, self.list(items)),
            PatternKind::Unpack(items) => tag(key, 5, self.list(items)),
            PatternKind::Number(n) => {
                key.symbols.push(6);
                key.coefficients.push(n.0);
            }
            PatternKind::Text(n) => tag(key, 7, n.0),
            PatternKind::Boolean(b) => key.symbols.push(if b { 8 } else { 9 }),
        }
    }

    fn expression(&self, g: &Graph, n: Node) -> Key {
        let mut key = Key::new();
        match g.expr(n).term {
            Term::Number(x) => {
                key.symbols.push(0);
                key.coefficients.push(x.0);
            }
            Term::Text(x, _) => tag(&mut key, 1, x.0),
            Term::Boolean(b) => key.symbols.push(if b { 2 } else { 3 }),
            Term::Empty => key.symbols.push(4),
            Term::Read(x) => tag(&mut key, 5, x.0),
            Term::Parameter(x) => tag(&mut key, 6, x.0),
            Term::Hole => key.symbols.push(7),
            Term::Grace(inner, left, right) => {
                tag(&mut key, 8, self.node(inner));
                key.symbols.push(left);
                key.symbols.push(right);
            }
            Term::Block(id) => {
                key.symbols.push(9);
                block(g, &mut key, id);
            }
            Term::Capture(r) => tag(&mut key, 10, self.rows(r)),
            Term::List(r) => tag(&mut key, 11, self.rows(r)),
            Term::Call(target, r) => {
                tag(&mut key, 12, self.node(target));
                key.symbols.push(self.rows(r));
            }
            Term::Dot {
                receiver,
                member,
                arguments,
                fallback,
                ..
            } => {
                tag(&mut key, 13, self.node(receiver));
                key.symbols.push(member.0);
                key.symbols.push(self.node(fallback));
                if let Some(r) = arguments {
                    key.symbols.push(self.rows(r));
                }
            }
            Term::Select(target, r) => {
                tag(&mut key, 14, self.node(target));
                key.symbols.push(self.rows(r));
            }
            Term::Spread(inner, _) => tag(&mut key, 15, self.node(inner)),
            Term::Unary(op, inner) => {
                tag(&mut key, 16, usize::from(op as u8));
                key.symbols.push(self.node(inner));
            }
            Term::Binary(op, l, r) => {
                tag(&mut key, 17, usize::from(op as u8));
                key.symbols.push(self.node(l));
                key.symbols.push(self.node(r));
            }
            Term::Comparison(first, chain) => {
                tag(&mut key, 18, self.node(first));
                if let Some(links) = g.links.get(chain.0) {
                    for step in links.iter() {
                        tag(
                            &mut key,
                            usize::from(step.op as u8),
                            self.node(step.operand),
                        );
                    }
                }
            }
        }
        key
    }

    fn family(&self, g: &Graph, id: Instance) -> Key {
        let mut key = Key::new();
        for arm in g.body(id).arms.iter() {
            key.symbols.push(self.list(arm.patterns));
            block(g, &mut key, arm.body);
        }
        key
    }

    pub(super) fn visit(&mut self, g: &Graph, access: &[Access], part: Part) {
        match part {
            Part::Expr(n) => {
                let key = self.expression(g, n);
                self.put(0, n.0, key);
            }
            Part::Rows(r, _) => {
                let mut key = Key::new();
                for &n in g.bundle_items(r) {
                    key.symbols.push(self.node(n));
                }
                self.put(1, r.0, key);
            }
            Part::Patterns(p) => {
                let mut key = Key::new();
                for &x in g.items(p) {
                    self.pattern(&mut key, x);
                }
                self.put(2, p.0, key);
            }
            Part::Body(id) => {
                self.put(3, id.0, declarations(g, access, id));
                if matches!(g.body(id).kind, Definition::Family) {
                    let key = self.family(g, id);
                    self.put(4, id.0, key);
                }
            }
            Part::Level(_) | Part::Head(_) => {}
        }
    }
}

impl Shapes {
    // Expression IDs can be reused after a provisional suffix is released.
    // Preserve the dictionary of exact values, drop the occurrence index.
    pub(super) fn restart(&mut self) {
        self.table = Index::new();
    }

    pub(super) fn form(&mut self, g: &Graph, id: Instance) -> usize {
        let body = g.body(id);
        let mut key = Key::new();
        key.symbols.push(self.members(id));
        key.symbols.push(self.rows(body.opens));
        match body.kind {
            Definition::Alias {
                target, reference, ..
            } => {
                key.symbols.push(0);
                key.symbols.push(self.node(target));
                key.symbols.push(if reference { 1 } else { 0 });
            }
            Definition::Family => tag(&mut key, 1, self.branches(id)),
            Definition::Inferred
            | Definition::Written
            | Definition::Branch
            | Definition::Native(_) => {
                tag(&mut key, 2, self.list(body.parameters));
                key.symbols.push(self.rows(body.output));
            }
        }
        let (class, _) = self.classes.intern(key);
        class
    }
}
