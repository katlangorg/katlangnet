//! [Bare forwarding][law] is a contract on an entire written row.
//! A destination capture can use a top-level capture of this body or an
//! unshadowed lexical parameter. Rebuilding a structural argument requires
//! one of the body's *own* top-level contracts, including its delimiters.
//! conformance: bare-forwarding-never-renames-a-parameter,
//! bare-forwarding-never-reshapes-a-structural-parameter,
//! hunt-forwarding-closed-bare-row-uses-enclosing-parameter.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#callable-aliases-and-bare-forwarding-forwarding-preserves-bindings-and-structural-kind-fwd-02-septemberoctober-2026

use super::{
    Builder, Catalog, Demand, Graph, Index, Instance, Key, Map, Meter, Mode, Node, PatternKind,
    PatternWalk, Patterns, Rewrites, Scopes, Selection, Source,
};
use crate::graph::{Capture, Pattern};
use crate::signature::{InvalidFamily, Signature};

/// One group per refused row. A group can use the same positions as a
/// sibling and still have a different count after its own bindings.
#[derive(Clone, Copy)]
pub struct Missing {
    pub first: usize,
    pub end: usize,
    pub count: usize,
}

#[derive(Clone, Copy)]
pub struct Omission {
    pub parameter: usize,
    pub bound: bool,
    unless: Option<crate::graph::Name>,
}

pub(super) struct Ordinary {
    first: usize,
    end: usize,
    names: Index<()>,
}

#[derive(Clone, Copy)]
pub enum Problem {
    Unsupplied(Demand, Missing),
    Family(Node, Instance, InvalidFamily, bool),
}

#[derive(Clone, Copy)]
pub struct Fault {
    pub owner: Instance,
    pub problem: Problem,
}

#[derive(Clone, Copy)]
enum Verdict {
    Reuse(Source),
    Structure,
    Omit,
    Missing(bool),
}

struct Contract {
    captures: Index<Source>,
    shapes: Catalog,
}

fn group(arena: &Graph, key: &mut Key, tag: usize, items: Patterns) -> Patterns {
    key.symbols.push(tag);
    key.symbols.push(arena.items(items).len());
    items
}

// Prefix arities make this encoding injective, including empty groups.
// One symbol tags each kind, then its name or its number of children.
fn encode(arena: &Graph, p: Pattern, key: &mut Key) -> Option<Patterns> {
    match p.kind {
        PatternKind::Bind(b) => {
            key.symbols.push(match b.mode {
                Mode::Normal => 0,
                Mode::Collecting => 1,
                Mode::Meta => 2,
            });
            key.symbols.push(b.name.0);
            None
        }
        PatternKind::Sequence(items) => Some(group(arena, key, 3, items)),
        PatternKind::List(items) => Some(group(arena, key, 4, items)),
        PatternKind::Unpack(items) => Some(group(arena, key, 5, items)),
        // Literal branches may name some positions. A group containing
        // a literal cannot be the contract of an ordinary parameter.
        PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {
            key.symbols.push(6);
            None
        }
    }
}

fn describe(arena: &Graph, p: Pattern) -> Key {
    let mut key = Key::new();
    if let Some(items) = encode(arena, p, &mut key) {
        let mut cursor = PatternWalk::start(items);
        while let Some(item) = cursor.next(arena) {
            encode(arena, item, &mut key);
        }
    }
    key
}

impl Contract {
    fn new(arena: &Graph, scopes: &Scopes, owner: Instance) -> Self {
        let mut captures = Index::new();
        let mut shapes = Catalog::new();
        for &p in arena.items(scopes.level(owner).signature) {
            if let PatternKind::Bind(b) = p.kind {
                captures.insert(
                    b.name.0,
                    0,
                    Source {
                        owner,
                        mode: b.mode,
                    },
                );
            } else {
                shapes.intern(describe(arena, p));
            }
        }
        Self { captures, shapes }
    }

    fn capture(&self, live: &Rewrites, scopes: &Scopes, id: Instance, b: Capture) -> Verdict {
        if let Some(&v) = self.captures.get(b.name.0, 0) {
            return Verdict::Reuse(v);
        }
        if scopes.binding(id, b.name).is_some() {
            return Verdict::Missing(true);
        }
        if let Some(v) = live.binding(scopes, id, b.name) {
            return Verdict::Reuse(v);
        }
        if matches!(b.mode, Mode::Collecting) {
            Verdict::Omit
        } else {
            Verdict::Missing(false)
        }
    }
}

fn children(p: Pattern) -> Option<Patterns> {
    match p.kind {
        PatternKind::Sequence(items) | PatternKind::List(items) | PatternKind::Unpack(items) => {
            Some(items)
        }
        PatternKind::Bind(_)
        | PatternKind::Number(_)
        | PatternKind::Text(_)
        | PatternKind::Boolean(_) => None,
    }
}

impl Builder {
    // A name inside a rebuilt pattern has a slot of its own. It never
    // decides how a parameter of the same name is passed.
    fn supply(&mut self, b: Capture, src: Source, slot: usize) {
        self.source.insert(b.name.0, slot, src);
        if matches!(b.mode, Mode::Collecting)
            && !matches!(src.mode, Mode::Collecting)
            && self.ordinary.insert(b.name.0, 0, ())
        {
            self.key.symbols.push(b.name.0);
        }
    }

    fn group(&mut self, arena: &Graph, id: Instance, ps: Patterns) {
        let mut cursor = PatternWalk::start(ps);
        while let Some(p) = cursor.next(arena) {
            if let PatternKind::Bind(b) = p.kind {
                self.supply(
                    b,
                    Source {
                        owner: id,
                        mode: b.mode,
                    },
                    1,
                );
            }
        }
    }
}

impl Ordinary {
    fn supplied(&self, seen: &mut Index<()>, p: Pattern) -> bool {
        if let PatternKind::Bind(b) = p.kind
            && self.names.get(b.name.0, 0).is_some()
        {
            return seen.insert(b.name.0, 0, ());
        }
        false
    }

    fn remaining(&self, items: &[Pattern], meter: &mut Meter) -> usize {
        let mut seen = Index::new();
        let mut count = self.end.saturating_sub(self.first);
        let mut i = 0usize;
        while i < items.len() && meter.failure.is_none() {
            if meter.spend(1)
                && let Some(&p) = items.get(i)
                && self.supplied(&mut seen, p)
            {
                count = count.saturating_sub(1);
            }
            i = i.saturating_add(1);
        }
        count
    }
}

impl Rewrites {
    /// A shared position belongs to this row only if the row itself
    /// lacks that name. Only flat, written lists use this representation.
    pub fn omission(&self, scopes: &Scopes, owner: Instance, i: usize) -> Option<Omission> {
        if let Some(&v) = self.omissions.get(i) {
            if let Some(name) = v.unless
                && scopes.binding(owner, name).is_some()
            {
                return None;
            }
            return Some(v);
        }
        None
    }

    // Ordinary names have one verdict per distinct spelling. The owner
    // walk outside two sibling rows starts at the same level. Keep the
    // still-missing positions in declaration order, indexed by name.
    fn ordinary(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        parent: Instance,
        patterns: Patterns,
        meter: &mut Meter,
    ) {
        let items = arena.items(patterns);
        let mut plain = true;
        let mut i = 0usize;
        while plain && let Some(p) = items.get(i) {
            plain = meter.spend(1)
                && matches!(p.kind, PatternKind::Bind(b) if matches!(b.mode, Mode::Normal));
            i = i.saturating_add(1);
        }
        if !plain || !meter.allocate(6) {
            return;
        }
        let first = self.omissions.len();
        let mut names = Index::new();
        i = 0;
        while meter.failure.is_none()
            && let Some(&p) = items.get(i)
        {
            if let PatternKind::Bind(b) = p.kind
                && names.get(b.name.0, 0).is_none()
                && !matches!(
                    scopes.select(parent, b.name, super::Chain::Lexical),
                    Some(super::Declaration::Parameter(..))
                )
                && meter.allocate(4)
            {
                names.insert(b.name.0, 0, ());
                self.omissions.push(Omission {
                    parameter: i,
                    bound: false,
                    unless: Some(b.name),
                });
            }
            i = i.saturating_add(1);
        }
        if meter.failure.is_some() {
            return;
        }
        let end = self.omissions.len();
        self.ordinary
            .insert(parent.0, patterns.0, Ordinary { first, end, names });
    }

    // Subtract only names supplied at the top level, once each. Nested
    // patterns or local declarations need the full shape/shadowing walk.
    fn refused_ordinary(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        owner: Instance,
        d: Demand,
        meter: &mut Meter,
    ) -> bool {
        let level = scopes.level(owner);
        let Some(parent) = level.parent else {
            return false;
        };
        let row = arena.body(owner);
        if !matches!(row.kind, super::Definition::Written)
            || !row.properties.is_empty()
            || row.parameters.0 != level.signature.0
        {
            return false;
        }
        let items = arena.items(level.signature);
        let mut flat = true;
        let mut i = 0usize;
        while flat && let Some(p) = items.get(i) {
            flat = matches!(p.kind, PatternKind::Bind(_));
            i = i.saturating_add(1);
        }
        if !flat {
            return false;
        }
        if self.ordinary.get(parent.0, d.patterns.0).is_none() {
            self.ordinary(arena, scopes, parent, d.patterns, meter);
        }
        let Some(index) = self.ordinary.get(parent.0, d.patterns.0) else {
            return false;
        };
        let count = index.remaining(items, meter);
        if count == 0 || meter.failure.is_some() || !meter.allocate(2) {
            return false;
        }
        let missing = Missing {
            first: index.first,
            end: index.end,
            count,
        };
        self.issues.push(Fault {
            owner,
            problem: Problem::Unsupplied(d, missing),
        });
        true
    }

    fn any_bound(&self, arena: &Graph, scopes: &Scopes, id: Instance, p: Pattern) -> bool {
        let mut found = false;
        if let Some(items) = children(p) {
            let mut cursor = PatternWalk::start(items);
            while let Some(item) = cursor.next(arena) {
                if let PatternKind::Bind(b) = item.kind
                    && self.binding(scopes, id, b.name).is_some()
                {
                    found = true;
                }
            }
        }
        found
    }

    fn verdict(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        own: &Contract,
        id: Instance,
        p: Pattern,
    ) -> Verdict {
        if let PatternKind::Bind(b) = p.kind {
            return own.capture(self, scopes, id, b);
        }
        if own.shapes.find(&describe(arena, p)).is_some() {
            Verdict::Structure
        } else {
            Verdict::Missing(self.any_bound(arena, scopes, id, p))
        }
    }

    fn arguments(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        owner: Instance,
        d: Demand,
        meter: &mut Meter,
    ) -> Option<Builder> {
        if self.refused_ordinary(arena, scopes, owner, d, meter) || meter.failure.is_some() {
            return None;
        }
        let own = Contract::new(arena, scopes, owner);
        let mut missing = Catalog::new();
        let mut b = Builder::new(true);
        let mut supplied = false;
        let first = self.omissions.len();
        let items = arena.items(d.patterns);
        let mut i = 0usize;
        while i < items.len() && meter.failure.is_none() {
            if meter.spend(1)
                && let Some(&p) = items.get(i)
            {
                match self.verdict(arena, scopes, &own, owner, p) {
                    Verdict::Reuse(src) => {
                        supplied = true;
                        if let PatternKind::Bind(c) = p.kind {
                            b.supply(c, src, 0);
                        }
                    }
                    Verdict::Structure => {
                        supplied = true;
                        if let Some(items) = children(p) {
                            b.group(arena, owner, items);
                        }
                    }
                    Verdict::Omit => {}
                    Verdict::Missing(bound) => {
                        if missing.intern(describe(arena, p)).1 {
                            let cost = if first == self.omissions.len() { 3 } else { 1 };
                            if meter.allocate(cost) {
                                self.omissions.push(Omission {
                                    parameter: i,
                                    bound,
                                    unless: None,
                                });
                            }
                        }
                    }
                }
            }
            i = i.saturating_add(1);
        }
        let end = self.omissions.len();
        if first < end {
            let missing = Missing {
                first,
                end,
                count: end.saturating_sub(first),
            };
            self.issues.push(Fault {
                owner,
                problem: Problem::Unsupplied(d, missing),
            });
            None
        } else if !supplied || meter.failure.is_some() {
            None
        } else {
            Some(b)
        }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    pub(super) fn sources(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        id: Instance,
        d: Demand,
        meter: &mut Meter,
    ) -> Option<Builder> {
        let mut builder = Builder::new(false);
        let mut cursor = PatternWalk::start(d.patterns);
        while let Some(p) = cursor.next(arena) {
            if meter.spend(1)
                && let PatternKind::Bind(b) = p.kind
            {
                let Some(src) = self.binding(scopes, id, b.name) else {
                    return None;
                };
                builder.supply(b, src, 0);
            }
        }
        if meter.failure.is_some() {
            None
        } else {
            Some(builder)
        }
    }

    pub(super) fn forward(
        &mut self,
        arena: &mut Graph,
        map: &mut Map,
        scopes: &Scopes,
        choices: &Selection,
        at: (Instance, Node),
        meter: &mut Meter,
    ) -> Node {
        let (owner, n) = at;
        let usage = choices.system.usage(n);
        let Some(callee) = usage.callee else { return n };
        let closed = crate::signature::closed(arena, owner);
        let lone = closed
            && scopes.level(owner).written.len() == 1
            && matches!(arena.only(arena.body(owner).output),Some(row) if row.0==n.0);
        if let Signature::Family(why) = choices.system.signature(callee) {
            if (lone || (!closed && choices.value(usage.role))) && meter.allocate(2) {
                self.issues.push(Fault {
                    owner,
                    problem: Problem::Family(n, callee, why, lone),
                });
            }
            return n;
        }
        if !lone {
            return n;
        }
        let Some(patterns) = choices.contract(callee) else {
            return n;
        };
        if arena.items(patterns).is_empty() {
            return n;
        }
        let d = Demand {
            reference: n,
            callee,
            patterns,
        };
        let Some(mut builder) = self.arguments(arena, scopes, owner, d, meter) else {
            return n;
        };
        let args = builder.build(arena, map, patterns);
        let call = super::invoke(arena, map, n, args);
        self.applications.push(super::Application {
            owner,
            demand: d,
            call,
            arguments: args,
            forwarding: true,
        });
        call
    }
}
