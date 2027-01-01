//! [Formula lifting][law] fixes what a completed list binds. This module
//! decides which lists are one list, and with them which calls share
//! their synthesized arguments. One sequence of callee lists is merged
//! once, for every body that takes it over. A body adds only a head.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#formula-lifting-is-by-binding-name-september-2026

use super::{
    Answer, Equation, Graph, Index, Instance, Meter, Name, Pattern, PatternKind, Patterns, Read,
    Scopes, System, shapes,
};
use crate::catalog::{Key as Contents, Table};
use crate::graph::{Definition, Record};
use crate::overlay::Map;
use crate::scope::pair;
use crate::walk::PatternWalk;

/// A completed list is a head of its own before one shared list. A list
/// without a head is the shared list itself.
#[derive(Clone, Copy)]
pub struct Form {
    pub head: usize,
    pub shared: Patterns,
}

/// A callee whose parameters a body takes over, at one of its reads.
#[derive(Clone, Copy)]
pub(super) struct Lift {
    pub(super) read: usize,
    pub(super) callee: Instance,
    pub(super) list: Patterns,
}

pub(super) struct Lists {
    pub(super) forms: Index<Form>,
    contents: Table<Patterns>,
    merged: Table<Option<Patterns>>,
    parts: Table<Option<Patterns>>,
    views: Table<Patterns>,
    facts: Table<Answer>,
}

/// The declaration of the entry at a place of a list. A group is known by
/// its own list. A new parameter is the formal parameter of its place, and
/// a literal is known by its place alone.
fn declaration(p: Pattern, at: (Patterns, usize)) -> (usize, usize, usize) {
    match p.kind {
        PatternKind::Bind(b) => match b.record {
            Record::New => (0, at.0.0, at.1),
            Record::Formal(ps, j) => (0, ps.0, j),
            Record::Adapted(ps, j) => (1, ps.0, j),
            Record::Qualified(ps, j) => (7, ps.0, j),
            Record::Cycle(i) => (2, i, 0),
            Record::Detected(n) => (3, n.0, 0),
        },
        PatternKind::Sequence(v) => (4, v.0, 0),
        PatternKind::List(v) => (5, v.0, 0),
        PatternKind::Unpack(v) => (6, v.0, 0),
        PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {
            (8, at.0.0, at.1)
        }
    }
}

pub(super) fn declare(p: Pattern, at: (Patterns, usize), key: &mut Contents) {
    let (kind, id, i) = declaration(p, at);
    key.symbols.push(kind);
    key.symbols.push(id);
    key.symbols.push(i);
}

/// Whether two entries that one place can show have one declaration.
pub(super) fn same_declaration(p: Pattern, q: Pattern, at: (Patterns, usize)) -> bool {
    let (a, b, c) = declaration(p, at);
    let (x, y, z) = declaration(q, at);
    a == x && b == y && c == z
}

/// The identity of one entry of a list.
fn mark(p: Pattern, at: (Patterns, usize), key: &mut Contents) {
    declare(p, at, key);
    if let PatternKind::Bind(b) = p.kind {
        key.symbols.push(b.entry);
    }
}

/// The names of the first entries that the body itself binds, each once.
fn bound(
    arena: &Graph,
    scopes: &Scopes,
    eq: &Equation,
    own: &Index<()>,
    list: Patterns,
    end: usize,
) -> Vec<Name> {
    let mut names = Vec::new();
    let mut seen = Index::new();
    let mut within = true;
    let mut patterns = PatternWalk::start(list);
    while let Some((at, i, p)) = patterns.located(arena) {
        if at.0 == list.0 && i >= end {
            within = false;
        }
        if within
            && let PatternKind::Bind(b) = p.kind
            && (own.get(b.name.0, 0).is_some()
                || System::forwardable(scopes, eq.owner, b.name).is_some())
            && seen.insert(b.name.0, 0, ())
        {
            names.push(b.name);
        }
    }
    names
}

fn excluding(names: &[Name]) -> Index<()> {
    let mut taken = Index::new();
    for &name in names {
        taken.insert(name.0, 0, ());
    }
    taken
}

fn before(arena: &Graph, list: Patterns, end: usize) -> Vec<Pattern> {
    let mut out = Vec::new();
    for (i, &p) in arena.items(list).iter().enumerate() {
        if i < end {
            out.push(p);
        }
    }
    out
}

impl Lists {
    /// The lists of one operation. Those of earlier ones keep their form.
    pub(super) fn new(forms: Index<Form>) -> Self {
        Self {
            forms,
            contents: Table::new(),
            merged: Table::new(),
            parts: Table::new(),
            views: Table::new(),
            facts: Table::new(),
        }
    }

    /// The one shared list with exactly these entries.
    pub(super) fn flat(&mut self, arena: &Graph, list: Patterns) -> Patterns {
        let mut key = Contents::new();
        for (i, &p) in arena.items(list).iter().enumerate() {
            mark(p, (list, i), &mut key);
        }
        if let Some(&known) = self.contents.get(&key) {
            return known;
        }
        self.contents.insert(key, list);
        let form = Form {
            head: 0,
            shared: list,
        };
        self.forms.insert(list.0, 0, form);
        list
    }

    fn remaining(&mut self, arena: &Graph, list: Patterns) -> Option<Patterns> {
        if arena.items(list).is_empty() {
            None
        } else {
            Some(self.flat(arena, list))
        }
    }

    /// The list of a callee that no equation completes, as this
    /// reference names it. The votes of a family give each path binders
    /// of its own.
    pub(super) fn view(
        &mut self,
        arena: &mut Graph,
        map: &Map,
        read: Read,
        list: Patterns,
    ) -> Patterns {
        let mut key = pair(list.0, 0);
        map.view_key(arena, read.reference, &mut key);
        if let Some(&known) = self.views.get(&key) {
            return known;
        }
        let fresh = map.qualified(arena, read.reference)
            && matches!(arena.body(read.identity).kind, Definition::Family);
        let copy = arena.signature(shapes::copy_own(arena, list));
        if fresh {
            shapes::vote(arena, copy);
        }
        self.views.insert(key, copy);
        copy
    }

    /// What the callees supply together, whichever body takes it over.
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn tail(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        lifts: &[Lift],
    ) -> Option<(Patterns, Form)> {
        if lifts.len() == 1
            && let Some(&only) = lifts.get(0)
            && let Some(&form) = self.forms.get(only.list.0, 0)
        {
            return Some((only.list, form));
        }
        let mut key = Contents::new();
        let mut lists = Vec::new();
        for &lift in lifts {
            key.symbols.push(lift.list.0);
            lists.push(lift.list);
        }
        let found = if let Some(&known) = self.merged.get(&key) {
            known
        } else {
            let list = shapes::merged(arena, scopes, &lists, Index::new());
            let tail = self.remaining(arena, list);
            self.merged.insert(key, tail);
            tail
        };
        if let Some(shared) = found {
            return Some((shared, Form { head: 0, shared }));
        }
        None
    }

    fn part(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        list: Patterns,
        names: &[Name],
    ) -> Option<Patterns> {
        if names.is_empty() {
            return Some(list);
        }
        let mut key = Contents::new();
        key.symbols.push(list.0);
        for &name in names {
            key.symbols.push(name.0);
        }
        if let Some(&known) = self.parts.get(&key) {
            return known;
        }
        let rest = shapes::merged(arena, scopes, &[list], excluding(names));
        let part = self.remaining(arena, rest);
        self.parts.insert(key, part);
        part
    }

    fn compose(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        eq: &Equation,
        lifts: &[Lift],
    ) -> Patterns {
        let Some((tail, form)) = self.tail(arena, scopes, lifts) else {
            return eq.own;
        };
        let own = shapes::names(arena, eq.own);
        let ahead = bound(arena, scopes, eq, &own, tail, form.head);
        let width = arena.items(form.shared).len();
        let within = bound(arena, scopes, eq, &own, form.shared, width);
        let mut items = shapes::copy_own(arena, eq.own);
        if items.is_empty() && ahead.is_empty() && within.is_empty() {
            return tail;
        }
        let mut local = before(arena, tail, form.head);
        if !ahead.is_empty() {
            let list = arena.signature(local);
            let kept = shapes::merged(arena, scopes, &[list], excluding(&ahead));
            local = shapes::copy_own(arena, kept);
        }
        for &p in local.iter() {
            items.push(p);
        }
        let head = items.len();
        if let Some(shared) = self.part(arena, scopes, form.shared, &within) {
            if head == 0 {
                return shared;
            }
            for &p in arena.items(shared) {
                items.push(p);
            }
            let list = arena.signature(items);
            self.forms.insert(list.0, 0, Form { head, shared });
            return list;
        }
        if local.is_empty() {
            return eq.own;
        }
        let list = arena.signature(items);
        self.flat(arena, list)
    }

    /// The completed list of one body over these callees.
    pub(super) fn complete(
        &mut self,
        arena: &mut Graph,
        scopes: &Scopes,
        eq: &Equation,
        lifts: &[Lift],
        meter: &mut Meter,
    ) -> Answer {
        let mut key = pair(eq.owner.0, eq.own.0);
        for &lift in lifts {
            key.symbols.push(lift.read);
            key.symbols.push(lift.list.0);
        }
        if let Some(&known) = self.facts.get(&key) {
            return known;
        }
        let mut list = self.compose(arena, scopes, eq, lifts);
        let lifted = list.0 != eq.own.0;
        if !lifted && !arena.items(list).is_empty() {
            // Its callers still see a list of its own for these callees.
            let own = shapes::copy_own(arena, list);
            list = arena.signature(own);
        }
        let mut fact = shapes::answer(arena, list);
        if lifted {
            fact.lifted = true;
            fact.violation = shapes::violation(arena, list);
            if fact.violation.is_some() {
                let valid = shapes::recovered(arena, list);
                fact.patterns = self.flat(arena, valid);
                fact.requires = shapes::requires(arena, fact.patterns);
            }
        }
        if meter.allocate(arena.items(fact.patterns).len().saturating_add(1)) {
            self.facts.insert(key, fact);
        }
        fact
    }
}
