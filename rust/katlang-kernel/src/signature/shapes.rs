//! Pattern completion uses [ordinary forwarding][law] at every round.
//! No choice depends on the shape or the spelling of a different binder.
//! conformance: implicit-forwarding-is-by-binding-name,
//! forwarding-reuses-a-captured-ancestor-parameter.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#formula-lifting-is-by-binding-name-september-2026

use super::{
    Answer, Equation, Graph, Index, Instance, Mode, Name, Pattern, PatternKind, Patterns, Pending,
    Scopes, System, Violation,
};
use crate::graph::{Capture, Record};
use crate::walk::PatternWalk;

/// Whether a call has to supply an argument. A list of several items
/// always asks for one. A single item does unless it collects.
#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
pub(crate) fn requires(arena: &Graph, ps: Patterns) -> bool {
    let items = arena.items(ps);
    if items.len() == 1
        && let Some(&item) = items.get(0)
    {
        return !collecting(item);
    }
    !items.is_empty()
}

fn collecting(item: Pattern) -> bool {
    matches!(item.kind,PatternKind::Bind(b) if matches!(b.mode,Mode::Collecting))
}

#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
fn singleton(items: &[Pattern]) -> Option<Pattern> {
    if items.len() == 1
        && let Some(&v) = items.get(0)
        && !collecting(v)
    {
        return Some(v);
    }
    None
}

#[derive(Clone, Copy)]
enum Step {
    Item(Patterns, usize, Patterns),
    Close(Pattern, Patterns, Patterns),
}

pub(super) fn child(p: Pattern) -> Option<Patterns> {
    match p.kind {
        PatternKind::Sequence(items) | PatternKind::List(items) | PatternKind::Unpack(items) => {
            Some(items)
        }
        PatternKind::Bind(_)
        | PatternKind::Number(_)
        | PatternKind::Boolean(_)
        | PatternKind::Text(_) => None,
    }
}

fn put(arena: &mut Graph, parent: Patterns, p: Pattern) {
    let Some(list) = arena.patterns.get_mut(parent.0) else {
        unreachable!("invariant: newly allocated pattern group")
    };
    list.push(p);
}

fn same_item(arena: &Graph, p: Pattern, kept: Patterns, i: usize) -> bool {
    if let Some(sub) = child(p) {
        if let Some(&q) = arena.items(kept).get(i)
            && let Some(same) = child(q)
        {
            return sub.0 == same.0;
        }
        return false;
    }
    !matches!(p.kind,PatternKind::Bind(b) if matches!(b.mode,Mode::Meta))
}

fn unchanged(arena: &Graph, group: Pattern, kept: Patterns) -> bool {
    let Some(list) = child(group) else {
        return false;
    };
    if arena.items(list).len() != arena.items(kept).len() {
        return false;
    }
    for (i, &p) in arena.items(list).iter().enumerate() {
        if !same_item(arena, p, kept, i) {
            return false;
        }
    }
    true
}

fn close(arena: &Graph, original: Pattern, kept: Patterns) -> Option<Pattern> {
    let items = arena.items(kept);
    if items.is_empty() {
        return None;
    }
    // A group that keeps every capture lifts as itself. Its own rule
    // still judges it, so a written singleton is not repaired here.
    if unchanged(arena, original, kept) {
        return Some(original);
    }
    if matches!(original.kind, PatternKind::Sequence(_))
        && let Some(first) = singleton(items)
    {
        return Some(first);
    }
    let updated = match original.kind {
        PatternKind::Sequence(_) => PatternKind::Sequence(kept),
        PatternKind::List(_) => PatternKind::List(kept),
        PatternKind::Unpack(_) => PatternKind::Unpack(kept),
        PatternKind::Bind(_)
        | PatternKind::Number(_)
        | PatternKind::Boolean(_)
        | PatternKind::Text(_) => return None,
    };
    Some(Pattern {
        kind: updated,
        written: None,
        origin: original.origin,
    })
}

struct Composition {
    /// Absent for a merge that no body owns.
    owner: Option<Instance>,
    seen: Index<()>,
    groups: Index<()>,
    output: Patterns,
    work: Pending<Step>,
}

pub(super) fn copy_own(arena: &Graph, ps: Patterns) -> Vec<Pattern> {
    let mut out = Vec::new();
    for &p in arena.items(ps) {
        out.push(p);
    }
    out
}

/// Every name that the list binds, at any depth.
pub(super) fn names(arena: &Graph, ps: Patterns) -> Index<()> {
    let mut seen = Index::new();
    let mut cursor = PatternWalk::start(ps);
    while let Some(p) = cursor.next(arena) {
        if let PatternKind::Bind(b) = p.kind {
            seen.insert(b.name.0, 0, ());
        }
    }
    seen
}

/// Another record of the same declaration, which binds one plain value.
fn plain(mut b: Capture, list: Patterns, i: usize) -> Capture {
    if b.original.is_none() {
        b.original = Some(b.record);
    }
    b.record = Record::Adapted(list, i);
    b.mode = Mode::Normal;
    b.marker = None;
    b
}

impl Composition {
    fn new(arena: &mut Graph, eq: &Equation) -> Self {
        let own = copy_own(arena, eq.own);
        let seen = names(arena, eq.own);
        Self {
            owner: Some(eq.owner),
            seen,
            groups: Index::new(),
            output: arena.signature(own),
            work: Pending::new(),
        }
    }

    fn reuses(&self, scopes: &Scopes, name: Name) -> bool {
        if let Some(owner) = self.owner {
            return System::forwardable(scopes, owner, name).is_some();
        }
        false
    }

    fn item(&mut self, arena: &mut Graph, scopes: &Scopes, p: Pattern, parent: Patterns) {
        if let PatternKind::Bind(mut b) = p.kind {
            if !self.reuses(scopes, b.name) && self.seen.insert(b.name.0, 0, ()) {
                if matches!(b.mode, Mode::Meta) {
                    b = plain(b, self.output, b.name.0);
                }
                put(
                    arena,
                    parent,
                    Pattern {
                        kind: PatternKind::Bind(b),
                        ..p
                    },
                );
            }
        } else if let Some(children) = child(p)
            && self.groups.insert(children.0, 0, ())
        {
            let new = arena.signature(Vec::new());
            self.work.push(Step::Close(p, new, parent));
            self.work.push(Step::Item(children, 0, new));
        }
    }

    fn merge(&mut self, arena: &mut Graph, scopes: &Scopes, source: Patterns) {
        self.work.push(Step::Item(source, 0, self.output));
        while let Some(&step) = self.work.pop() {
            match step {
                Step::Item(list, i, parent) => {
                    if let Some(&p) = arena.items(list).get(i) {
                        self.work
                            .push(Step::Item(list, i.saturating_add(1), parent));
                        self.item(arena, scopes, p, parent);
                    }
                }
                Step::Close(p, kept, parent) => {
                    if let Some(group) = close(arena, p, kept) {
                        put(arena, parent, group);
                    }
                }
            }
        }
    }
}

pub(crate) fn multiple(items: &[Pattern]) -> Option<Violation> {
    let mut first = None;
    for &p in items {
        if let PatternKind::Bind(b) = p.kind
            && collecting(p)
        {
            if let Some(previous) = first {
                return Some(Violation::Multiple(previous, b.name));
            }
            first = Some(b.name);
        }
    }
    None
}

/// One inspection for signature completion and admission. A second visit
/// to a shared group contributes its repeated names. A third cannot change
/// singleton, collector, repeated-name or META validity.
#[derive(Clone, Copy)]
pub(crate) struct Inspection {
    pub(crate) rule: Option<Violation>,
    pub(crate) singleton: Option<crate::graph::Site>,
    /// The location of the first capture, absent if that capture has none.
    pub(crate) first: Option<crate::graph::Site>,
    pub(crate) binds: bool,
    pub(crate) direct: bool,
    pub(crate) meta: bool,
    pub(crate) invalid_meta: bool,
    pub(crate) literal: bool,
    pub(crate) unpack: bool,
}

struct Validity {
    names: Index<Mode>,
    groups: Index<()>,
    repeated: Option<Name>,
    multiple: Option<Violation>,
    pending: Pending<(Patterns, usize)>,
    result: Inspection,
}

impl Validity {
    fn bind(&mut self, p: Pattern, b: Capture, outer: bool) {
        if !self.result.binds {
            self.result.binds = true;
            self.result.first = p.written;
        }
        let collector = collecting(p);
        if outer && collector {
            self.result.direct = true;
        }
        if matches!(b.mode, Mode::Meta) {
            self.result.meta = true;
            if !outer {
                self.result.invalid_meta = true;
            }
        }
        if let Some(&earlier) = self.names.get(b.name.0, 0) {
            if self.repeated.is_none() && (collector || matches!(earlier, Mode::Collecting)) {
                self.repeated = Some(b.name);
            }
            if matches!(earlier, Mode::Meta) || matches!(b.mode, Mode::Meta) {
                self.result.invalid_meta = true;
            }
        } else {
            self.names.insert(b.name.0, 0, b.mode);
        }
    }

    /// The second use of a shared group repeats its names. A third use
    /// adds no violation, so a group opens at most twice.
    fn enter(&mut self, arena: &Graph, children: Patterns) {
        if self.groups.insert(children.0, 0, ()) || self.groups.insert(children.0, 1, ()) {
            if self.multiple.is_none() {
                self.multiple = multiple(arena.items(children));
            }
            self.pending.push((children, 0));
        }
    }

    fn visit(&mut self, arena: &Graph, p: Pattern, outer: bool) {
        match p.kind {
            PatternKind::Bind(b) => self.bind(p, b, outer),
            PatternKind::Sequence(children) => {
                if self.result.rule.is_none() && singleton(arena.items(children)).is_some() {
                    self.result.rule = Some(Violation::Singleton);
                    self.result.singleton = p.written;
                }
                self.enter(arena, children);
            }
            PatternKind::List(children) => self.enter(arena, children),
            PatternKind::Unpack(children) => {
                self.result.unpack = true;
                self.enter(arena, children);
            }
            PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {
                self.result.literal = true;
            }
        }
    }

    fn check_levels(&mut self, arena: &Graph, head: Patterns) {
        while let Some(&(list, i)) = self.pending.pop() {
            if let Some(&p) = arena.items(list).get(i) {
                self.pending.push((list, i.saturating_add(1)));
                self.visit(arena, p, list.0 == head.0);
            }
        }
    }
}

pub(crate) fn inspect(arena: &Graph, patterns: Patterns) -> Inspection {
    let mut check = Validity {
        names: Index::new(),
        groups: Index::new(),
        repeated: None,
        multiple: multiple(arena.items(patterns)),
        pending: Pending::new(),
        result: Inspection {
            rule: None,
            singleton: None,
            first: None,
            binds: false,
            direct: false,
            meta: false,
            invalid_meta: false,
            literal: false,
            unpack: false,
        },
    };
    check.pending.push((patterns, 0));
    check.check_levels(arena, patterns);
    if check.result.rule.is_none() {
        check.result.rule = check.multiple;
        if check.multiple.is_none()
            && let Some(n) = check.repeated
        {
            check.result.rule = Some(Violation::Repeated(n));
        }
    }
    check.result
}

pub(crate) fn violation(arena: &Graph, patterns: Patterns) -> Option<Violation> {
    inspect(arena, patterns).rule
}

fn replace(arena: &mut Graph, list: Patterns, i: usize, b: Capture) {
    if let Some(items) = arena.patterns.get_mut(list.0)
        && let Some(entry) = items.get_mut(i)
    {
        entry.kind = PatternKind::Bind(b);
    }
}

/// The clauses of a family vote on binders that no other list holds.
pub(super) fn vote(arena: &mut Graph, list: Patterns) {
    let mut i = 0usize;
    while let Some(&p) = arena.items(list).get(i) {
        if let PatternKind::Bind(mut b) = p.kind {
            b.record = Record::Qualified(list, i);
            replace(arena, list, i, b);
        }
        i = i.saturating_add(1);
    }
}

// Each incoming group is already a valid level. A filter can delete a
// capture, collapse a sequence to a non-collector or keep its delimiters.
// Only concatenation at the outermost level can add a second collector.
fn recover(arena: &mut Graph, patterns: Patterns) {
    let mut seen = false;
    let mut i = 0usize;
    while let Some(&p) = arena.items(patterns).get(i) {
        if let PatternKind::Bind(b) = p.kind
            && collecting(p)
        {
            if seen {
                replace(arena, patterns, i, plain(b, patterns, i));
            }
            seen = true;
        }
        i = i.saturating_add(1);
    }
}

/// The list whose later collectors bind one plain value each.
pub(super) fn recovered(arena: &mut Graph, list: Patterns) -> Patterns {
    let copy = arena.signature(copy_own(arena, list));
    recover(arena, copy);
    copy
}

/// The lists in order, without a name that is taken or repeated.
pub(super) fn merged(
    arena: &mut Graph,
    scopes: &Scopes,
    lists: &[Patterns],
    taken: Index<()>,
) -> Patterns {
    let mut merge = Composition {
        owner: None,
        seen: taken,
        groups: Index::new(),
        output: arena.signature(Vec::new()),
        work: Pending::new(),
    };
    for &list in lists {
        merge.merge(arena, scopes, list);
    }
    merge.output
}

pub(super) fn answer(arena: &Graph, ps: Patterns) -> Answer {
    Answer {
        patterns: ps,
        joined: ps,
        violation: None,
        lifted: false,
        requires: requires(arena, ps),
    }
}

pub(super) fn compose(
    arena: &mut Graph,
    scopes: &Scopes,
    eq: &Equation,
    lifted: &[Answer],
) -> Answer {
    if lifted.is_empty() {
        return answer(arena, eq.own);
    }
    let mut merged = Composition::new(arena, eq);
    for &source in lifted {
        merged.merge(arena, scopes, source.patterns);
    }
    let ps = merged.output;
    if arena.items(ps).len() == arena.items(eq.own).len() {
        return answer(arena, eq.own);
    }
    let issue = violation(arena, ps);
    let mut joined = ps;
    if issue.is_some() {
        let before = copy_own(arena, ps);
        joined = arena.signature(before);
        recover(arena, ps);
    }
    Answer {
        patterns: ps,
        joined,
        violation: issue,
        lifted: true,
        requires: requires(arena, ps),
    }
}

pub(super) fn same_mode(a: Mode, b: Mode) -> bool {
    matches!(
        (a, b),
        (Mode::Normal, Mode::Normal)
            | (Mode::Collecting, Mode::Collecting)
            | (Mode::Meta, Mode::Meta)
    )
}

fn same_pattern(
    a: Pattern,
    b: Pattern,
    pending: &mut Pending<(Patterns, Patterns, usize)>,
) -> bool {
    match (a.kind, b.kind) {
        (PatternKind::Bind(x), PatternKind::Bind(y)) => {
            x.name.0 == y.name.0 && same_mode(x.mode, y.mode)
        }
        (PatternKind::Sequence(x), PatternKind::Sequence(y))
        | (PatternKind::List(x), PatternKind::List(y))
        | (PatternKind::Unpack(x), PatternKind::Unpack(y)) => {
            pending.push((x, y, 0));
            true
        }
        (PatternKind::Number(x), PatternKind::Number(y)) => x.same_representation(y),
        (PatternKind::Text(x), PatternKind::Text(y)) => x.0 == y.0,
        (PatternKind::Boolean(x), PatternKind::Boolean(y)) => x == y,
        _ => false,
    }
}

fn same_violation(a: Option<Violation>, b: Option<Violation>) -> bool {
    matches!(
        (a, b),
        (None, None)
            | (Some(Violation::Singleton), Some(Violation::Singleton))
            | (Some(Violation::Multiple(..)), Some(Violation::Multiple(..)))
            | (Some(Violation::Repeated(_)), Some(Violation::Repeated(_)))
    )
}

pub(super) fn same(arena: &Graph, a: Answer, b: Answer) -> bool {
    if !same_violation(a.violation, b.violation) {
        return false;
    }
    let mut pending = Pending::new();
    pending.push((a.patterns, b.patterns, 0));
    while let Some(&(x, y, i)) = pending.pop() {
        if x.0 != y.0 {
            if arena.items(x).len() != arena.items(y).len() {
                return false;
            }
            if let Some(&p) = arena.items(x).get(i)
                && let Some(&q) = arena.items(y).get(i)
            {
                pending.push((x, y, i.saturating_add(1)));
                if !same_pattern(p, q, &mut pending) {
                    return false;
                }
            }
        }
    }
    true
}
