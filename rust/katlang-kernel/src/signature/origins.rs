//! [R1 origins][law] are determined by the selected first provider.
//! For a first-provider cycle the entire provider graph contributes
//! roots. No record from an arbitrary approximation round survives.
//! conformance: hunt-lifting-cycle-settles-as-one-signature,
//! hunt-lifting-cycle-declaration-order-unobservable.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#recursive-parameter-inference-x-04-plain-a-agree-r1-origins-owner-direction-2026-11-05

mod nested;
pub(super) use nested::replaced;

use super::lists::{self, Lift};
use super::{
    Answer, Graph, Index, Instance, Key, Meter, Mode, Name, Pattern, PatternKind, Patterns,
    Pending, System, shapes,
};
use crate::budget::Stop;
use crate::catalog::{self, Table};
use crate::graph::{Capture, Record};
use crate::walk::PatternWalk;

#[derive(Clone, Copy)]
pub struct Root {
    pub provider: Instance,
    pub parameter: Pattern,
    at: Address,
}

pub struct Cycle {
    pub name: Name,
    pub equations: Vec<Key>,
    pub roots: Vec<Root>,
}

#[derive(Clone, Copy)]
struct Address(Patterns, usize);

impl Address {
    /// The entry at this place. A parameter that is still new there is the
    /// formal parameter of the place, as `Graph::signature` records it.
    fn read(self, arena: &Graph) -> Pattern {
        let Some(&p) = arena.items(self.0).get(self.1) else {
            unreachable!("invariant: selected capture belongs to the indexed list")
        };
        if let PatternKind::Bind(mut b) = p.kind
            && matches!(b.record, Record::New)
        {
            b.record = Record::Formal(self.0, self.1);
            return Pattern {
                kind: PatternKind::Bind(b),
                ..p
            };
        }
        p
    }
}

/// The first capture of each name, once per list.
pub(super) struct Directory {
    indexed: Index<()>,
    first: Index<Address>,
}

impl Directory {
    pub(super) fn new() -> Self {
        Self {
            indexed: Index::new(),
            first: Index::new(),
        }
    }

    fn visit(&mut self, arena: &Graph, patterns: Patterns, meter: &mut Meter) {
        if self.indexed.insert(patterns.0, 0, ()) {
            let mut work = PatternWalk::start(patterns);
            while let Some((list, i, p)) = work.located(arena) {
                if let PatternKind::Bind(b) = p.kind
                    && meter.allocate(1)
                {
                    self.first.insert(patterns.0, b.name.0, Address(list, i));
                }
            }
        }
    }

    fn lookup(&self, ps: Patterns, name: Name) -> Option<Address> {
        if let Some(&at) = self.first.get(ps.0, name.0) {
            Some(at)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy)]
enum Edge {
    Leaf(Root),
    Via(usize),
}

struct Vertex {
    at: Address,
    member: usize,
    equation: Key,
    name: Name,
    edges: Vec<Edge>,
    resolved: Option<Pattern>,
}

pub(super) struct Component {
    addresses: Index<usize>,
    nodes: Vec<Vertex>,
    lifts: Vec<Vec<Lift>>,
}

struct Roots {
    seen: catalog::Catalog,
    items: Vec<Root>,
}

/// The identity of a root. What has no source site and no record is known
/// by the place that showed it.
fn root_key(root: Root) -> catalog::Key {
    let mut key = catalog::Key::new();
    let p = root.parameter;
    if let Some(s) = p.origin {
        key.symbols.push(0);
        key.symbols.push(s.unit.0);
        key.symbols.push(s.span.start.0);
        key.symbols.push(s.span.end.0);
    } else if let PatternKind::Bind(b) = p.kind {
        let r = match b.original {
            None => b.record,
            Some(origin) => origin,
        };
        match r {
            Record::Qualified(list, i) => {
                key.symbols.push(4);
                key.symbols.push(list.0);
                key.symbols.push(i);
            }
            Record::Formal(list, i) | Record::Adapted(list, i) => {
                key.symbols.push(1);
                key.symbols.push(list.0);
                key.symbols.push(i);
            }
            Record::Detected(n) => {
                key.symbols.push(2);
                key.symbols.push(n.0);
            }
            Record::Cycle(i) => {
                key.symbols.push(3);
                key.symbols.push(i);
            }
            Record::New => {
                key.symbols.push(1);
                key.symbols.push(root.at.0.0);
                key.symbols.push(root.at.1);
            }
        }
    } else {
        key.symbols.push(5);
        key.symbols.push(root.at.0.0);
        key.symbols.push(root.at.1);
    }
    key
}

impl Roots {
    fn add(&mut self, root: Root, meter: &mut Meter) {
        if meter.spend(1) && self.seen.intern(root_key(root)).1 {
            self.items.push(root);
        }
    }

    fn expand(&mut self, root: Root, previous: &[Cycle], meter: &mut Meter) {
        if let PatternKind::Bind(b) = root.parameter.kind {
            let origin = match b.original {
                None => b.record,
                Some(r) => r,
            };
            if let Record::Cycle(index) = origin
                && let Some(cycle) = previous.get(index)
            {
                for &leaf in cycle.roots.iter() {
                    self.add(leaf, meter);
                }
                return;
            }
        }
        self.add(root, meter);
    }
}

fn tag(mode: Mode) -> usize {
    match mode {
        Mode::Normal => 0,
        Mode::Collecting => 1,
        Mode::Meta => 2,
    }
}

/// The entry that shows an origin in the kind its list needs. One group
/// writes one entry for each origin and kind. Absent if the list shows
/// the origin already at this place.
fn leaf(
    settled: Pattern,
    origin: Pattern,
    at: Address,
    token: Patterns,
    known: &mut Table<Pattern>,
) -> Option<Pattern> {
    let place = (at.0, at.1);
    if lists::same_declaration(settled, origin, place) {
        return None;
    }
    let PatternKind::Bind(old) = settled.kind else {
        return None;
    };
    let PatternKind::Bind(mut b) = origin.kind else {
        return None;
    };
    let mut key = catalog::Key::new();
    lists::declare(origin, place, &mut key);
    key.symbols.push(tag(old.mode));
    if let Some(&leaf) = known.get(&key) {
        return Some(leaf);
    }
    b.entry = token.0;
    if !shapes::same_mode(b.mode, old.mode) {
        if b.original.is_none() {
            b.original = Some(b.record);
        }
        b.record = Record::Adapted(token, known.len());
        b.mode = old.mode;
        if !matches!(old.mode, Mode::Collecting) {
            b.marker = None;
        }
    }
    let leaf = Pattern {
        kind: PatternKind::Bind(b),
        ..origin
    };
    known.insert(key, leaf);
    Some(leaf)
}

impl Component {
    pub(super) fn new() -> Self {
        Self {
            addresses: Index::new(),
            nodes: Vec::new(),
            lifts: Vec::new(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    fn at(&self, i: usize) -> &Vertex {
        let Some(vertex) = self.nodes.get(i) else {
            unreachable!("invariant: selected provider node")
        };
        vertex
    }

    pub(super) fn add(
        &mut self,
        arena: &Graph,
        dir: &mut Directory,
        member: (Key, Patterns, Answer),
        lifts: Vec<Lift>,
        meter: &mut Meter,
    ) {
        let (k, own, answer) = member;
        let position = self.lifts.len();
        dir.visit(arena, own, meter);
        for lift in lifts.iter() {
            dir.visit(arena, lift.list, meter);
        }
        self.lifts.push(lifts);
        if !answer.lifted {
            return;
        }
        let mut work = PatternWalk::start(answer.patterns);
        while let Some((list, i, p)) = work.located(arena) {
            if let PatternKind::Bind(b) = p.kind
                && dir.lookup(own, b.name).is_none()
                && self.addresses.get(k.0, b.name.0).is_none()
                && meter.allocate(1)
            {
                self.addresses.insert(k.0, b.name.0, self.nodes.len());
                self.nodes.push(Vertex {
                    at: Address(list, i),
                    member: position,
                    equation: k,
                    name: b.name,
                    edges: Vec::new(),
                    resolved: None,
                });
            }
        }
    }

    fn providers(
        &self,
        arena: &Graph,
        dir: &Directory,
        system: &System,
        index: usize,
        meter: &mut Meter,
    ) -> Vec<Edge> {
        let mut edges = Vec::new();
        let name = self.at(index).name;
        let Some(lifts) = self.lifts.get(self.at(index).member) else {
            unreachable!("invariant: a member keeps its lifted callees")
        };
        for d in lifts.iter() {
            if meter.read(1)
                && let Some(at) = dir.lookup(d.list, name)
            {
                if let Some(other) = system.key(d.callee)
                    && let Some(&vertex) = self.addresses.get(other.0, name.0)
                {
                    edges.push(Edge::Via(vertex));
                } else {
                    edges.push(Edge::Leaf(Root {
                        provider: d.callee,
                        parameter: at.read(arena),
                        at,
                    }));
                }
            }
        }
        edges
    }

    pub(super) fn link(
        &mut self,
        arena: &Graph,
        dir: &Directory,
        system: &System,
        meter: &mut Meter,
    ) {
        let mut i = 0usize;
        while i < self.nodes.len() && meter.failure.is_none() {
            let edges = self.providers(arena, dir, system, i, meter);
            if meter.allocate(edges.len())
                && let Some(vertex) = self.nodes.get_mut(i)
            {
                vertex.edges = edges;
            }
            i = i.saturating_add(1);
        }
    }

    /// Every source of the cycle. The first record found stands for its
    /// declaration, so the members go first and their callees follow.
    fn roots(
        &self,
        path: &[usize],
        offset: usize,
        earlier: &[Cycle],
        meter: &mut Meter,
    ) -> Vec<Root> {
        let mut roots = Roots {
            seen: catalog::Catalog::new(),
            items: Vec::new(),
        };
        let mut queue = Vec::new();
        for (i, &v) in path.iter().enumerate() {
            if i >= offset {
                queue.push(v);
            }
        }
        let mut seen = Index::new();
        let mut next = 0usize;
        while let Some(&i) = queue.get(next) {
            if meter.spend(1) && seen.insert(i, 0, ()) {
                self.expand(i, earlier, &mut roots, &mut queue, meter);
            }
            next = next.saturating_add(1);
        }
        roots.items
    }

    fn expand(
        &self,
        i: usize,
        earlier: &[Cycle],
        roots: &mut Roots,
        queue: &mut Vec<usize>,
        meter: &mut Meter,
    ) {
        let mut j = 0usize;
        while let Some(&edge) = self.at(i).edges.get(j) {
            match edge {
                Edge::Leaf(root) => roots.expand(root, earlier, meter),
                Edge::Via(next) => queue.push(next),
            }
            j = j.saturating_add(1);
        }
    }

    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn cycle(
        &self,
        current: usize,
        path: &[usize],
        offset: usize,
        cycles: &mut Vec<Cycle>,
        meter: &mut Meter,
    ) -> Pattern {
        let roots = self.roots(path, offset, cycles, meter);
        if roots.len() == 1
            && let Some(&only) = roots.get(0)
        {
            return only.parameter;
        }
        let mut equations = Vec::new();
        for (i, &v) in path.iter().enumerate() {
            if i >= offset {
                equations.push(self.at(v).equation);
            }
        }
        let name = self.at(current).name;
        let index = cycles.len();
        cycles.push(Cycle {
            name,
            equations,
            roots,
        });
        Pattern {
            kind: PatternKind::Bind(Capture {
                record: Record::Cycle(index),
                original: None,
                name,
                mode: Mode::Normal,
                marker: None,
                hole: false,
                entry: 0,
            }),
            written: None,
            origin: None,
        }
    }

    /// The origin that the first providers lead to. A lifted parameter
    /// without a provider stops the operation at its own equation.
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn trace(
        &self,
        start: usize,
        path: &mut Vec<usize>,
        cycles: &mut Vec<Cycle>,
        meter: &mut Meter,
    ) -> Option<Pattern> {
        let mut visited = Index::new();
        let mut i = start;
        loop {
            if let Some(known) = self.at(i).resolved {
                return Some(known);
            }
            if let Some(&offset) = visited.get(i, 0) {
                return Some(self.cycle(i, path, offset, cycles, meter));
            }
            visited.insert(i, 0, path.len());
            path.push(i);
            match self.at(i).edges.get(0) {
                Some(Edge::Leaf(r)) => return Some(r.parameter),
                Some(Edge::Via(next)) => i = *next,
                None => {
                    meter.stop(Stop::Unconfirmed(self.at(i).equation.0));
                    return None;
                }
            }
        }
    }

    fn fill(&mut self, path: &[usize], value: Pattern) {
        for &i in path {
            if let Some(node) = self.nodes.get_mut(i) {
                node.resolved = Some(value);
            }
        }
    }

    pub(super) fn derive(&mut self, cycles: &mut Vec<Cycle>, meter: &mut Meter) {
        let mut i = 0usize;
        while i < self.nodes.len() && meter.failure.is_none() {
            if self.at(i).resolved.is_none() {
                let mut path = Vec::new();
                if let Some(origin) = self.trace(i, &mut path, cycles, meter) {
                    self.fill(&path, origin);
                }
            }
            i = i.saturating_add(1);
        }
    }

    /// The captures of each member that show another origin, by name.
    pub(super) fn changes(&self, arena: &mut Graph, keys: &[Key]) -> Vec<Index<Pattern>> {
        let token = arena.signature(Vec::new());
        let mut known = Table::new();
        let mut out = Vec::new();
        for _k in keys {
            out.push(Index::new());
        }
        for node in self.nodes.iter() {
            if let Some(origin) = node.resolved
                && let Some(p) = leaf(node.at.read(arena), origin, node.at, token, &mut known)
                && let Some(change) = out.get_mut(node.member)
            {
                change.insert(node.name.0, 0, p);
            }
        }
        out
    }
}
