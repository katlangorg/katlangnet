//! Construct the [owner chain][law] of each retained occurrence.
//! Only the two declaration indexes participate in the direct walk.
//! Completed forwarded names never enter them.
//! conformance: ownership-ancestor-parameter-beats-farther-property,
//! conditional-branch-inline-open-does-not-leak-to-sibling-branches.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-owner-walk

#![warn(clippy::arithmetic_side_effects)]

mod declarations;
mod deferred;

use crate::budget::{Meter, Size};
use crate::catalog::{Catalog, Key};
use crate::graph::{
    Capture, Deconstruction, Definition, Graph, Instance, Member, Name, Node, Pattern, PatternKind,
    Patterns, Rows, Site, Term,
};
use crate::prelude::Prelude;
use crate::walk::{self, PatternWalk, Pending, Position};

#[derive(Clone, Copy)]
pub enum Ingress {
    Prelude,
    Math,
    Root,
    Member(Member),
    Arm(Instance, usize),
    Block(Node),
    Inline(Node),
}

/// One written edge from a body to a body inside it. An imported module can
/// have several. `Ingress` keeps the one that discovery reached first.
#[derive(Clone, Copy)]
pub(crate) struct Inner {
    pub body: Instance,
    pub site: Option<Site>,
}

#[derive(Clone, Copy)]
pub struct Occurrence {
    pub owner: Instance,
    pub parent: Option<Node>,
    pub position: Position,
    pub container: Instance,
    pub in_open: bool,
}

impl Occurrence {
    fn child(self, parent: Node, position: Position) -> Self {
        Self {
            parent: Some(parent),
            position,
            ..self
        }
    }
}

#[derive(Clone, Copy)]
pub struct Row {
    pub value: Node,
    /// The lexical owner for ordinary rows or the synthetic RHS holder.
    pub container: Instance,
    pub position: Position,
}

pub struct Level {
    /// Zero for eager elaboration. Each outer pending clause gets a separate
    /// context even if several clauses name the same module.
    pub region: usize,
    pub reaches: bool,
    pub opens_module: bool,
    pub uncertain_open: bool,
    pub fixed_list: bool,
    /// An earlier operation read this text as a part of the clause that
    /// the latest one selected. A module brings text of its own.
    judged: bool,
    pub parent: Option<Instance>,
    pub ingress: Option<Ingress>,
    pub signature: Patterns,
    pub written: Vec<Row>,
    pub occurrences: Vec<Node>,
    pub children: Vec<Instance>,
    /// Counts the bodies of all operations in the order that they were
    /// entered, from one. Zero for the prelude and an unreachable body.
    serial: usize,
}

impl Level {
    fn vacant() -> Self {
        Self {
            region: 0,
            reaches: false,
            opens_module: false,
            uncertain_open: false,
            fixed_list: true,
            judged: false,
            parent: None,
            ingress: None,
            signature: Patterns(0),
            written: Vec::new(),
            occurrences: Vec::new(),
            children: Vec::new(),
            serial: 0,
        }
    }

    fn rhs(&mut self, arena: &Graph, holder: Instance) {
        for &value in arena.bundle_items(arena.body(holder).output) {
            self.written.push(Row {
                value,
                container: holder,
                position: Position::Assignment,
            });
        }
    }

    // One monotone cursor merges hoisted RHSs and output rows. No spans are
    // inspected: a loaded document retains the same order.
    fn rows(&mut self, arena: &Graph, owner: Instance) {
        let body = arena.body(owner);
        let output = arena.bundle_items(body.output);
        let mut i = 0usize;
        for &member in body.properties.iter() {
            let child = arena.property(member).body;
            if let Some(Deconstruction::Holder(before)) = arena.body(child).assignment {
                while i < before && i < output.len() {
                    if let Some(&value) = output.get(i) {
                        self.written.push(Row {
                            value,
                            container: owner,
                            position: Position::Output(i),
                        });
                    }
                    i = i.saturating_add(1);
                }
                self.rhs(arena, child);
            }
        }
        while let Some(&value) = output.get(i) {
            self.written.push(Row {
                value,
                container: owner,
                position: Position::Output(i),
            });
            i = i.saturating_add(1);
        }
    }
}

#[derive(Clone, Copy)]
pub struct Binding {
    pub capture: Capture,
    pub written: Option<Site>,
    pub origin: Option<Site>,
}

#[derive(Clone, Copy)]
pub enum Declaration {
    Parameter(Instance, Binding),
    Property(Instance, Member),
}

#[derive(Clone, Copy)]
pub enum Chain {
    Lexical,
    OpenHead,
}

#[derive(Clone, Copy)]
pub enum At {
    Parameter(Binding),
    Property(Member),
}

/// The right side of a deconstruction is rows of the body and no
/// declaration.
fn named(arena: &Graph, id: Instance) -> Vec<Inner> {
    let mut found = Vec::new();
    for &m in arena.body(id).properties.iter() {
        let p = arena.property(m);
        if !matches!(
            arena.body(p.body).assignment,
            Some(Deconstruction::Holder(_))
        ) {
            found.push(Inner {
                body: p.body,
                site: p.site,
            });
        }
    }
    found
}

/// The declarations of a body, and its clauses.
pub(crate) fn declared(arena: &Graph, id: Instance) -> Vec<Inner> {
    let mut found = named(arena, id);
    for &arm in arena.body(id).arms.iter() {
        found.push(Inner {
            body: arm.body,
            site: None,
        });
    }
    found
}

/// The items of the bundle or the chain that an expression holds.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "every other form holds its operands itself"
)]
fn operands(arena: &Graph, term: Term) -> usize {
    match term {
        Term::Capture(rows)
        | Term::List(rows)
        | Term::Call(_, rows)
        | Term::Select(_, rows)
        | Term::Dot {
            arguments: Some(rows),
            ..
        } => arena.bundle_items(rows).len(),
        Term::Comparison(_, chain) => {
            if let Some(links) = arena.links.get(chain.0) {
                return links.len();
            }
            0
        }
        _ => 0,
    }
}

/// A body, its declarations and its patterns, without the expressions.
fn contents(arena: &Graph, id: Instance) -> Size {
    let body = arena.body(id);
    let members = body.properties.len();
    let mut nodes = members.saturating_add(2);
    let mut edges = members
        .saturating_add(arena.bundle_items(body.opens).len())
        .saturating_add(arena.bundle_items(body.output).len())
        .saturating_add(arena.items(body.parameters).len());
    for arm in body.arms.iter() {
        nodes = nodes.saturating_add(1);
        edges = edges.saturating_add(arena.items(arm.patterns).len());
    }
    Size { nodes, edges }
}

fn choose(parameter: Option<Binding>, property: Option<Member>) -> Option<At> {
    match (parameter, property) {
        (Some(p), _) => Some(At::Parameter(p)),
        (None, Some(m)) => Some(At::Property(m)),
        (None, None) => None,
    }
}

pub(crate) fn pair(first: usize, second: usize) -> Key {
    let mut key = Key::new();
    key.symbols.push(first);
    key.symbols.push(second);
    key
}

pub(crate) struct Index<T> {
    keys: Catalog,
    entries: Vec<T>,
}

impl<T> Index<T> {
    pub(crate) fn new() -> Self {
        Self {
            keys: Catalog::new(),
            entries: Vec::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn insert(&mut self, first: usize, second: usize, value: T) -> bool {
        let (_, fresh) = self.keys.intern(pair(first, second));
        if fresh {
            self.entries.push(value);
        }
        fresh
    }

    /// The newest value of a key wins.
    pub(crate) fn replace(&mut self, first: usize, second: usize, value: T) {
        let (id, fresh) = self.keys.intern(pair(first, second));
        if fresh {
            self.entries.push(value);
        } else if let Some(entry) = self.entries.get_mut(id) {
            *entry = value;
        }
    }

    pub(crate) fn get(&self, first: usize, second: usize) -> Option<&T> {
        if let Some(id) = self.keys.find(&pair(first, second)) {
            return self.entries.get(id);
        }
        None
    }
}

/// The levels of a program. A selected clause adds the levels of its
/// loaded body. Those that an earlier operation entered do not change.
pub struct Scopes {
    pub levels: Vec<Level>,
    /// The bodies of the latest operation. Containers precede contents.
    pub order: Vec<Instance>,
    /// How many bodies the earlier operations entered.
    earlier: usize,
    /// No expression of the latest operation has a smaller number.
    pub(crate) start: usize,
    pub regions: Vec<Instance>,
    unused: Vec<bool>,
    pub sites: Vec<Option<Occurrence>>,
    properties: Index<Member>,
    captures: Index<Binding>,
    inferred: Index<Binding>,
    excluded: Index<()>,
    indexed: Vec<bool>,
    /// Dependence on pending modules is discovered after ownership.
    /// Marks survive selection. Nodes beyond this prefix are unmarked.
    module_reads: Vec<bool>,
}

impl Scopes {
    fn new() -> Self {
        Self {
            levels: Vec::new(),
            order: Vec::new(),
            earlier: 0,
            start: 0,
            regions: Vec::new(),
            unused: Vec::new(),
            sites: Vec::new(),
            properties: Index::new(),
            captures: Index::new(),
            inferred: Index::new(),
            excluded: Index::new(),
            indexed: Vec::new(),
            module_reads: Vec::new(),
        }
    }

    /// Make room for every body, expression and list of the graph.
    fn extend(&mut self, arena: &Graph) {
        while self.levels.len() < arena.bodies.len() {
            self.levels.push(Level::vacant());
        }
        while self.sites.len() < arena.nodes.len() {
            self.sites.push(None);
        }
        while self.indexed.len() < arena.patterns.len() {
            self.indexed.push(false);
        }
    }

    /// The position of a body in the order of the latest operation. An
    /// earlier operation completed every other body that it can reach.
    pub(crate) fn place(&self, id: Instance) -> Option<usize> {
        let serial = self.level(id).serial;
        if serial > self.earlier {
            return Some(serial.saturating_sub(self.earlier).saturating_sub(1));
        }
        None
    }

    /// Whether the latest operation entered a body.
    pub(crate) fn current(&self, id: Instance) -> bool {
        matches!(self.levels.get(id.0), Some(level) if level.serial > self.earlier)
    }

    /// Whether any operation entered a body.
    pub(crate) fn entered(&self, id: Instance) -> bool {
        matches!(self.levels.get(id.0), Some(level) if level.serial != 0)
    }

    /// Whether an earlier operation entered a body. A later walk that
    /// meets such a module does not go into it again.
    pub(crate) fn before(&self, id: Instance) -> bool {
        self.entered(id) && !self.current(id)
    }

    /// How many written expressions the latest operation entered.
    pub(crate) fn fresh(&self) -> usize {
        let mut total = 0usize;
        for &id in self.order.iter() {
            total = total.saturating_add(self.level(id).occurrences.len());
        }
        total
    }

    fn lowest(&self) -> usize {
        let mut found = self.sites.len();
        for &id in self.order.iter() {
            for &n in self.level(id).occurrences.iter() {
                if n.0 < found {
                    found = n.0;
                }
            }
        }
        found
    }

    /// The bodies of the latest operation, measured as a graph is.
    pub(crate) fn size(&self, arena: &Graph) -> Size {
        let mut total = Size::none();
        for &id in self.order.iter() {
            total = total.with(contents(arena, id));
            for &n in self.level(id).occurrences.iter() {
                let items = operands(arena, arena.expr(n).term);
                total = total.with(Size {
                    nodes: 1,
                    edges: items.saturating_add(1),
                });
            }
        }
        total
    }

    /// The body that holds all others of the latest operation.
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    pub(crate) fn first(&self) -> Option<Instance> {
        if let Some(&id) = self.order.get(0) {
            return Some(id);
        }
        None
    }

    /// # Panics
    /// The level must have been allocated together with this graph.
    pub fn level(&self, owner: Instance) -> &Level {
        let Some(level) = self.levels.get(owner.0) else {
            unreachable!("invariant: one level per algorithm instance")
        };
        level
    }

    fn edit(&mut self, owner: Instance) -> &mut Level {
        let Some(level) = self.levels.get_mut(owner.0) else {
            unreachable!("invariant: one level per algorithm instance")
        };
        level
    }

    /// Returns no occurrence for an unreachable parser scratch node.
    pub fn site(&self, node: Node) -> Option<Occurrence> {
        match self.sites.get(node.0) {
            Some(&found) => found,
            None => None,
        }
    }

    /// The blocks that the open targets of a body write.
    pub(crate) fn opened(&self, arena: &Graph, id: Instance) -> Vec<Inner> {
        let mut found = Vec::new();
        for &n in self.level(id).occurrences.iter() {
            let e = arena.expr(n);
            if let Term::Block(body) = e.term
                && matches!(self.site(n), Some(at) if at.in_open)
            {
                found.push(Inner { body, site: e.site });
            }
        }
        found
    }

    /// The slot an expression fills. A Grace marker around a name leaves
    /// it in the slot of the marked expression.
    pub(crate) fn position(&self, node: Node) -> Option<Position> {
        let mut cursor = node;
        while let Some(edge) = self.site(cursor) {
            if let Some(parent) = edge.parent
                && matches!(edge.position, Position::Grace)
            {
                cursor = parent;
            } else {
                return Some(edge.position);
            }
        }
        None
    }

    /// Exact declaration in this level, irrespective of visibility.
    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    pub fn member(&self, owner: Instance, name: Name) -> Option<Member> {
        match self.properties.get(owner.0, name.0) {
            Some(&m) => Some(m),
            None => None,
        }
    }

    /// Index the new signatures once. Detected and completed lookups
    /// share the index without overwriting the earlier observation.
    pub(crate) fn complete(&mut self, arena: &Graph) {
        self.extend(arena);
        let mut i = 0usize;
        while let Some(&id) = self.order.get(i) {
            let ps = arena.body(id).parameters;
            if let Some(known) = self.indexed.get_mut(ps.0)
                && !*known
            {
                *known = true;
                self.register_signature(arena, ps);
            }
            i = i.saturating_add(1);
        }
    }

    /// The actual post-rewrite parameters, including the clause's
    /// own head on the separate branch level.
    pub fn completed(&self, arena: &Graph, id: Instance, name: Name) -> Option<Binding> {
        let ps = if matches!(self.level(id).ingress, Some(Ingress::Arm(..))) {
            self.level(id).signature
        } else {
            arena.body(id).parameters
        };
        if let Some(&b) = self.captures.get(ps.0, name.0) {
            return Some(b);
        }
        None
    }

    /// The written or detected binding at this owner, prior to lifting.
    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    pub fn binding(&self, owner: Instance, name: Name) -> Option<Binding> {
        let signature = self.level(owner).signature;
        if let Some(&b) = self.captures.get(signature.0, name.0) {
            return Some(b);
        }
        match self.inferred.get(owner.0, name.0) {
            Some(&b) => Some(b),
            None => None,
        }
    }

    fn here(&self, owner: Instance, name: Name, chain: Chain) -> Option<At> {
        let parameter = if matches!(chain, Chain::OpenHead)
            && matches!(self.level(owner).ingress, Some(Ingress::Root))
        {
            None
        } else {
            self.binding(owner, name)
        };
        choose(parameter, self.member(owner, name))
    }

    /// The one direct owner walk. A miss permits a separate open lookup.
    /// # Panics
    /// The starting level must belong to this source graph.
    pub fn select(&self, start: Instance, name: Name, chain: Chain) -> Option<Declaration> {
        let mut current = Some(start);
        while let Some(owner) = current {
            match self.here(owner, name, chain) {
                Some(At::Parameter(p)) => return Some(Declaration::Parameter(owner, p)),
                Some(At::Property(m)) => return Some(Declaration::Property(owner, m)),
                None => current = self.level(owner).parent,
            }
        }
        None
    }

    /// The one closed-list availability check. Pattern shape belongs to
    /// the callee. Each capture must have a lexical parameter source.
    pub(crate) fn supplies(
        &self,
        arena: &Graph,
        owner: Instance,
        ps: Patterns,
        meter: &mut Meter,
    ) -> bool {
        let mut cursor = PatternWalk::start(ps);
        while let Some(p) = cursor.next(arena) {
            if let PatternKind::Bind(b) = p.kind {
                if !meter.read(1) {
                    return false;
                }
                if !matches!(
                    self.select(owner, b.name, Chain::Lexical),
                    Some(Declaration::Parameter(..))
                ) {
                    return false;
                }
            }
        }
        true
    }

    pub(crate) fn excluded(&self, id: Instance, name: Name) -> bool {
        self.excluded.get(id.0, name.0).is_some()
    }

    pub(crate) fn exclude(&mut self, id: Instance, name: Name) -> bool {
        self.excluded.insert(id.0, name.0, ())
    }

    /// Record an inferred parameter, or move it to its final occurrence.
    pub(crate) fn promote(&mut self, owner: Instance, binding: Binding) {
        self.inferred
            .replace(owner.0, binding.capture.name.0, binding);
    }

    fn register_pattern(&mut self, signature: Patterns, pattern: Pattern) {
        if let PatternKind::Bind(capture) = pattern.kind {
            let b = Binding {
                capture,
                written: pattern.written,
                origin: pattern.origin,
            };
            self.captures.insert(signature.0, capture.name.0, b);
        }
    }

    fn register(
        &mut self,
        arena: &Graph,
        owner: Instance,
        parent: Option<Instance>,
        ingress: Ingress,
        signature: Patterns,
    ) {
        let level = self.edit(owner);
        level.parent = parent;
        level.ingress = Some(ingress);
        level.signature = signature;
        level.rows(arena, owner);
        for &m in arena.body(owner).properties.iter() {
            self.properties.insert(owner.0, arena.property(m).name.0, m);
        }
        if let Some(indexed) = self.indexed.get_mut(signature.0)
            && !*indexed
        {
            *indexed = true;
            self.register_signature(arena, signature);
        }
    }

    fn register_signature(&mut self, arena: &Graph, signature: Patterns) {
        let mut work = PatternWalk::start(signature);
        while let Some(pattern) = work.next(arena) {
            self.register_pattern(signature, pattern);
        }
    }

    fn enlist(&mut self, body: Instance) {
        self.order.push(body);
        let serial = self.earlier.saturating_add(self.order.len());
        self.edit(body).serial = serial;
    }

    /// Begin another operation over a graph that has grown.
    fn reopen(&mut self, arena: &Graph) {
        self.earlier = self.earlier.saturating_add(self.order.len());
        self.order = Vec::new();
        self.extend(arena);
    }
}

/// One clause of a family.
#[derive(Clone, Copy)]
pub(crate) struct Clause {
    pub(crate) family: Instance,
    pub(crate) index: usize,
}

impl Clause {
    fn head(self, arena: &Graph) -> Patterns {
        match arena.body(self.family).arms.get(self.index) {
            Some(arm) => arm.patterns,
            None => Patterns(0),
        }
    }
}

#[derive(Clone, Copy)]
struct Entry {
    body: Instance,
    parent: Instance,
    ingress: Ingress,
    signature: Patterns,
}

#[derive(Clone, Copy)]
enum Task {
    Enter(Entry),
    Visit(Node, Occurrence),
    Children(Node, Occurrence, usize),
}

struct Builder {
    scopes: Scopes,
    work: Pending<Task>,
    prelude: Prelude,
}

impl Builder {
    fn begin(&mut self, arena: &Graph, body: Instance, parent: Instance, ingress: Ingress) {
        self.work.push(Task::Enter(Entry {
            body,
            parent,
            ingress,
            signature: arena.body(body).parameters,
        }));
    }

    fn rows(&mut self, body: Instance) {
        let rows = &self.scopes.level(body).written;
        let mut i = rows.len();
        while i != 0 {
            i = i.saturating_sub(1);
            if let Some(&row) = rows.get(i) {
                let edge = Occurrence {
                    owner: body,
                    parent: None,
                    position: row.position,
                    container: row.container,
                    in_open: false,
                };
                self.work.push(Task::Visit(row.value, edge));
            }
        }
    }

    fn opens(&mut self, arena: &Graph, body: Instance, targets: Rows) {
        let items = arena.bundle_items(targets);
        let mut i = items.len();
        while i != 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = items.get(i) {
                let edge = Occurrence {
                    owner: body,
                    parent: None,
                    position: Position::Open,
                    container: body,
                    in_open: true,
                };
                self.work.push(Task::Visit(n, edge));
            }
        }
    }

    fn branches(&mut self, arena: &Graph, family: Instance, parent: Instance) {
        let arms = &arena.body(family).arms;
        let mut i = arms.len();
        while i != 0 {
            i = i.saturating_sub(1);
            if let Some(&arm) = arms.get(i) {
                self.work.push(Task::Enter(Entry {
                    body: arm.body,
                    parent,
                    ingress: Ingress::Arm(family, i),
                    signature: arm.patterns,
                }));
            }
        }
    }

    fn properties(&mut self, arena: &Graph, owner: Instance) {
        let properties = &arena.body(owner).properties;
        let mut i = properties.len();
        while i != 0 {
            i = i.saturating_sub(1);
            if let Some(&m) = properties.get(i) {
                let body = arena.property(m).body;
                if !matches!(arena.body(body).assignment, Some(Deconstruction::Holder(_))) {
                    self.begin(arena, body, owner, Ingress::Member(m));
                }
            }
        }
    }

    fn enter(&mut self, arena: &Graph, entry: Entry) {
        let Entry {
            body,
            parent,
            ingress,
            signature,
        } = entry;
        if self.scopes.level(body).ingress.is_some() {
            return;
        }
        let lexical = if arena.body(body).module.is_some() {
            self.prelude.owner
        } else {
            parent
        };
        self.scopes
            .register(arena, body, Some(lexical), ingress, signature);
        self.scopes.enlist(body);
        let container = match ingress {
            Ingress::Arm(family, _) => family,
            Ingress::Inline(n) => {
                if let Some(site) = self.scopes.site(n) {
                    site.owner
                } else {
                    parent
                }
            }
            Ingress::Prelude
            | Ingress::Math
            | Ingress::Root
            | Ingress::Member(_)
            | Ingress::Block(_) => parent,
        };
        self.scopes.enter_region(arena, body, container);
        self.scopes.edit(container).children.push(body);
        let a = arena.body(body);
        if matches!(a.kind, Definition::Family) {
            self.branches(arena, body, parent);
        } else {
            self.rows(body);
            self.properties(arena, body);
            self.opens(arena, body, a.opens);
        }
    }

    fn visit(&mut self, arena: &Graph, n: Node, edge: Occurrence) {
        let Some(slot) = self.scopes.sites.get_mut(n.0) else {
            unreachable!("invariant: edge in the retained graph")
        };
        if slot.is_some() {
            return;
        }
        *slot = Some(edge);
        self.scopes.edit(edge.owner).occurrences.push(n);
        if let Term::Block(body) = arena.expr(n).term {
            if edge.in_open {
                self.begin(arena, body, self.prelude.owner, Ingress::Inline(n));
            } else {
                self.begin(arena, body, edge.owner, Ingress::Block(n));
            }
        } else {
            self.work.push(Task::Children(n, edge, 0));
        }
    }

    fn step(&mut self, arena: &Graph, task: Task) {
        match task {
            Task::Enter(entry) => self.enter(arena, entry),
            Task::Visit(n, edge) => self.visit(arena, n, edge),
            Task::Children(n, edge, i) => {
                if let Some((child, position)) = walk::child(arena, arena.expr(n).term, i) {
                    self.work.push(Task::Children(n, edge, i.saturating_add(1)));
                    self.work.push(Task::Visit(child, edge.child(n, position)));
                }
            }
        }
    }

    fn run(mut self, arena: &Graph) -> Scopes {
        while let Some(&task) = self.work.pop() {
            self.step(arena, task);
        }
        if !self.scopes.regions.is_empty() {
            self.scopes
                .inspect(arena, arena.property(self.prelude.directive).name);
        }
        self.scopes
    }
}

pub(crate) fn build(arena: &Graph, prelude: Prelude, root: Option<Instance>) -> Scopes {
    let mut scopes = Scopes::new();
    scopes.extend(arena);
    let mut builder = Builder {
        scopes,
        work: Pending::new(),
        prelude,
    };
    builder
        .scopes
        .register(arena, prelude.owner, None, Ingress::Prelude, Patterns(0));
    builder.scopes.register(
        arena,
        prelude.math,
        Some(prelude.owner),
        Ingress::Math,
        Patterns(0),
    );
    if let Some(body) = root {
        builder.begin(arena, body, prelude.owner, Ingress::Root);
    }
    builder.run(arena)
}

/// Add the levels of one loaded clause body below its family.
pub(crate) fn resume(
    arena: &Graph,
    prelude: Prelude,
    mut prior: Scopes,
    body: Instance,
    place: Clause,
) -> Scopes {
    prior.reopen(arena);
    let parent = match prior.level(place.family).parent {
        Some(around) => around,
        None => prelude.owner,
    };
    let mut builder = Builder {
        scopes: prior,
        work: Pending::new(),
        prelude,
    };
    builder.work.push(Task::Enter(Entry {
        body,
        parent,
        ingress: Ingress::Arm(place.family, place.index),
        signature: place.head(arena),
    }));
    let mut scopes = builder.run(arena);
    scopes.start = scopes.lowest();
    scopes
}
