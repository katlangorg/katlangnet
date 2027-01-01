//! What a module can still change in the [written text of a clause][law]
//! that loads it. A check on a declaration of the clause is made before
//! the clause is selected only if everything that the declaration reads
//! stays as written. This is a closure over the names of the text. An
//! edge can only make a check wait.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility

use super::collect::reads_fallback;
use super::crossing::{Crossings, View, denoted, head};
use super::paths::selection;
use super::{
    Definition, Exposure, Graph, Index, Instance, Meter, Name, Node, Pending, References,
    Resolution, Rows, Scopes, Selection, Term,
};
use crate::graph::Deconstruction;
use crate::modules;
use crate::scope::Ingress;
use crate::walk::child;

#[derive(Clone, Copy)]
struct Part(usize);

/// One piece of the text. Its value reads less than all that is written
/// in it, which is what a path through the piece can select.
#[derive(Clone, Copy)]
struct Piece {
    value: Part,
    text: Part,
}

pub(super) struct Reads {
    changes: Vec<bool>,
    /// The piece that each body of a clause is the value of.
    pieces: Index<Piece>,
    complete: bool,
}

impl Reads {
    pub(super) fn none() -> Self {
        Self {
            changes: Vec::new(),
            pieces: Index::new(),
            complete: false,
        }
    }

    /// Whether the text alone gives what a declaration requires.
    pub(super) fn fixed(&self, id: Instance) -> bool {
        if self.complete
            && let Some(&p) = self.pieces.get(id.0, 0)
        {
            return matches!(self.changes.get(p.value.0), Some(false));
        }
        false
    }
}

struct Clause {
    changes: Vec<bool>,
    readers: Vec<Vec<Part>>,
    pieces: Index<Piece>,
    /// What the targets of an open list lead through.
    targets: Index<Piece>,
    /// The lists that a level infers, and those around it.
    lists: Index<Part>,
    provided: Index<()>,
    /// The levels with an open that can be a module.
    modules: Index<()>,
    /// The same levels, and all around them.
    inside: Index<()>,
    /// The levels below one of them.
    under: Index<()>,
    seen: Index<()>,
    work: Pending<Part>,
    paths: Crossings,
}

fn infers(arena: &Graph, id: Instance) -> bool {
    matches!(
        arena.body(id).kind,
        Definition::Inferred | Definition::Alias { .. }
    )
}

fn holders(arena: &Graph, id: Instance) -> Vec<Instance> {
    let mut found = Vec::new();
    for &m in arena.body(id).properties.iter() {
        let body = arena.property(m).body;
        if matches!(arena.body(body).assignment, Some(Deconstruction::Holder(_))) {
            found.push(body);
        }
    }
    found
}

impl Clause {
    fn part(&mut self) -> Part {
        let part = Part(self.changes.len());
        self.changes.push(false);
        self.readers.push(Vec::new());
        part
    }

    fn edge(&mut self, from: Part, reader: Part) {
        if let Some(list) = self.readers.get_mut(from.0) {
            list.push(reader);
        }
    }

    fn piece(&mut self) -> Piece {
        let value = self.part();
        let text = self.part();
        self.edge(value, text);
        Piece { value, text }
    }

    fn read(&mut self, from: Piece, reader: Piece, through: bool) {
        self.edge(if through { from.text } else { from.value }, reader.value);
        self.edge(from.text, reader.text);
    }

    fn change(&mut self, part: Part) {
        if let Some(slot) = self.changes.get_mut(part.0)
            && !*slot
        {
            *slot = true;
            self.work.push(part);
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn known(&self, id: Instance) -> Option<Piece> {
        match self.pieces.get(id.0, 0) {
            Some(&p) => Some(p),
            None => None,
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn opened(&self, id: Instance) -> Option<Piece> {
        match self.targets.get(id.0, 0) {
            Some(&p) => Some(p),
            None => None,
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn list(&self, id: Instance) -> Option<Part> {
        match self.lists.get(id.0, 0) {
            Some(&p) => Some(p),
            None => None,
        }
    }

    // The piece of a body, joined to the piece around it. A clause of a
    // family has the family's own.
    fn enter(&mut self, scopes: &Scopes, id: Instance) -> Piece {
        match scopes.level(id).ingress {
            Some(Ingress::Arm(family, _)) => {
                if let Some(shared) = self.known(family) {
                    return shared;
                }
            }
            Some(Ingress::Member(_)) => {
                let own = self.piece();
                if let Some(parent) = scopes.level(id).parent
                    && let Some(around) = self.known(parent)
                {
                    self.edge(own.text, around.text);
                }
                return own;
            }
            Some(Ingress::Block(n)) => {
                let own = self.piece();
                if let Some(site) = scopes.site(n)
                    && let Some(reader) = self.known(site.container)
                {
                    self.read(own, reader, true);
                }
                return own;
            }
            Some(Ingress::Inline(n)) => {
                let own = self.piece();
                if let Some(site) = scopes.site(n)
                    && let Some(reader) = self.opened(site.owner)
                {
                    self.read(own, reader, true);
                }
                return own;
            }
            Some(Ingress::Prelude | Ingress::Math | Ingress::Root) | None => {}
        }
        self.piece()
    }

    // Containers come before what they contain.
    fn declare(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        let own = self.enter(scopes, id);
        self.pieces.insert(id.0, 0, own);
        let sources = holders(arena, id);
        if !self.paths.clock.spend(sources.len()) {
            return;
        }
        for &source in sources.iter() {
            // Its rows are rows of the body, which infers from them too.
            let hoisted = self.piece();
            self.edge(hoisted.text, own.text);
            self.edge(hoisted.value, own.value);
            self.pieces.insert(source.0, 0, hoisted);
        }
        if !arena.bundle_items(arena.body(id).opens).is_empty() {
            let targets = self.piece();
            self.read(targets, own, true);
            self.targets.insert(id.0, 0, targets);
        }
        let around = self.part();
        if infers(arena, id) {
            self.edge(own.value, around);
        }
        if let Some(parent) = scopes.level(id).parent
            && let Some(outer) = self.list(parent)
        {
            self.edge(outer, around);
        }
        self.lists.insert(id.0, 0, around);
    }

    fn module(&mut self, scopes: &Scopes, id: Instance) {
        self.modules.insert(id.0, 0, ());
        let mut at = Some(id);
        while let Some(level) = at {
            at = if scopes.level(level).region != 0 && self.inside.insert(level.0, 0, ()) {
                scopes.level(level).parent
            } else {
                None
            };
        }
    }

    fn provide(&mut self, arena: &Graph, id: Instance, provider: Instance) {
        let list = &arena.body(provider).properties;
        if !self.paths.clock.spend(list.len()) {
            return;
        }
        for &m in list.iter() {
            let p = arena.property(m);
            if p.public {
                self.provided.insert(id.0, p.name.0, ());
            }
        }
    }

    fn opens(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        id: Instance,
        targets: Piece,
    ) {
        let items = arena.bundle_items(arena.body(id).opens);
        if !self.paths.clock.spend(items.len()) {
            return;
        }
        for &n in items {
            let i = self
                .paths
                .follow(arena, around, access, n, View::Written, false);
            match self.paths.end(i) {
                Some(provider) => self.provide(arena, id, provider),
                None => self.module(around.scopes, id),
            }
            let start = head(arena, n);
            if matches!(arena.expr(start).term, Term::Read(_))
                && let Some(body) = denoted(arena, around, start)
                && let Some(from) = self.known(body)
            {
                self.read(from, targets, true);
            }
        }
    }

    // A lookup reads the targets of every level that it consults, up to
    // the one that provides the name.
    fn lookup(&mut self, scopes: &Scopes, site: Instance, name: Name, reader: Piece) {
        let mut at = Some(site);
        while let Some(id) = at {
            if !self.paths.clock.spend(1) {
                return;
            }
            at = scopes.level(id).parent;
            if scopes.level(id).region == 0 {
                at = None;
            } else if let Some(targets) = self.opened(id) {
                if self.modules.get(id.0, 0).is_some() {
                    self.change(reader.value);
                    at = None;
                } else {
                    self.read(targets, reader, true);
                    if self.provided.get(id.0, name.0).is_some() {
                        at = None;
                    }
                }
            }
        }
    }

    // The nearest level that binds the name infers its list from its own
    // text and from what stands around it.
    fn parameter(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        site: Instance,
        name: Name,
        reader: Piece,
    ) {
        let mut from = self.list(site);
        let mut at = Some(site);
        while let Some(id) = at {
            if !self.paths.clock.spend(1) {
                return;
            }
            at = scopes.level(id).parent;
            if scopes.level(id).region == 0 {
                at = None;
            } else if scopes.binding(id, name).is_some() {
                from = if infers(arena, id) {
                    self.list(id)
                } else {
                    None
                };
                at = None;
            }
        }
        if let Some(lists) = from {
            self.edge(lists, reader.value);
        }
    }

    fn name(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        site: Instance,
        n: Node,
        reader: Piece,
        through: bool,
    ) {
        let Term::Read(name) = arena.expr(n).term else {
            return;
        };
        match selection(around.facts, around.map, n) {
            Resolution::Direct(m) => {
                if let Some(from) = self.known(arena.property(m).body) {
                    self.read(from, reader, through);
                }
            }
            Resolution::Parameter(owner) => {
                if infers(arena, owner)
                    && let Some(lists) = self.list(owner)
                {
                    self.edge(lists, reader.value);
                }
            }
            Resolution::Unused
            | Resolution::Pending
            | Resolution::Present
            | Resolution::Missing
            | Resolution::Opened(..)
            | Resolution::Ambiguous(_) => {
                if let Some(lists) = self.list(site) {
                    self.edge(lists, reader.value);
                }
                self.lookup(around.scopes, site, name, reader);
            }
        }
    }
}

/// The rows that one piece writes, and the level that they are read in.
#[derive(Clone, Copy)]
struct Text {
    site: Instance,
    container: Instance,
    reader: Piece,
    /// The names of a refused selection can still gain arguments.
    refused: bool,
}

impl Clause {
    fn slots(&mut self, arena: &Graph, rows: Rows, work: &mut Pending<Node>) {
        let items = arena.bundle_items(rows);
        if !self.paths.clock.spend(items.len()) {
            return;
        }
        for &n in items {
            work.push(n);
        }
    }

    fn reading(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        text: Text,
        n: Node,
        through: bool,
    ) {
        if text.refused {
            self.change(text.reader.value);
        }
        self.name(arena, around, text.site, n, text.reader, through);
    }

    fn expression(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        text: Text,
        n: Node,
        work: &mut Pending<Node>,
    ) {
        let term = arena.expr(n).term;
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form reads its operands"
        )]
        match term {
            Term::Read(_) => self.reading(arena, around, text, n, false),
            Term::Parameter(name) => {
                self.parameter(arena, around.scopes, text.site, name, text.reader)
            }
            // The body of a block is a piece of its own.
            Term::Block(_) => {}
            Term::Dot {
                receiver,
                arguments,
                fallback,
                ..
            } => {
                if matches!(arena.expr(receiver).term, Term::Read(_)) {
                    self.reading(arena, around, text, receiver, true);
                } else {
                    work.push(receiver);
                }
                if reads_fallback(around.map.at(n).route) {
                    work.push(fallback);
                }
                if let Some(args) = arguments {
                    self.slots(arena, args, work);
                }
            }
            _ => {
                let directive = arena.property(around.facts.prelude.directive).name;
                if modules::directive(arena, directive, n).is_some() {
                    self.change(text.reader.value);
                    return;
                }
                let mut i = 0usize;
                while let Some((next, _)) = child(arena, term, i)
                    && self.paths.clock.spend(1)
                {
                    work.push(next);
                    i = i.saturating_add(1);
                }
            }
        }
    }

    fn rows(&mut self, arena: &Graph, around: References<'_>, text: Text, first: Node) {
        let mut work = Pending::new();
        work.push(first);
        while let Some(&n) = work.pop() {
            if !self.paths.clock.spend(1) {
                return;
            }
            if self.seen.insert(text.container.0, n.0, ()) {
                self.expression(arena, around, text, n, &mut work);
            }
        }
    }

    fn written(&mut self, arena: &Graph, around: References<'_>, text: Text) {
        let body = arena.body(text.container);
        let directive = arena.property(around.facts.prelude.directive).name;
        if modules::holding(arena, text.container, directive) {
            self.change(text.reader.value);
        } else if let Definition::Alias { target, .. } = body.kind {
            self.rows(arena, around, text, target);
        } else {
            for &n in arena.bundle_items(body.output) {
                self.rows(arena, around, text, n);
            }
        }
    }

    fn body(&mut self, arena: &Graph, around: References<'_>, id: Instance, refused: bool) {
        if let Some(reader) = self.known(id) {
            self.written(
                arena,
                around,
                Text {
                    site: id,
                    container: id,
                    reader,
                    refused,
                },
            );
        }
        for &source in holders(arena, id).iter() {
            if let Some(reader) = self.known(source) {
                self.written(
                    arena,
                    around,
                    Text {
                        site: id,
                        container: source,
                        reader,
                        refused,
                    },
                );
            }
        }
    }

    // A module opened inside a body, or around it, can bind a name that
    // the body has inferred.
    fn lose(&mut self, arena: &Graph, around: References<'_>, id: Instance) {
        if let Some(parent) = around.scopes.level(id).parent
            && (self.modules.get(parent.0, 0).is_some() || self.under.get(parent.0, 0).is_some())
        {
            self.under.insert(id.0, 0, ());
        }
        if matches!(arena.body(id).kind, Definition::Inferred)
            && !around.facts.summary(id).inputs.is_empty()
            && (self.inside.get(id.0, 0).is_some() || self.under.get(id.0, 0).is_some())
            && let Some(own) = self.known(id)
        {
            self.change(own.value);
        }
    }

    fn propagate(&mut self) {
        while let Some(&from) = self.work.pop() {
            let mut i = 0usize;
            while let Some(list) = self.readers.get(from.0)
                && let Some(&reader) = list.get(i)
            {
                self.change(reader);
                i = i.saturating_add(1);
            }
        }
    }
}

/// Read every clause that waits for a module. The work has a bound of its
/// own. Beyond it nobody knows which checks a clause already needs, so the
/// operation stops.
pub(super) fn read(
    arena: &Graph,
    around: References<'_>,
    access: &Exposure,
    choices: &Selection,
    clock: &mut Meter,
) -> Reads {
    let mut clause = Clause {
        changes: Vec::new(),
        readers: Vec::new(),
        pieces: Index::new(),
        targets: Index::new(),
        lists: Index::new(),
        provided: Index::new(),
        modules: Index::new(),
        inside: Index::new(),
        under: Index::new(),
        seen: Index::new(),
        work: Pending::new(),
        paths: Crossings::new(Reads::none(), 0, clock.apart()),
    };
    for &id in around.scopes.order.iter() {
        if around.scopes.level(id).region != 0 {
            clause.declare(arena, around.scopes, id);
        }
    }
    for &id in around.scopes.order.iter() {
        if let Some(targets) = clause.opened(id) {
            clause.opens(arena, around, access, id, targets);
        }
    }
    for &id in around.scopes.order.iter() {
        let region = around.scopes.level(id).region;
        if region != 0 {
            clause.body(arena, around, id, choices.refused(region));
            clause.lose(arena, around, id);
        }
    }
    clause.propagate();
    if let Some(stop) = clause.paths.clock.failure {
        clock.stop(stop);
    }
    Reads {
        changes: clause.changes,
        pieces: clause.pieces,
        complete: clause.paths.clock.failure.is_none(),
    }
}
