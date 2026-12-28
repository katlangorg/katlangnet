//! Ordered, nonrecursive storage for the [elaboration boundary][law].
//! A definition, an occurrence with a parent, and a lexical binding are
//! distinct. Source and host input use the same arena for the admission walk.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#elaboration-boundary

#![warn(clippy::arithmetic_side_effects)]

use crate::catalog::{Catalog, Key};
use crate::lexer::Kind;
use crate::source::Span;

#[derive(Clone, Copy)]
pub struct Unit(pub usize);
#[derive(Clone, Copy)]
pub struct Name(pub usize);
#[derive(Clone, Copy)]
pub struct Instance(pub usize);
#[derive(Clone, Copy)]
pub struct Identity(pub usize);
#[derive(Clone, Copy)]
pub struct Node(pub usize);
#[derive(Clone, Copy)]
pub struct Rows(pub usize);
#[derive(Clone, Copy)]
pub struct Chain(pub usize);
#[derive(Clone, Copy)]
pub struct Patterns(pub usize);
#[derive(Clone, Copy)]
pub struct Member(pub usize);
#[derive(Clone, Copy)]
pub struct Parent(pub usize);

#[derive(Clone, Copy)]
pub struct Site {
    pub unit: Unit,
    pub span: Span,
}

impl Site {
    /// Spans in the published source view belong to the importing document.
    /// The separate unit-qualified location remains available for diagnostics.
    pub fn in_document(self) -> bool {
        self.unit.0 == 0
    }
}

pub enum Spelling {
    Text(Vec<u16>),
    Holder(Unit, usize),
    Hole(Unit, usize),
}

pub struct Names {
    index: Catalog,
    pub words: Vec<Spelling>,
}

impl Names {
    fn new() -> Self {
        Self {
            index: Catalog::new(),
            words: Vec::new(),
        }
    }

    pub(crate) fn intern(&mut self, word: &[u16]) -> Name {
        let mut key = Key::new();
        for &unit in word {
            key.symbols.push(usize::from(unit));
        }
        let (id, fresh) = self.index.intern(key);
        if fresh {
            let mut stored = Vec::new();
            for &unit in word {
                stored.push(unit);
            }
            self.words.push(Spelling::Text(stored));
        }
        Name(id)
    }

    pub(crate) fn ascii(&mut self, word: &[u8]) -> Name {
        let mut text = Vec::new();
        for &byte in word {
            text.push(u16::from(byte));
        }
        self.intern(&text)
    }

    // The second component of a written name's key is always empty.
    // No UTF-16 spelling can capture a projection holder or recovery hole.
    pub(crate) fn synthetic(&mut self, unit: Unit, serial: usize, holder: bool) -> Name {
        let mut key = Key::new();
        key.symbols.push(unit.0);
        key.symbols.push(serial);
        key.coefficients.push(if holder { 1 } else { 0 });
        let (id, fresh) = self.index.intern(key);
        if fresh {
            let word = if holder {
                Spelling::Holder(unit, serial)
            } else {
                Spelling::Hole(unit, serial)
            };
            self.words.push(word);
        }
        Name(id)
    }
}

/// Representation equality compares all bits. Clause duplicate detection
/// belongs to the parser and uses decimal::equal, a different relation.
#[derive(Clone, Copy)]
pub struct Number(pub u128);

impl Number {
    /// Compare the full representation, including sign and quantum. Infallible.
    pub fn same_representation(self, other: Self) -> bool {
        self.0 == other.0
    }
}

#[derive(Clone, Copy)]
pub enum Mode {
    Normal,
    Collecting,
    Meta,
}

#[derive(Clone, Copy)]
pub enum Record {
    /// Allocated with the containing list, before it can be published.
    New,
    Formal(Patterns, usize),
    Detected(Node),
    Cycle(usize),
    Adapted(Patterns, usize),
    Qualified(Patterns, usize),
}

#[derive(Clone, Copy)]
pub struct Capture {
    pub record: Record,
    pub original: Option<Record>,
    pub name: Name,
    pub mode: Mode,
    pub marker: Option<Site>,
    pub hole: bool,
    /// Tells two entries of one declaration apart. Zero is its own.
    pub entry: usize,
}

#[derive(Clone, Copy)]
pub enum PatternKind {
    Bind(Capture),
    Sequence(Patterns),
    List(Patterns),
    Unpack(Patterns),
    Number(Number),
    Text(Name),
    Boolean(bool),
}

#[derive(Clone, Copy)]
pub struct Pattern {
    pub kind: PatternKind,
    pub written: Option<Site>,
    pub origin: Option<Site>,
}

#[derive(Clone, Copy)]
pub struct Link {
    pub op: Kind,
    pub operand: Node,
}

#[derive(Clone, Copy)]
pub enum Term {
    Number(Number),
    Text(Name, bool),
    Boolean(bool),
    Empty,
    Read(Name),
    Parameter(Name),
    Hole,
    Grace(Node, usize, usize),
    Block(Instance),
    Capture(Rows),
    List(Rows),
    Call(Node, Rows),
    Dot {
        receiver: Node,
        member: Name,
        site: Option<Site>,
        arguments: Option<Rows>,
        fallback: Node,
    },
    Select(Node, Rows),
    Spread(Node, Option<Site>),
    Unary(Kind, Node),
    Binary(Kind, Node, Node),
    Comparison(Node, Chain),
}

#[derive(Clone, Copy)]
pub struct Expression {
    pub term: Term,
    pub site: Option<Site>,
    pub extent: Option<Site>,
}

#[derive(Clone, Copy)]
pub struct Arm {
    pub patterns: Patterns,
    pub body: Instance,
    pub name: Option<Site>,
    pub head: Option<Site>,
    pub extent: Option<Site>,
    pub recovered: bool,
}

#[derive(Clone, Copy)]
pub struct Property {
    pub owner: Instance,
    pub name: Name,
    pub site: Option<Site>,
    pub body: Instance,
    pub public: bool,
    pub marker: Option<Site>,
}

/// A branch's binders belong to that branch. A family never introduces
/// an intervening owner. The single ordinary arm keeps its full provenance.
#[derive(Clone, Copy)]
pub enum Definition {
    Inferred,
    Written,
    Branch,
    Family,
    Alias {
        target: Node,
        reference: bool,
        runtime: bool,
    },
    Native(Contract),
}

/// Classification belongs to the selected prelude binding. A same-named
/// source member can never inherit a prelude contract.
#[derive(Clone, Copy)]
pub enum Contract {
    Values,
    Loop,
    Callback,
    Math,
    Host,
    Load,
    Namespace,
}

#[derive(Clone, Copy)]
pub enum Deconstruction {
    Holder(usize),
    Projection(Instance, usize),
    Helper(Patterns, usize),
}

pub struct Algorithm {
    pub identity: Identity,
    pub written: Identity,
    /// Present exactly at canonical module roots. Unit zero is the program.
    pub module: Option<Unit>,
    /// The branch is analyzed provisionally and cannot enter execution.
    pub pending: bool,
    pub parent: Option<Parent>,
    pub kind: Definition,
    pub block: bool,
    pub parameters: Patterns,
    pub opens: Rows,
    pub properties: Vec<Member>,
    pub output: Rows,
    pub arms: Vec<Arm>,
    pub assignment: Option<Deconstruction>,
}

/// The parent of an incoming block names a level by handle. Its view
/// supplies exactly the declarations and opens of this ownerless level.
/// The public adapter never supplies an activation.
#[derive(Clone, Copy)]
pub(crate) struct HostLevel {
    pub(crate) view: Instance,
    pub(crate) token: Option<usize>,
    pub(crate) activation: Option<usize>,
}

pub struct Graph {
    pub(crate) levels: Vec<HostLevel>,
    next_identity: usize,
    pub names: Names,
    pub nodes: Vec<Expression>,
    pub rows: Vec<Vec<Node>>,
    pub links: Vec<Vec<Link>>,
    pub patterns: Vec<Vec<Pattern>>,
    pub bodies: Vec<Algorithm>,
    pub members: Vec<Property>,
}

impl Graph {
    pub(crate) fn empty() -> Self {
        let mut arena = Self {
            next_identity: 0,
            levels: Vec::new(),
            names: Names::new(),
            nodes: Vec::new(),
            rows: Vec::new(),
            links: Vec::new(),
            patterns: Vec::new(),
            bodies: Vec::new(),
            members: Vec::new(),
        };
        // Immutable empty bundles and signatures at slot zero.
        arena.rows.push(Vec::new());
        arena.patterns.push(Vec::new());
        arena
    }

    pub(crate) fn level(&self, parent: Parent) -> HostLevel {
        let Some(&level) = self.levels.get(parent.0) else {
            unreachable!("invariant: registered scope handle")
        };
        level
    }

    pub(crate) fn fresh(&mut self) -> Identity {
        let id = self.next_identity;
        self.next_identity = id.saturating_add(1);
        Identity(id)
    }

    pub(crate) fn slot(&mut self, kind: Definition) -> Instance {
        let id = self.bodies.len();
        let written = self.fresh();
        self.bodies.push(Algorithm {
            identity: written,
            written,
            module: None,
            pending: false,
            parent: None,
            kind,
            block: false,
            parameters: Patterns(0),
            opens: Rows(0),
            properties: Vec::new(),
            output: Rows(0),
            arms: Vec::new(),
            assignment: None,
        });
        Instance(id)
    }

    /// Another instance of one written declaration, still without contents.
    pub(crate) fn again(&mut self, id: Instance) -> Instance {
        let from = self.body(id);
        let next = Algorithm {
            identity: from.written,
            written: from.written,
            module: from.module,
            pending: from.pending,
            parent: from.parent,
            kind: from.kind,
            block: from.block,
            parameters: from.parameters,
            opens: Rows(0),
            properties: Vec::new(),
            output: Rows(0),
            arms: Vec::new(),
            assignment: from.assignment,
        };
        let copy = Instance(self.bodies.len());
        self.bodies.push(next);
        copy
    }

    /// # Panics
    /// The handle must belong to this arena.
    pub fn body(&self, id: Instance) -> &Algorithm {
        let Some(a) = self.bodies.get(id.0) else {
            unreachable!("invariant: registered algorithm")
        };
        a
    }

    pub(crate) fn edit(&mut self, id: Instance) -> &mut Algorithm {
        let Some(a) = self.bodies.get_mut(id.0) else {
            unreachable!("invariant: allocated algorithm")
        };
        a
    }

    pub(crate) fn declare(&mut self, property: Property) -> Member {
        let member = Member(self.members.len());
        self.members.push(property);
        self.edit(property.owner).properties.push(member);
        member
    }

    /// # Panics
    /// The handle must belong to this arena.
    pub fn property(&self, id: Member) -> Property {
        let Some(&p) = self.members.get(id.0) else {
            unreachable!("invariant: allocated member")
        };
        p
    }

    pub(crate) fn signature(&mut self, mut items: Vec<Pattern>) -> Patterns {
        let id = Patterns(self.patterns.len());
        let mut i = 0usize;
        while let Some(item) = items.get_mut(i) {
            if let PatternKind::Bind(mut b) = item.kind
                && matches!(b.record, Record::New)
            {
                b.record = Record::Formal(id, i);
                item.kind = PatternKind::Bind(b);
            }
            i = i.saturating_add(1);
        }
        self.patterns.push(items);
        id
    }

    /// # Panics
    /// The handle must belong to this arena.
    pub fn items(&self, id: Patterns) -> &[Pattern] {
        let Some(items) = self.patterns.get(id.0) else {
            unreachable!("invariant: allocated pattern list")
        };
        items
    }

    pub(crate) fn expression(&mut self, term: Term, site: Option<Site>) -> Node {
        let id = Node(self.nodes.len());
        self.nodes.push(Expression {
            term,
            site,
            extent: site,
        });
        id
    }

    /// # Panics
    /// The handle must belong to this arena.
    pub fn expr(&self, id: Node) -> Expression {
        let Some(&e) = self.nodes.get(id.0) else {
            unreachable!("invariant: allocated expression")
        };
        e
    }

    pub(crate) fn bundle(&mut self, values: Vec<Node>) -> Rows {
        let id = Rows(self.rows.len());
        self.rows.push(values);
        id
    }

    #[expect(clippy::vec_init_then_push, reason = "K2: avoid opaque MaybeUninit")]
    pub(crate) fn single(&mut self, value: Node) -> Rows {
        let mut one = Vec::new();
        one.push(value);
        self.bundle(one)
    }

    /// # Panics
    /// The handle must belong to this arena.
    pub fn bundle_items(&self, id: Rows) -> &[Node] {
        let Some(xs) = self.rows.get(id.0) else {
            unreachable!("invariant: allocated bundle")
        };
        xs
    }

    /// # Panics
    /// The handle must belong to this arena.
    #[expect(
        clippy::get_first,
        reason = "K2: the pinned extraction models slice.get"
    )]
    pub fn only(&self, id: Rows) -> Option<Node> {
        let xs = self.bundle_items(id);
        if xs.len() == 1
            && let Some(&x) = xs.get(0)
        {
            return Some(x);
        }
        None
    }
}

// Fork once when a host elects to submit a modified copy of a parsed
// program. The other copy remains the parser's and supplies its modules.
// Rebuild the intern table in ordinal order, including synthetic names.
impl Graph {
    pub(crate) fn fork(&self) -> Self {
        use crate::materialization::{prefix, table};
        let mut names = Names::new();
        for word in self.names.words.iter() {
            match word {
                Spelling::Text(s) => {
                    names.intern(s);
                }
                Spelling::Holder(unit, n) => {
                    names.synthetic(*unit, *n, true);
                }
                Spelling::Hole(unit, n) => {
                    names.synthetic(*unit, *n, false);
                }
            }
        }
        let mut bodies = Vec::new();
        for body in self.bodies.iter() {
            bodies.push(body.copied());
        }
        Self {
            levels: prefix(&self.levels, self.levels.len()),
            next_identity: self.next_identity,
            names,
            nodes: prefix(&self.nodes, self.nodes.len()),
            rows: table(&self.rows, self.rows.len()),
            links: table(&self.links, self.links.len()),
            patterns: table(&self.patterns, self.patterns.len()),
            bodies,
            members: prefix(&self.members, self.members.len()),
        }
    }
}

impl Algorithm {
    pub(crate) fn copied(&self) -> Self {
        use crate::materialization::prefix;
        Self {
            identity: self.identity,
            written: self.written,
            module: self.module,
            pending: self.pending,
            parent: self.parent,
            kind: self.kind,
            block: self.block,
            parameters: self.parameters,
            opens: self.opens,
            properties: prefix(&self.properties, self.properties.len()),
            output: self.output,
            arms: prefix(&self.arms, self.arms.len()),
            assignment: self.assignment,
        }
    }
}
