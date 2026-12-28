//! Host-built trees enter [admission][law] directly. A handle indexes
//! a stored object, even when two objects have the same contents. All
//! handles are checked before any graph traversal. Slots may refer forward.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache

#![warn(clippy::arithmetic_side_effects)]

mod bounds;

use crate::graph::{
    Arm, Capture, Definition, Graph, HostLevel, Link, Pattern, PatternKind, Property, Record, Site,
    Term, Unit,
};
pub use crate::graph::{Identity, Instance, Mode, Name, Node, Number, Parent, Patterns, Rows};
use crate::lexer::{self, Kind, Payload};
pub use crate::source::{Offset, Span};

/// The only program roots the admission API accepts. Neither carries
/// caller-supplied root input gates, runtime activations or prepared state.
#[derive(Clone, Copy)]
pub enum Entry {
    Algorithm(Instance),
    Expression(Node),
}

#[derive(Clone, Copy)]
pub struct Requirement {
    pub name: Name,
    pub depth: Option<usize>,
}

pub enum Access {
    Exported,
    Conditional,
    Captured {
        names: Vec<Name>,
        owners: Option<Vec<Requirement>>,
    },
}

pub struct Declaration {
    pub name: Name,
    pub public: bool,
    pub access: Access,
    pub value: Instance,
    pub span: Option<Span>,
}

pub struct Level {
    pub parent: Option<Parent>,
    pub opens: Rows,
    pub declarations: Vec<Declaration>,
}

#[derive(Clone, Copy)]
pub struct Branch {
    pub head: Patterns,
    pub body: Instance,
}

pub enum Body {
    /// `explicit` marks a written parameter list. It only locates the refusal
    /// of an algorithm with parameters and no output.
    User {
        parameters: Patterns,
        explicit: bool,
        output: Rows,
    },
    Conditional(Vec<Branch>),
    Alias {
        target: Node,
        reference: bool,
    },
}

/// Each occurrence chooses a shared written identity and its own wiring.
/// A family has no own member list.
pub struct Algorithm {
    pub identity: Identity,
    pub scope: Level,
    pub body: Body,
}

#[derive(Clone, Copy)]
pub enum Head {
    Bind(Name, Mode),
    Sequence(Patterns),
    List(Patterns),
    Unpack(Patterns),
    Number(Number),
    Text(Name),
    Boolean(bool),
}

#[derive(Clone, Copy)]
pub enum Comparison {
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    Equal,
    Different,
}

#[derive(Clone, Copy)]
pub enum Operator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Power,
    Div,
    Mod,
    And,
    Or,
    Xor,
}

/// The finite builtin family. Builtins carry their own identity, disjoint
/// from every user-supplied declaration number.
#[repr(u8)]
#[derive(Clone, Copy)]
pub enum Builtin {
    If,
    While,
    Repeat,
    Atoms,
    Range,
    Filter,
    Map,
    Order,
    OrderDesc,
    Count,
    Contains,
    First,
    Last,
    Distinct,
    Take,
    Skip,
    Min,
    Max,
    Sum,
    Avg,
    Reduce,
    Tick,
}

pub enum Expr {
    Number(Number),
    Text(Name),
    Boolean(bool),
    Empty,
    Read(Name),
    Parameter(Name),
    Block(Instance),
    Capture(Rows),
    List(Rows),
    Call(Node, Rows),
    Dot {
        receiver: Node,
        member: Name,
        fallback: Node,
        arguments: Option<Rows>,
    },
    Select(Node, Rows),
    Spread(Node),
    Negate(Node),
    Not(Node),
    Binary(Operator, Node, Node),
    Compare(Node, Vec<(Comparison, Node)>),
}

/// Rows(0) and Patterns(0) are immutable empty lists. Algorithm, expression
/// and parent ordinals start at zero in separate spaces. Names are interned.
pub struct Submission {
    arena: Graph,
    access: Vec<Access>,
    parents: Vec<(Level, Patterns)>,
    invalid: bool,
}

#[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
fn site(span: Option<Span>) -> Option<Site> {
    if let Some(span) = span {
        Some(Site {
            unit: Unit(0),
            span,
        })
    } else {
        None
    }
}

fn kind(head: Head) -> PatternKind {
    match head {
        Head::Bind(name, mode) => PatternKind::Bind(Capture {
            record: Record::New,
            original: None,
            name,
            mode,
            marker: None,
            hole: false,
            entry: 0,
        }),
        Head::Sequence(p) => PatternKind::Sequence(p),
        Head::List(p) => PatternKind::List(p),
        Head::Unpack(p) => PatternKind::Unpack(p),
        Head::Number(n) => PatternKind::Number(n),
        Head::Text(name) => PatternKind::Text(name),
        Head::Boolean(b) => PatternKind::Boolean(b),
    }
}

fn binary(op: Operator) -> Kind {
    match op {
        Operator::Add => Kind::Plus,
        Operator::Subtract => Kind::Minus,
        Operator::Multiply => Kind::Star,
        Operator::Divide => Kind::Slash,
        Operator::Power => Kind::Caret,
        Operator::Div => Kind::KeywordDiv,
        Operator::Mod => Kind::KeywordMod,
        Operator::And => Kind::KeywordAnd,
        Operator::Or => Kind::KeywordOr,
        Operator::Xor => Kind::KeywordXor,
    }
}

fn comparison(op: Comparison) -> Kind {
    match op {
        Comparison::Less => Kind::LessThan,
        Comparison::Greater => Kind::GreaterThan,
        Comparison::LessEqual => Kind::LessEqual,
        Comparison::GreaterEqual => Kind::GreaterEqual,
        Comparison::Equal => Kind::EqualEqual,
        Comparison::Different => Kind::BangEqual,
    }
}

fn term(arena: &mut Graph, expr: Expr) -> Term {
    match expr {
        Expr::Number(n) => Term::Number(n),
        Expr::Text(name) => Term::Text(name, false),
        Expr::Boolean(b) => Term::Boolean(b),
        Expr::Empty => Term::Empty,
        Expr::Read(name) => Term::Read(name),
        Expr::Parameter(name) => Term::Parameter(name),
        Expr::Block(id) => Term::Block(id),
        Expr::Capture(r) => Term::Capture(r),
        Expr::List(r) => Term::List(r),
        Expr::Call(n, r) => Term::Call(n, r),
        Expr::Dot {
            receiver,
            member,
            fallback,
            arguments,
        } => Term::Dot {
            receiver,
            member,
            fallback,
            arguments,
            site: None,
        },
        Expr::Select(n, r) => Term::Select(n, r),
        Expr::Spread(n) => Term::Spread(n, None),
        Expr::Negate(n) => Term::Unary(Kind::Minus, n),
        Expr::Not(n) => Term::Unary(Kind::KeywordNot, n),
        Expr::Binary(op, l, r) => Term::Binary(binary(op), l, r),
        Expr::Compare(first, links) => {
            let chain = crate::graph::Chain(arena.links.len());
            let mut steps = Vec::new();
            for &(op, operand) in links.iter() {
                steps.push(Link {
                    op: comparison(op),
                    operand,
                });
            }
            arena.links.push(steps);
            Term::Comparison(first, chain)
        }
    }
}

/// The host spelling of a magnitude accepts either exponent letter.
/// The source lexer still requires lower-case e. Supply the sign separately
/// to retain a written negative zero without arithmetic.
#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
pub fn literal(text: &[u16], negative: bool) -> Option<Number> {
    if text.len() > lexer::MAX_SOURCE {
        return None;
    }
    let mut magnitude = Vec::new();
    for &unit in text {
        magnitude.push(if unit == 69 { 101 } else { unit });
    }
    let tokens = lexer::tokenize(&magnitude, 1);
    if tokens.items.len() == 2
        && !tokens.diagnostics.blocked()
        && let Some(t) = tokens.items.get(0)
        && t.span.start.0 == 0
        && t.span.end.0 == text.len()
        && let Payload::Number(id) = t.payload
        && let Some(&m) = tokens.numbers.get(id.0)
    {
        return Some(crate::lower::stored(m, negative));
    }
    None
}

pub fn submission() -> Submission {
    Submission {
        arena: Graph::empty(),
        access: Vec::new(),
        parents: Vec::new(),
        invalid: false,
    }
}

pub(crate) fn encode_level(handle: Parent, view: Instance) -> HostLevel {
    HostLevel {
        view,
        token: Some(handle.0),
        activation: None,
    }
}

impl Submission {
    pub fn name(&mut self, text: &[u16]) -> Name {
        self.arena.names.intern(text)
    }

    pub fn expression(&mut self, expr: Expr, span: Option<Span>) -> Node {
        let term = term(&mut self.arena, expr);
        self.arena.expression(term, site(span))
    }

    pub fn rows(&mut self, values: Vec<Node>) -> Rows {
        self.arena.bundle(values)
    }

    pub fn patterns(&mut self, items: &[(Head, Option<Span>)]) -> Patterns {
        let mut ps = Vec::new();
        for &(head, span) in items {
            ps.push(Pattern {
                kind: kind(head),
                written: site(span),
                origin: site(span),
            });
        }
        self.arena.signature(ps)
    }

    pub fn level(&mut self, level: Level) -> Parent {
        self.level_with_parameters(level, &[])
    }

    pub fn level_with_parameters(&mut self, level: Level, names: &[Name]) -> Parent {
        let handle = Parent(self.parents.len());
        let mut ps = Vec::new();
        for &name in names {
            ps.push(Pattern {
                kind: kind(Head::Bind(name, Mode::Normal)),
                written: None,
                origin: None,
            });
        }
        let parameters = self.arena.signature(ps);
        self.parents.push((level, parameters));
        handle
    }

    pub fn builtin(&mut self, builtin: Builtin) -> Instance {
        use crate::graph::Contract;
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other builtin reads values only"
        )]
        let contract = match builtin {
            Builtin::While | Builtin::Repeat => Contract::Loop,
            Builtin::Filter | Builtin::Map | Builtin::Reduce => Contract::Callback,
            _ => Contract::Values,
        };
        let id = self.arena.slot(Definition::Native(contract));
        let identity = Identity(usize::from(builtin as u8));
        self.arena.edit(id).identity = identity;
        self.arena.edit(id).written = identity;
        id
    }

    pub fn algorithm(&mut self, a: Algorithm) -> Instance {
        let kind = if let Body::User {
            explicit: false, ..
        } = a.body
        {
            Definition::Inferred
        } else {
            Definition::Written
        };
        let id = self.arena.slot(kind);
        self.arena.edit(id).identity = a.identity;
        self.arena.edit(id).written = a.identity;
        match a.body {
            Body::User {
                parameters, output, ..
            } => {
                self.arena.edit(id).parameters = parameters;
                self.arena.edit(id).output = output;
            }
            Body::Conditional(arms) => {
                if !a.scope.declarations.is_empty() {
                    self.invalid = true;
                }
                self.arena.edit(id).kind = Definition::Family;
                for &arm in arms.iter() {
                    self.arena.edit(id).arms.push(Arm {
                        patterns: arm.head,
                        body: arm.body,
                        name: None,
                        head: None,
                        extent: None,
                        recovered: false,
                    });
                }
            }
            Body::Alias { target, reference } => {
                self.arena.edit(id).kind = Definition::Alias {
                    target,
                    reference,
                    runtime: false,
                };
            }
        }
        declare(&mut self.arena, &mut self.access, id, &a.scope);
        id
    }
}

fn metadata(access: &Access) -> Access {
    match access {
        Access::Exported => Access::Exported,
        Access::Conditional => Access::Conditional,
        Access::Captured { names, owners } => {
            let mut required = Vec::new();
            for &n in names.iter() {
                required.push(n);
            }
            let depths = if let Some(source) = owners {
                let mut out = Vec::new();
                for &owner in source.iter() {
                    out.push(owner);
                }
                Some(out)
            } else {
                None
            };
            Access::Captured {
                names: required,
                owners: depths,
            }
        }
    }
}

fn declare(arena: &mut Graph, access: &mut Vec<Access>, owner: Instance, level: &Level) {
    arena.edit(owner).opens = level.opens;
    arena.edit(owner).parent = level.parent;
    for declaration in level.declarations.iter() {
        arena.declare(Property {
            owner,
            name: declaration.name,
            site: site(declaration.span),
            body: declaration.value,
            public: declaration.public,
            marker: None,
        });
        access.push(metadata(&declaration.access));
    }
}

pub struct Decision {
    pub program: Graph,
    pub access: Vec<Access>,
    pub entry: Entry,
    pub result: crate::admission::Verdict,
}

impl Decision {
    pub fn parent_token(&self, p: Parent) -> Option<usize> {
        if let Some(level) = self.program.levels.get(p.0) {
            level.token
        } else {
            None
        }
    }
}

/// Consume a submitted graph exactly once. The original host handles have
/// no relationship to graph instances allocated for ownerless scope views.
pub fn submit(input: Submission, entry: Entry) -> Decision {
    let mut arena = input.arena;
    let mut access = input.access;
    let count = arena.bodies.len();
    for (level, parameters) in input.parents.iter() {
        let handle = Parent(arena.levels.len());
        let view = arena.slot(Definition::Written);
        arena.edit(view).parameters = *parameters;
        arena.levels.push(encode_level(handle, view));
        declare(&mut arena, &mut access, view, level);
    }
    let result = if input.invalid || !bounds::valid(&arena, &access, count, entry) {
        crate::admission::Verdict::Malformed
    } else {
        crate::admission::check_program(&mut arena, &access, entry)
    };
    Decision {
        program: arena,
        access,
        entry,
        result,
    }
}
