//! Ordered flat storage for [raw syntax][law]. No expression, pattern or
//! algorithm recursively owns another. IDs are local to one document.
//! conformance: first-program, empty-parameter-list-rejects-a-misspelled-name.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md

#![warn(clippy::arithmetic_side_effects)]

use crate::decimal::Magnitude;
use crate::diagnostics::Notices;
use crate::lexer::{Kind, NumberId, Token};
use crate::source::{Offset, Span};

#[derive(Clone, Copy)]
pub struct Node(pub usize);
#[derive(Clone, Copy)]
pub struct Bundle(pub usize);
#[derive(Clone, Copy)]
pub struct Chain(pub usize);
#[derive(Clone, Copy)]
pub struct Body(pub usize);
#[derive(Clone, Copy)]
pub struct Patterns(pub usize);
#[derive(Clone, Copy)]
pub struct Group(pub usize);

#[derive(Clone, Copy)]
pub struct Link {
    pub operator: Kind,
    pub operand: Node,
}

#[derive(Clone, Copy)]
pub struct Grace {
    pub prefix: usize,
    pub suffix: usize,
}

/// The syntax after ordinary grouping. Resolve retains the identifier
/// extent even when its surrounding parentheses contributed to another span.
#[derive(Clone, Copy)]
pub enum Form {
    Number(NumberId),
    Text {
        content: Span,
        recovered: bool,
    },
    Boolean(bool),
    Empty,
    Resolve(Span),
    /// The implicit callee of an open string has no source span.
    Load,
    Placeholder,
    Grace(Node, Grace),
    Block(Body),
    Capture(Bundle),
    List(Bundle),
    Call(Node, Bundle),
    Dot {
        receiver: Node,
        member: Span,
        arguments: Option<Bundle>,
        fallback: Node,
    },
    Select(Node, Bundle),
    Spread(Node, Span),
    Unary(Kind, Node),
    Binary(Kind, Node, Node),
    Comparison(Node, Chain),
}

#[derive(Clone, Copy)]
pub struct Expr {
    pub form: Form,
    pub span: Option<Span>,
    /// Complete extent, including grouping around a name. The identifier
    /// keeps its exact token location for lookup, diagnostics and tooling.
    pub written: Option<Span>,
    pub chain: usize,
}

#[derive(Clone, Copy)]
pub enum Binder {
    Fixed,
    Collect(Span),
    Meta,
}

#[derive(Clone, Copy)]
pub struct Binding {
    pub name: Span,
    pub binder: Binder,
}

#[derive(Clone, Copy)]
pub enum Pattern {
    Bind(Binding),
    Hole(usize),
    Number {
        index: NumberId,
        negative: bool,
        extent: Span,
    },
    Text {
        content: Span,
        extent: Span,
    },
    Boolean(bool, Span),
    Sequence(Patterns, Option<Span>),
    List(Patterns, Option<Span>),
}

/// A head always stores its parameter list, including an explicit empty
/// list and the single item when that item itself is a list or sequence.
#[derive(Clone, Copy)]
pub struct Clause {
    pub name: Span,
    pub head: Span,
    pub extent: Span,
    pub parameters: Patterns,
    pub body: Body,
    pub public: bool,
    pub marker: Option<Span>,
    pub recovered: bool,
}

pub enum Grouping {
    Ordinary,
    Conditional,
}

pub struct Clauses {
    pub branches: Vec<Clause>,
    pub grouping: Grouping,
    pub marker: Option<Span>,
    pub public: bool,
}

/// An assignment represents the synthetic holder followed by its projections.
/// The index in targets identifies each projection, sharing a single group.
#[derive(Clone, Copy)]
pub enum Declaration {
    Property {
        name: Span,
        body: Body,
        public: bool,
        marker: Option<Span>,
    },
    Assignment {
        serial: usize,
        written_row: usize,
        targets: Patterns,
        body: Body,
    },
    Clauses(Group),
}

pub struct Scope {
    pub opens: Bundle,
    pub declarations: Vec<Declaration>,
    pub output: Bundle,
    pub written_block: bool,
}

pub struct Tree {
    pub nodes: Vec<Expr>,
    pub bundles: Vec<Vec<Node>>,
    pub links: Vec<Vec<Link>>,
    pub bodies: Vec<Scope>,
    pub patterns: Vec<Vec<Pattern>>,
    pub groups: Vec<Clauses>,
}

/// The lexical record is complete even if a depth guard discarded the root.
/// A source length refusal has neither a token stream nor a root.
pub struct Document {
    pub tokens: Vec<Token>,
    pub numbers: Vec<Magnitude>,
    pub tree: Tree,
    pub root: Option<Body>,
    pub diagnostics: Notices,
    pub first_reserved: Option<Offset>,
    pub height: Option<usize>,
}

impl Tree {
    pub(crate) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            bundles: Vec::new(),
            links: Vec::new(),
            bodies: Vec::new(),
            patterns: Vec::new(),
            groups: Vec::new(),
        }
    }

    pub(crate) fn emit(&mut self, form: Form, span: Option<Span>, chain: usize) -> Node {
        self.push_expr(Expr {
            form,
            span,
            written: span,
            chain,
        })
    }

    pub(crate) fn expr(&self, n: Node) -> Expr {
        let Some(&v) = self.nodes.get(n.0) else {
            unreachable!("invariant: the parser only uses emitted nodes")
        };
        v
    }

    fn push_expr(&mut self, expr: Expr) -> Node {
        let id = Node(self.nodes.len());
        self.nodes.push(expr);
        id
    }

    pub(crate) fn bundle(&mut self) -> Bundle {
        let b = Bundle(self.bundles.len());
        self.bundles.push(Vec::new());
        b
    }

    pub(crate) fn put(&mut self, b: Bundle, n: Node) {
        let Some(items) = self.bundles.get_mut(b.0) else {
            unreachable!("invariant: the parser only populates its own bundles")
        };
        items.push(n);
    }

    pub(crate) fn extend(&mut self, to: Bundle, from: Bundle) {
        let n = self.size(from);
        let mut i = 0usize;
        while i < n {
            if let Some(item) = self.item(from, i) {
                self.put(to, item);
            }
            i = i.saturating_add(1);
        }
    }

    pub(crate) fn size(&self, b: Bundle) -> usize {
        let Some(items) = self.bundles.get(b.0) else {
            unreachable!("invariant: a bundle belongs to this tree")
        };
        items.len()
    }

    pub(crate) fn item(&self, b: Bundle, at: usize) -> Option<Node> {
        let Some(items) = self.bundles.get(b.0) else {
            unreachable!("invariant: a bundle belongs to this tree")
        };
        #[expect(
            clippy::manual_map,
            reason = "K5: explicit case analysis keeps closures out of the kernel"
        )]
        match items.get(at) {
            Some(&n) => Some(n),
            None => None,
        }
    }

    pub(crate) fn only(&self, b: Bundle) -> Option<Node> {
        if self.size(b) == 1 {
            self.item(b, 0)
        } else {
            None
        }
    }

    pub(crate) fn chain(&mut self) -> Chain {
        let id = Chain(self.links.len());
        self.links.push(Vec::new());
        id
    }

    pub(crate) fn link(&mut self, id: Chain, operator: Kind, operand: Node) {
        let Some(items) = self.links.get_mut(id.0) else {
            unreachable!("invariant: the parser only extends its own comparison")
        };
        items.push(Link { operator, operand });
    }

    pub(crate) fn body(&mut self, output: Bundle, written_block: bool) -> Body {
        let id = Body(self.bodies.len());
        let opens = self.bundle();
        self.bodies.push(Scope {
            output,
            opens,
            declarations: Vec::new(),
            written_block,
        });
        id
    }

    pub(crate) fn scope(&self, id: Body) -> &Scope {
        let Some(scope) = self.bodies.get(id.0) else {
            unreachable!("invariant: a body belongs to this tree")
        };
        scope
    }

    pub(crate) fn declare(&mut self, id: Body, decl: Declaration) {
        let Some(scope) = self.bodies.get_mut(id.0) else {
            unreachable!("invariant: a declaration belongs to the current scope")
        };
        scope.declarations.push(decl);
    }

    pub(crate) fn declares(&self, id: Body) -> bool {
        let scope = self.scope(id);
        !scope.declarations.is_empty() || self.size(scope.opens) != 0
    }

    pub(crate) fn group(&mut self, id: Body, span: Span) -> Node {
        let output = self.scope(id).output;
        if self.declares(id) {
            return self.emit(Form::Block(id), Some(span), 0);
        }
        if self.size(output) == 0 {
            return self.emit(Form::Empty, Some(span), 0);
        }
        if let Some(n) = self.only(output) {
            let mut expr = self.expr(n);
            if !matches!(expr.form, Form::Spread(_, _)) {
                expr.written = Some(span);
                if !matches!(expr.form, Form::Resolve(_) | Form::Grace(_, _)) {
                    expr.span = Some(span);
                }
                // The inner row and any reports about it retain their
                // original location. Reuse its form and all child edges.
                return self.push_expr(expr);
            }
        }
        self.emit(Form::Capture(output), Some(span), 0)
    }
}

impl Tree {
    pub(crate) fn parameters(&mut self) -> Patterns {
        let id = Patterns(self.patterns.len());
        self.patterns.push(Vec::new());
        id
    }

    pub(crate) fn pattern_list(&self, id: Patterns) -> &[Pattern] {
        let Some(items) = self.patterns.get(id.0) else {
            unreachable!("invariant: a parameter list belongs to the current document")
        };
        items
    }

    pub(crate) fn arity(&self, id: Patterns) -> usize {
        self.pattern_list(id).len()
    }

    pub(crate) fn push_pattern(&mut self, id: Patterns, item: Pattern) {
        let Some(items) = self.patterns.get_mut(id.0) else {
            unreachable!("invariant: the parameter list was opened before its first item")
        };
        items.push(item);
    }

    pub(crate) fn pattern(&self, id: Patterns, i: usize) -> Pattern {
        let Some(&v) = self.pattern_list(id).get(i) else {
            unreachable!("invariant: the traversal only visits existing patterns")
        };
        v
    }

    pub(crate) fn rebind(&mut self, id: Patterns, i: usize, binding: Binding) {
        let Some(items) = self.patterns.get_mut(id.0) else {
            unreachable!("invariant: the parameter list belongs to the current document")
        };
        let Some(slot) = items.get_mut(i) else {
            unreachable!("invariant: recovery reclassifies a previously read binding")
        };
        *slot = Pattern::Bind(binding);
    }
}
