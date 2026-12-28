//! Render admission payloads from the submitted graph. No host expression
//! is interpreted as source. Both name length and expansion work are bounded.

use super::{Graph, Node, Number, Rows, name};
use crate::frontend::{message::describe, render::decimal};
use katlang_kernel::{
    decimal::Magnitude,
    graph::{Chain, Term},
    lexer::Kind,
};

const LENGTH: usize = 512;
const WORK: usize = LENGTH * 8;
const COEFFICIENT: u128 = 10u128.pow(34) - 1;

fn stored(n: Number) -> String {
    let sign = if n.0 >> 127 == 0 { "" } else { "-" };
    let class = (n.0 >> 122) & 31;
    if class == 31 {
        return "NaN".to_owned();
    }
    if class == 30 {
        return format!("{sign}Infinity");
    }
    // A coefficient outside the canonical range denotes zero. The second
    // layout can only hold such a coefficient.
    let large = class >> 3 == 3;
    let quantum = (n.0 >> if large { 111 } else { 113 }) & 0x3fff;
    let coefficient = n.0 & ((1u128 << 113) - 1);
    let value = Magnitude {
        quantum: usize::try_from(quantum).unwrap_or_default(),
        coefficient: if large || coefficient > COEFFICIENT {
            0
        } else {
            coefficient
        },
    };
    let text = decimal(&value).unwrap_or_default();
    format!("{sign}{text}")
}

fn kind(t: Term) -> &'static str {
    match t {
        Term::Read(_) => "resolve",
        Term::Parameter(_) => "param",
        Term::Number(_) => "num",
        Term::Text(..) => "stringLiteral",
        Term::Boolean(_) => "boolLiteral",
        Term::Unary(..) => "unary",
        Term::Binary(..) => "binary",
        Term::Comparison(..) => "comparison",
        Term::Select(..) => "index",
        Term::Empty => "emptySequence",
        Term::Spread(..) => "spread",
        Term::List(_) => "listLiteral",
        Term::Block(_) => "algorithmExpr",
        Term::Capture(_) => "capture",
        Term::Call(..) => "call",
        Term::Dot { .. } => "dotCall",
        Term::Grace(..) => "grace",
        Term::Hole => "hole",
    }
}

pub(super) fn alias(g: &Graph, n: Node) -> String {
    let mut head = n;
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = g.expr(head).term
    {
        head = receiver;
    }
    if matches!(g.expr(head).term, Term::Read(_) | Term::Parameter(_)) {
        let rendered = open(g, n);
        if rendered.len() <= 256 {
            return rendered;
        }
    }
    format!("({})", kind(g.expr(n).term))
}

#[derive(Clone, Copy)]
enum Position {
    Whole,
    Prefixed,
    Spread,
    Selected,
}

enum Piece {
    Text(String),
    Node(Node, Position),
    Items(Rows, usize),
    Links(Chain, usize),
}

/// How tightly an expression binds when it is written without parentheses.
/// Infix forms always bring their own.
fn tier(t: Term) -> u8 {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form is written without parentheses"
    )]
    match t {
        Term::Unary(Kind::KeywordNot, _) => 4,
        Term::Unary(..) => 8,
        // A negative literal reads back as a prefix minus.
        Term::Number(v) if stored(v).starts_with('-') => 8,
        Term::Select(..) | Term::Dot { .. } | Term::Call(..) | Term::Spread(..) => POSTFIX,
        _ => 11,
    }
}

const POSTFIX: u8 = 10;

struct Names<'a> {
    graph: &'a Graph,
    todo: Vec<Piece>,
    output: String,
    left: usize,
}

impl Names<'_> {
    fn term(&self, n: Node) -> Term {
        self.graph.expr(n).term
    }

    fn push(&mut self, s: &str) {
        self.todo.push(Piece::Text(s.to_owned()));
    }

    fn whole(&mut self, n: Node) {
        self.todo.push(Piece::Node(n, Position::Whole));
    }

    fn group(&mut self, n: Node) {
        self.push(")");
        self.whole(n);
        self.push("(");
    }

    fn operand(&mut self, n: Node, least: u8) {
        if tier(self.term(n)) < least {
            self.group(n);
        } else {
            self.whole(n);
        }
    }

    fn operator(&mut self, k: Kind) {
        let label = describe(k, false).trim_matches('\'');
        self.push(&format!(" {label} "));
    }

    /// Whether all of the text fitted within the length bound.
    fn write(&mut self, s: &str) -> bool {
        for c in s.chars() {
            let Some(left) = self.left.checked_sub(c.len_utf16()) else {
                return false;
            };
            self.left = left;
            self.output.push(c);
        }
        true
    }

    fn expand(&mut self, n: Node, position: Position) -> bool {
        let term = self.term(n);
        if let Term::Comparison(_, chain) = term
            && self.graph.links.get(chain.0).is_none_or(Vec::is_empty)
        {
            // It has no source spelling and does not mean its operand.
            return self.write("<comparison with no links>");
        }
        let grouped = match position {
            Position::Whole => false,
            Position::Prefixed => !matches!(
                term,
                Term::Read(_)
                    | Term::Parameter(_)
                    | Term::Number(_)
                    | Term::Text(..)
                    | Term::Boolean(_)
                    | Term::Dot { .. }
                    | Term::Select(..)
            ),
            Position::Spread => tier(term) < POSTFIX,
            Position::Selected => matches!(term, Term::Spread(..)) || tier(term) < POSTFIX,
        };
        if grouped {
            self.group(n);
            return true;
        }
        match term {
            Term::Read(v) | Term::Parameter(v) => return self.write(&name(self.graph, v)),
            Term::Text(v, _) => return self.write(&format!("'{}'", name(self.graph, v))),
            Term::Number(v) => return self.write(&stored(v)),
            Term::Boolean(v) => return self.write(if v { "true" } else { "false" }),
            Term::Empty => return self.write("()"),
            Term::Block(_) => return self.write("{...}"),
            Term::Hole => return self.write("(hole)"),
            Term::Call(target, _) => {
                self.push("(...)");
                // `a.f(...)` is a dot call. `(a.f)(...)` calls the edge `a.f`.
                if matches!(
                    self.term(target),
                    Term::Dot {
                        arguments: None,
                        ..
                    }
                ) {
                    self.group(target);
                } else {
                    self.operand(target, POSTFIX);
                }
            }
            Term::Dot {
                receiver,
                member,
                arguments,
                ..
            } => {
                if arguments.is_some() {
                    self.push("(...)");
                }
                self.push(&name(self.graph, member));
                self.push(".");
                self.operand(receiver, POSTFIX);
            }
            Term::Spread(inner, _) => {
                self.push("*");
                self.todo.push(Piece::Node(inner, Position::Spread));
            }
            Term::Select(target, r) => {
                self.push("]");
                self.todo.push(Piece::Items(r, 0));
                self.push("[");
                self.todo.push(Piece::Node(target, Position::Selected));
            }
            Term::Capture(r) => {
                self.push(")");
                self.todo.push(Piece::Items(r, 0));
                self.push("(");
            }
            Term::List(r) => {
                self.push("]");
                self.todo.push(Piece::Items(r, 0));
                self.push("[");
            }
            Term::Unary(k, v) => {
                self.todo.push(Piece::Node(v, Position::Prefixed));
                let minus = matches!(k, Kind::Minus);
                self.push(if minus { "-" } else { "not " });
            }
            Term::Binary(k, l, r) => {
                #[expect(
                    clippy::wildcard_enum_match_arm,
                    reason = "every other infix operator is arithmetic"
                )]
                let (left, right) = match k {
                    Kind::Caret => (POSTFIX, 8),
                    Kind::KeywordAnd | Kind::KeywordOr | Kind::KeywordXor => (3, 4),
                    _ => (6, 8),
                };
                self.push(")");
                self.operand(r, right);
                self.operator(k);
                self.operand(l, left);
                self.push("(");
            }
            Term::Comparison(first, chain) => {
                self.push(")");
                self.todo.push(Piece::Links(chain, 0));
                self.operand(first, 6);
                self.push("(");
            }
            Term::Grace(inner, _, _) => self.whole(inner),
        }
        true
    }

    fn step(&mut self, next: Piece) -> bool {
        match next {
            Piece::Text(s) => return self.write(&s),
            Piece::Node(n, position) => return self.expand(n, position),
            Piece::Items(r, i) => {
                if let Some(&v) = self.graph.bundle_items(r).get(i) {
                    self.todo.push(Piece::Items(r, i.saturating_add(1)));
                    self.whole(v);
                    if i > 0 {
                        self.push(", ");
                    }
                }
            }
            Piece::Links(chain, i) => {
                let steps = self.graph.links.get(chain.0);
                if let Some(step) = steps.and_then(|list| list.get(i)) {
                    self.todo.push(Piece::Links(chain, i.saturating_add(1)));
                    self.operand(step.operand, 6);
                    self.operator(step.op);
                }
            }
        }
        true
    }
}

pub(super) fn open(g: &Graph, n: Node) -> String {
    let mut names = Names {
        graph: g,
        todo: vec![Piece::Node(n, Position::Whole)],
        output: String::new(),
        left: LENGTH,
    };
    for _ in 0..WORK {
        let Some(next) = names.todo.pop() else {
            return names.output;
        };
        if !names.step(next) {
            names.output.push('…');
            return names.output;
        }
    }
    if !names.todo.is_empty() {
        names.output.push('…');
    }
    names.output
}
