//! [Precedence, stars and postfix forms][law]. Each expression carries
//! the lower binding power of its consumer. Only consecutive links of
//! the current invocation can enter one unparenthesized comparison.
//! conformance: first-program, same-line-call-arguments-need-comma.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#operator-precedence-comparison-chains-and-prefix-not

#![warn(clippy::arithmetic_side_effects)]

use super::{Action, Parser};
use crate::diagnostics::Problem;
use crate::layout::{self, Index};
use crate::lexer::{self, Kind, Token};
use crate::raw::{Body, Bundle, Chain, Form, Node};
use crate::recovery::End;
use crate::source::Span;

#[derive(Clone, Copy)]
pub(super) enum Lines {
    One,
    Many,
}

#[derive(Clone, Copy)]
pub(super) enum Supply {
    Call(Node),
    Member {
        receiver: Node,
        name: Span,
        fallback: Node,
        dot: Span,
    },
    SpreadReceiver {
        receiver: Node,
        callee: Node,
        dot: Span,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Delimited {
    Group,
    Block,
    Arguments(Supply),
    Trailing(Supply),
}

#[derive(Clone, Copy)]
pub(super) enum Step {
    List(Bundle, Lines),
    More(Bundle, Lines),
    Expression(usize),
    Operators(usize),
    Binary(Node, Index),
    Compare(Node, Option<Chain>, usize, Index),
    Unary,
    Negate(Index),
    Power,
    Postfix,
    Primary,
    Body(Delimited, Body, Index),
    Brackets(Option<Node>, Bundle, Index),
    Retired(Node, Index),
}

impl Parser {
    pub(super) fn parse_expression(&mut self, step: Step) {
        match step {
            Step::List(out, lines) => {
                self.expression(Step::More(out, lines));
                self.expression(Step::Expression(0));
            }
            Step::More(out, lines) => self.more(out, lines),
            Step::Expression(min) => self.begin_expression(min),
            Step::Operators(min) => self.operators(min),
            Step::Binary(left, op) => self.binary(left, op),
            Step::Compare(left, chain, depth, op) => self.comparison(left, chain, depth, op),
            Step::Unary => self.unary(),
            Step::Negate(op) => self.negate(op),
            Step::Power => self.power(),
            Step::Postfix => self.postfix(),
            Step::Primary => self.primary(),
            Step::Body(kind, body, start) => self.close_body(kind, body, start),
            Step::Brackets(lhs, items, start) => self.close_brackets(lhs, items, start),
            Step::Retired(lhs, op) => self.retired(lhs, op),
        }
    }

    fn more(&mut self, out: Bundle, lines: Lines) {
        let last = self.last();
        self.tree.put(out, last);
        let next = self.input.current();
        if next.is(Kind::Comma) {
            if !self.input.continues() {
                return;
            }
            self.input.advance();
        } else if next.is(Kind::Semicolon) {
            self.input.error(Problem::Semicolon, next.span);
            self.input.advance();
            if !layout::starts(self.input.current().kind) || self.input.declares() {
                self.input.own();
                return;
            }
        } else {
            if (!self.input.same_line() && matches!(lines, Lines::One))
                || !layout::starts(next.kind)
                || self.input.declares()
            {
                return;
            }
            if self.input.same_line() {
                self.input.unseparated(next, Problem::Unseparated);
            }
        }
        self.expression(Step::List(out, lines));
    }

    fn level(&mut self) -> bool {
        if self.input.enter(1) {
            self.stack.push(Action::Exit);
            return true;
        }
        false
    }

    fn begin_expression(&mut self, min: usize) {
        if !self.level() {
            return;
        }
        self.expression(Step::Operators(min));
        if min <= 4 && self.input.is(Kind::KeywordNot) {
            self.prefix_not();
        } else {
            self.expression(Step::Unary);
        }
    }

    pub(super) fn prefix_not(&mut self) {
        let start = self.input.at;
        self.input.advance();
        self.expression(Step::Negate(start));
        self.expression(Step::Expression(4));
    }

    fn operators(&mut self, min: usize) {
        let power = layout::precedence(self.input.current().kind);
        if power == 0 || power < min || !self.input.continues() {
            return;
        }
        let left = self.last();
        let op = self.input.at;
        self.input.advance();
        self.expression(Step::Operators(min));
        if power == 5 {
            self.expression(Step::Compare(left, None, 0, op));
        } else {
            self.expression(Step::Binary(left, op));
        }
        self.expression(Step::Expression(power.saturating_add(1)));
    }

    pub(super) fn yield_node(&mut self, form: Form, span: Span, chain: usize) {
        self.result = Some(self.tree.emit(form, Some(span), chain));
    }

    pub(super) fn placeholder(&mut self, span: Span) {
        self.yield_node(Form::Placeholder, span, 0);
    }

    pub(super) fn after_token(&mut self, t: Token) {
        let end = t.span.end;
        self.placeholder(Span { start: end, end });
    }

    fn extent(&self, n: Node) -> Span {
        let previous = self.input.prev();
        match self.tree.expr(n).span {
            Some(s) => self.input.from(s),
            None => previous.span,
        }
    }

    fn chained(&mut self, form: Form, left: Node, child_depth: usize, op: Span) {
        let depth = child_depth.saturating_add(1);
        if depth > 256 {
            self.input.reject_chain(op);
            return;
        }
        let span = self.extent(left);
        self.yield_node(form, span, depth);
    }

    fn strip_spreads(&self, mut n: Node) -> Node {
        while let Form::Spread(inner, _) = self.tree.expr(n).form {
            n = inner;
        }
        n
    }

    fn operand(&mut self, n: Node, issue: Problem) -> Node {
        let expr = self.tree.expr(n);
        if let Form::Spread(inner, _) = expr.form {
            if let Some(span) = expr.span {
                self.input.error(issue, span);
            } else {
                self.input.here(issue);
            }
            return self.strip_spreads(inner);
        }
        n
    }

    fn binary(&mut self, left: Node, op: Index) {
        let t = self.input.tape.at(op);
        let lhs = self.operand(left, Problem::MisplacedSpread);
        let last = self.last();
        let problem = if t.is(Kind::Star) && self.input.tape.at(op.next()).line.0 > t.line.0 {
            Problem::ContinuedSpread
        } else {
            Problem::MisplacedSpread
        };
        let rhs = self.operand(last, problem);
        let depth = larger(self.tree.expr(lhs).chain, self.tree.expr(rhs).chain);
        self.chained(Form::Binary(t.kind, lhs, rhs), lhs, depth, t.span);
    }

    fn comparison(&mut self, first: Node, chain: Option<Chain>, previous: usize, op: Index) {
        let t = self.input.tape.at(op);
        let (lhs, links, depth) = match chain {
            None => {
                let lhs = self.operand(first, Problem::MisplacedSpread);
                (lhs, self.tree.chain(), self.tree.expr(lhs).chain)
            }
            Some(links) => (first, links, previous),
        };
        let last = self.last();
        let rhs = self.operand(last, Problem::MisplacedSpread);
        self.tree.link(links, t.kind, rhs);
        let child = larger(depth, self.tree.expr(rhs).chain);
        if layout::precedence(self.input.current().kind) == 5 && self.input.continues() {
            let at = self.input.at;
            self.input.advance();
            self.expression(Step::Compare(lhs, Some(links), child, at));
            self.expression(Step::Expression(6));
        } else {
            self.chained(Form::Comparison(lhs, links), lhs, child, t.span);
        }
    }

    fn unary(&mut self) {
        if !self.level() {
            return;
        }
        if !self.input.is(Kind::Minus) {
            self.expression(Step::Power);
            self.expression(Step::Postfix);
            self.expression(Step::Primary);
            return;
        }
        let at = self.input.at;
        let minus = self.input.advance();
        if self.input.detached_minus(&minus) {
            let boundary =
                self.input.is(Kind::EndOfFile) || layout::closer(self.input.current().kind);
            if boundary
                && let Some(bad) = self.input.stand_in(Some(minus.line))
                && lexer::attached(&minus, &bad)
            {
                self.placeholder(bad.span);
                self.negate(at);
                return;
            }
            self.input.error(Problem::DetachedMinus, minus.span);
            if boundary || self.input.declares() {
                self.input.own();
                self.after_token(minus);
                return;
            }
        } else {
            self.expression(Step::Negate(at));
        }
        self.expression(Step::Unary);
    }

    fn negate(&mut self, op: Index) {
        let last = self.last();
        let rhs = self.operand(last, Problem::MisplacedSpread);
        let t = self.input.tape.at(op);
        let span = self.input.from(t.span);
        self.yield_node(Form::Unary(t.kind, rhs), span, 0);
    }

    fn power(&mut self) {
        if self.input.is(Kind::Caret) && self.input.continues() {
            let left = self.last();
            let at = self.input.at;
            self.input.advance();
            self.expression(Step::Binary(left, at));
            self.expression(Step::Unary);
        }
    }

    fn call_start(&self) -> bool {
        matches!(self.input.current().kind, Kind::LParen | Kind::LBrace) && self.input.continues()
    }

    fn postfix(&mut self) {
        if !self.input.continues() {
            return;
        }
        let at = self.input.at;
        let t = self.input.current();
        let lhs = self.last();
        #[expect(clippy::wildcard_enum_match_arm, reason = "token lookahead")]
        match t.kind {
            Kind::Star if self.input.spread() => {
                self.expression(Step::Postfix);
                self.postfix_spread(lhs);
            }
            Kind::LBracket if !self.input.owned() => {
                self.expression(Step::Postfix);
                self.brackets(Some(lhs));
            }
            Kind::Colon => {
                self.expression(Step::Postfix);
                self.input.advance();
                let n = self.strip_spreads(lhs);
                if self.input.same_line() && retired_operand(self.input.current().kind) {
                    self.expression(Step::Retired(n, at));
                    self.expression(Step::Primary);
                } else {
                    self.input.error(Problem::RetiredColon, t.span);
                    self.result = Some(n);
                }
            }
            Kind::Tilde => {
                self.expression(Step::Postfix);
                self.reject_grace();
            }
            Kind::Dot => {
                self.expression(Step::Postfix);
                self.input.advance();
                self.dot(lhs, t);
            }
            Kind::LParen | Kind::LBrace if callable(self.tree.expr(lhs).form) => {
                self.expression(Step::Postfix);
                self.arguments(Supply::Call(lhs));
            }
            _ => {}
        }
    }

    fn postfix_spread(&mut self, n: Node) {
        let prev = self.input.tape.operand_end(self.input.at, self.input.fill);
        let star = self.input.advance();
        if lexer::attached(&prev, &star) {
            self.chained(
                Form::Spread(n, star.span),
                n,
                self.tree.expr(n).chain,
                star.span,
            );
        } else {
            while self.input.is(Kind::Star) && self.input.same_line() && self.input.spread() {
                self.input.advance();
            }
            let span = self.extent(n);
            self.input.error(Problem::DetachedSpread(n), span);
            self.input.own();
        }
    }

    fn retired(&mut self, n: Node, at: Index) {
        let colon = self.input.tape.at(at);
        let span = self.input.from(colon.span);
        self.input.error(Problem::RetiredColon, span);
        let selector = self.last();
        let items = self.tree.bundle();
        self.tree.put(items, selector);
        self.chained(
            Form::Select(n, items),
            n,
            self.tree.expr(n).chain,
            colon.span,
        );
    }

    pub(super) fn brackets(&mut self, lhs: Option<Node>) {
        let at = self.input.at;
        self.input.advance();
        if !self.input.begin(End::Bracket, 1) {
            return;
        }
        let items = self.tree.bundle();
        self.expression(Step::Brackets(lhs, items, at));
        if !self.input.is(Kind::RBracket) {
            self.expression(Step::List(items, Lines::Many));
        }
    }

    fn close_brackets(&mut self, lhs: Option<Node>, items: Bundle, at: Index) {
        self.input.finish(End::Bracket, 1);
        let start = self.input.tape.at(at);
        match lhs {
            None => self.yield_node(Form::List(items), self.input.from(start.span), 0),
            Some(n) => self.chained(
                Form::Select(n, items),
                n,
                self.tree.expr(n).chain,
                start.span,
            ),
        }
    }

    pub(super) fn delimited(&mut self, what: Delimited) {
        let start = self.input.at;
        self.input.advance();
        let (end, weight) = delimiter(what);
        if !self.input.begin(end, weight) {
            return;
        }
        let block = matches!(end, End::Brace);
        let items = self.tree.bundle();
        let body = self.tree.body(items, block);
        self.expression(Step::Body(what, body, start));
        if block {
            self.start_block(body);
        } else {
            self.start_parentheses(body);
        }
    }

    fn close_body(&mut self, what: Delimited, body: Body, start: Index) {
        let (end, weight) = delimiter(what);
        self.input.finish(end, weight);
        let open = self.input.tape.at(start);
        let extent = self.input.from(open.span);
        match what {
            Delimited::Group => self.result = Some(self.tree.group(body, extent)),
            Delimited::Block => self.yield_node(Form::Block(body), extent, 0),
            Delimited::Arguments(supply) | Delimited::Trailing(supply) => {
                let arguments =
                    if matches!(what, Delimited::Trailing(_)) || self.tree.declares(body) {
                        let block = self.tree.emit(Form::Block(body), Some(extent), 0);
                        let single = self.tree.bundle();
                        self.tree.put(single, block);
                        single
                    } else {
                        self.tree.scope(body).output
                    };
                self.complete_call(supply, Some(arguments), open.span);
            }
        }
    }

    fn arguments(&mut self, supply: Supply) {
        if self.input.is(Kind::LParen) {
            self.delimited(Delimited::Arguments(supply));
        } else {
            self.delimited(Delimited::Trailing(supply));
        }
    }

    fn complete_call(&mut self, supply: Supply, arguments: Option<Bundle>, opening: Span) {
        match supply {
            Supply::Call(callee) => {
                let Some(args) = arguments else {
                    unreachable!("invariant: an ordinary call has an argument bundle")
                };
                self.chained(
                    Form::Call(callee, args),
                    callee,
                    self.tree.expr(callee).chain,
                    opening,
                );
            }
            Supply::Member {
                receiver,
                name,
                fallback,
                dot,
            } => {
                let form = Form::Dot {
                    receiver,
                    member: name,
                    arguments,
                    fallback,
                };
                self.chained(form, receiver, self.tree.expr(receiver).chain, dot);
            }
            Supply::SpreadReceiver {
                receiver,
                callee,
                dot,
            } => {
                let args = self.tree.bundle();
                self.tree.put(args, receiver);
                if let Some(tail) = arguments {
                    self.tree.extend(args, tail);
                }
                self.chained(
                    Form::Call(callee, args),
                    receiver,
                    self.tree.expr(receiver).chain,
                    dot,
                );
            }
        }
    }

    fn dot(&mut self, receiver: Node, dot: Token) {
        if (!self.input.same_line() || self.input.previous_leads()) && self.input.declares() {
            if self.input.stand_in(None).is_none() {
                let problem = Problem::DeclarationMember {
                    same_line: self.input.same_line(),
                };
                self.input.error(problem, dot.span);
            }
            self.input.own();
            return;
        }
        let Some((name, fallback)) = self.dot_name(dot) else {
            return;
        };
        let supply = if matches!(self.tree.expr(receiver).form, Form::Spread(_, _)) {
            Supply::SpreadReceiver {
                receiver,
                callee: fallback,
                dot: dot.span,
            }
        } else {
            Supply::Member {
                receiver,
                name,
                fallback,
                dot: dot.span,
            }
        };
        if self.call_start() {
            self.arguments(supply);
        } else {
            self.complete_call(supply, None, dot.span);
        }
    }
}

fn delimiter(what: Delimited) -> (End, usize) {
    match what {
        Delimited::Group => (End::Paren, 2),
        Delimited::Block => (End::Brace, 2),
        Delimited::Arguments(_) => (End::Paren, 1),
        Delimited::Trailing(_) => (End::Brace, 3),
    }
}

fn larger(x: usize, y: usize) -> usize {
    if x > y { x } else { y }
}

fn retired_operand(k: Kind) -> bool {
    layout::unary(k) && !matches!(k, Kind::Minus)
}

fn callable(form: Form) -> bool {
    matches!(
        form,
        Form::Resolve(_)
            | Form::Dot {
                arguments: None,
                ..
            }
            | Form::Grace(_, _)
    )
}
