//! [Atoms and recovery][law]. Bad tokens are invisible to lookahead.
//! Only a missing piece can claim one as an already reported error.
//! conformance: string-double-quote-run-ends-with-its-line, owed-closer-recovery-keeps-later-declarations.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#delimiters-grouping-extent-and-unary-spans

#![warn(clippy::arithmetic_side_effects)]

use super::Parser;
use super::expression::{Delimited, Step};
use crate::diagnostics::Problem;
use crate::layout;
use crate::lexer::{self, Kind, Payload, Token};
use crate::raw::{Form, Grace, Node};
use crate::reader::through;
use crate::source::Span;

#[derive(Clone, Copy)]
struct Run {
    last: Token,
    count: usize,
    attached: bool,
}

impl Parser {
    pub(super) fn primary(&mut self) {
        if self.input.primary_needs_recovery() && self.recover_operand() {
            return;
        }
        let t = self.input.current();
        #[expect(clippy::wildcard_enum_match_arm, reason = "token lookahead")]
        match t.kind {
            Kind::Number => {
                self.input.advance();
                let Payload::Number(index) = t.payload else {
                    unreachable!("invariant: the lexer indexes each numeric token")
                };
                self.yield_node(Form::Number(index), t.span, 0);
            }
            Kind::StringLiteral => {
                self.input.advance();
                self.yield_node(text_form(t), t.span, 0);
            }
            Kind::KeywordTrue | Kind::KeywordFalse => {
                self.input.advance();
                self.yield_node(Form::Boolean(t.is(Kind::KeywordTrue)), t.span, 0);
            }
            Kind::Identifier | Kind::Tilde => self.name(),
            Kind::LParen => self.delimited(Delimited::Group),
            Kind::LBrace => self.delimited(Delimited::Block),
            Kind::LBracket => self.brackets(None),
            Kind::KeywordNot => {
                self.input.error(Problem::MisplacedNot, t.span);
                self.prefix_not();
            }
            Kind::KeywordOpen => self.junk(t, Problem::ExpressionOpen),
            Kind::Star => self.initial_star(t),
            Kind::Semicolon => self.junk(t, Problem::Semicolon),
            Kind::Colon => self.junk(t, Problem::InitialColon),
            Kind::Equals => {
                let issue = if self.input.split_equals() {
                    Problem::SplitEquals
                } else {
                    Problem::SameLineEquals
                };
                self.junk(t, issue);
            }
            _ => self.unexpected(t),
        }
    }

    fn recover_operand(&mut self) -> bool {
        let t = self.input.current();
        let prev = self.input.prev();
        let end = layout::closer(t.kind) || t.is(Kind::EndOfFile);
        if !layout::starts(t.kind)
            && (end || matches!(t.kind, Kind::Comma | Kind::Semicolon) || self.input.continues())
        {
            let line = if prev.is(Kind::Bad) {
                Some(t.line)
            } else {
                None
            };
            if let Some(bad) = self.input.stand_in(line) {
                self.placeholder(bad.span);
                return true;
            }
        }
        if prev.is(Kind::Star) && end {
            self.input.error(Problem::MissingProduct, prev.span);
            self.after_token(prev);
            return true;
        }
        if !self.input.declares() {
            return false;
        }
        if let Some(bad) = self.input.stand_in(None) {
            self.placeholder(bad.span);
        } else {
            self.input.own();
            let issue = Problem::MissingOperand {
                after: prev.kind,
                same_line: self.input.same_line(),
            };
            self.input.error(issue, prev.span);
            self.after_token(prev);
        }
        true
    }

    fn unexpected(&mut self, t: Token) {
        let owed = self.input.owed.owns(t.kind);
        if !(layout::closer(t.kind) && !owed && self.input.owed.inside()) {
            self.input.error(Problem::Unexpected(t.kind), t.span);
            if !owed && !t.is(Kind::EndOfFile) {
                self.input.skip();
            }
        }
        self.placeholder(t.span);
    }

    fn initial_star(&mut self, t: Token) {
        self.input.error(Problem::CollectInExpression, t.span);
        self.input.advance();
        while self.input.is(Kind::Star) {
            self.input.advance();
        }
        if layout::unary(self.input.current().kind) && self.input.same_line() {
            self.expression(Step::Unary);
        } else {
            self.input.own();
            self.placeholder(t.span);
        }
    }

    fn junk(&mut self, t: Token, issue: Problem) {
        self.input.error(issue, t.span);
        self.input.skip();
        self.placeholder(t.span);
    }

    fn tildes(&mut self, first: Token) -> Run {
        let mut run = Run {
            last: first,
            count: 0,
            attached: true,
        };
        while self.input.is(Kind::Tilde) && self.input.same_line() {
            let token = self.input.advance();
            run = append(run, token);
        }
        run
    }

    pub(super) fn reject_grace(&mut self) {
        let first = self.input.advance();
        let rest = self.tildes(first);
        self.input
            .error(Problem::InvalidGrace, through(first.span, rest.last.span));
        self.input.own();
    }

    fn name(&mut self) {
        let first = self.input.current();
        let mut attached = true;
        let mut prefix = 0usize;
        if first.is(Kind::Tilde) {
            self.input.advance();
            let run = self.tildes(first);
            if !self.input.is(Kind::Identifier) || !self.input.same_line() {
                let span = through(first.span, run.last.span);
                self.input.error(Problem::InvalidGrace, span);
                self.input.own();
                self.placeholder(span);
                return;
            }
            attached = run.attached && lexer::attached(&run.last, &self.input.current());
            prefix = run.count.saturating_add(1);
        }
        let name = self.input.advance();
        let suffix = self.tildes(name);
        if !suffix.attached {
            self.input.own();
        }
        let span = through(first.span, suffix.last.span);
        let grace = Grace {
            prefix,
            suffix: suffix.count,
        };
        self.result = Some(self.reference(name, grace, span, attached && suffix.attached));
    }

    fn reference(&mut self, name: Token, grace: Grace, span: Span, attached: bool) -> Node {
        let inner = self.tree.emit(Form::Resolve(name.span), Some(name.span), 0);
        if !attached {
            self.input.error(Problem::DetachedGrace(name.span), span);
        } else if grace.prefix != 0 || grace.suffix != 0 {
            return self.tree.emit(Form::Grace(inner, grace), Some(span), 0);
        }
        inner
    }

    pub(super) fn dot_name(&mut self, dot: Token) -> Option<(Span, Node)> {
        let first = self.input.current();
        let mut prefix = 0usize;
        let mut attached = true;
        if first.is(Kind::Tilde) && lexer::attached(&dot, &first) {
            let run = self.tildes(dot);
            if !self.input.is(Kind::Identifier) || !self.input.same_line() {
                self.input
                    .error(Problem::InvalidGrace, through(first.span, run.last.span));
                self.input.own();
                return None;
            }
            attached = run.attached && lexer::attached(&run.last, &self.input.current());
            prefix = run.count;
        }
        if !self.input.is(Kind::Identifier) {
            if self.input.stand_in(None).is_none() {
                self.input.here(Problem::MissingMember);
                self.input.own();
            }
            return None;
        }
        let name = self.input.advance();
        let grace = Grace { prefix, suffix: 0 };
        let fallback = self.reference(name, grace, through(first.span, name.span), attached);
        Some((name.span, fallback))
    }
}

fn append(run: Run, token: Token) -> Run {
    Run {
        last: token,
        count: run.count.saturating_add(1),
        attached: run.attached && lexer::attached(&run.last, &token),
    }
}

pub(super) fn text_form(t: Token) -> Form {
    let Payload::Content(content) = t.payload else {
        unreachable!("invariant: a string token includes the span of its content")
    };
    Form::Text {
        content,
        recovered: t.fault.is_some(),
    }
}
