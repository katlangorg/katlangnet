//! [Structural parameter and clause patterns][law]. An atom contributes
//! exactly one item to its enclosing list, including during recovery.
//! Pattern delimiters never unwrap a group of one.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns

#![warn(clippy::arithmetic_side_effects)]

use super::{Action, Parser};
use crate::diagnostics::Problem;
use crate::layout::{self, Index};
use crate::lexer::{self, Kind, Payload, Token};
use crate::raw::{Binder, Binding, Pattern, Patterns};
use crate::reader::{spells, through};
use crate::source::Span;

#[derive(Clone, Copy)]
pub(super) enum Task {
    Atom(Patterns),
    More(Patterns),
    Meta(Patterns, usize, Span),
    Close(Patterns, Patterns, Index, usize),
}

#[expect(
    clippy::match_like_matches_macro,
    reason = "M1: visible token lookahead default"
)]
fn starts(k: Kind) -> bool {
    #[expect(clippy::wildcard_enum_match_arm, reason = "token lookahead")]
    match k {
        Kind::Star
        | Kind::Tilde
        | Kind::Number
        | Kind::Minus
        | Kind::StringLiteral
        | Kind::KeywordTrue
        | Kind::KeywordFalse
        | Kind::Identifier
        | Kind::LParen
        | Kind::LBracket => true,
        _ => false,
    }
}

fn boundary(t: Token) -> bool {
    layout::closer(t.kind) || t.is(Kind::Comma) || t.is(Kind::EndOfFile)
}

fn number(t: Token, sign: Option<Span>) -> Pattern {
    let Payload::Number(index) = t.payload else {
        unreachable!("invariant: every number indexes a decimal record")
    };
    let extent = match sign {
        Some(minus) => through(minus, t.span),
        None => t.span,
    };
    Pattern::Number {
        index,
        negative: sign.is_some(),
        extent,
    }
}

impl Parser {
    fn schedule_pattern(&mut self, task: Task) {
        self.stack.push(Action::Pattern(task));
    }

    pub(super) fn pattern_item(&mut self, into: Patterns) {
        self.schedule_pattern(Task::More(into));
        self.schedule_pattern(Task::Atom(into));
    }

    pub(super) fn parse_pattern(&mut self, text: &[u16], step: Task) {
        match step {
            Task::Atom(into) => {
                if self.input.enter(1) {
                    self.stack.push(Action::Exit);
                    self.atom(text, into);
                }
            }
            Task::More(into) => {
                let t = self.input.current();
                if t.is(Kind::Comma) {
                    self.input.advance();
                } else {
                    if !self.input.same_line()
                        || !starts(t.kind)
                        || (t.is(Kind::Star) && !layout::unary(self.input.next().kind))
                    {
                        return;
                    }
                    self.input.unseparated(t, Problem::UnseparatedPattern);
                }
                self.pattern_item(into);
            }
            Task::Meta(into, pos, start) => {
                if let Pattern::Bind(mut b) = self.tree.pattern(into, pos)
                    && matches!(b.binder, Binder::Fixed)
                {
                    b.binder = Binder::Meta;
                    self.tree.rebind(into, pos, b);
                    return;
                }
                let span = self.input.from(start);
                self.input.error(Problem::InvalidMeta, span);
            }
            Task::Close(into, items, start, errors) => {
                self.pattern_close(into, items, start, errors)
            }
        }
    }

    fn pattern_close(&mut self, into: Patterns, items: Patterns, start: Index, errors: usize) {
        let open = self.input.tape.at(start);
        let token = self.input.current();
        let sequence = open.is(Kind::LParen);
        let expected = if sequence {
            Kind::RParen
        } else {
            Kind::RBracket
        };
        self.input.expect(expected);
        let span = if token.is(expected) {
            Some(through(open.span, token.span))
        } else {
            None
        };
        if sequence {
            if let Some(extent) = span
                && errors == self.input.recovery_errors()
                && self.tree.arity(items) == 1
                && !matches!(
                    self.tree.pattern(items, 0),
                    Pattern::Bind(Binding {
                        binder: Binder::Collect(_),
                        ..
                    })
                )
            {
                self.input.error(Problem::SingletonPattern, extent);
            }
            self.tree.push_pattern(into, Pattern::Sequence(items, span));
        } else {
            self.tree.push_pattern(into, Pattern::List(items, span));
        }
    }

    fn hole(&mut self, into: Patterns) {
        let n = self.declarations.holes;
        self.declarations.holes = n.saturating_add(1);
        self.tree.push_pattern(into, Pattern::Hole(n));
    }

    fn binding(&mut self, text: &[u16], into: Patterns, name: Span, binder: Binder) {
        self.input.binding(text, name);
        self.tree
            .push_pattern(into, Pattern::Bind(Binding { name, binder }));
    }

    fn atom(&mut self, text: &[u16], into: Patterns) {
        let at = self.input.at;
        let t = self.input.current();
        #[expect(clippy::wildcard_enum_match_arm, reason = "token lookahead")]
        match t.kind {
            Kind::Star => self.collecting(text, into),
            Kind::Tilde => self.graced_pattern(text, into),
            Kind::Number => {
                self.input.advance();
                self.tree.push_pattern(into, number(t, None));
            }
            Kind::Minus => self.negative_pattern(into),
            Kind::StringLiteral => {
                self.input.advance();
                let Payload::Content(content) = t.payload else {
                    unreachable!("invariant: every string token has a content span")
                };
                self.tree.push_pattern(
                    into,
                    Pattern::Text {
                        content,
                        extent: t.span,
                    },
                );
            }
            Kind::KeywordTrue | Kind::KeywordFalse => {
                self.input.advance();
                self.tree
                    .push_pattern(into, Pattern::Boolean(t.is(Kind::KeywordTrue), t.span));
            }
            Kind::Identifier => self.identifier_pattern(text, into),
            Kind::LParen | Kind::LBracket => {
                self.input.advance();
                let items = self.tree.parameters();
                let errors = self.input.recovery_errors();
                self.schedule_pattern(Task::Close(into, items, at, errors));
                if !layout::closes(t.kind, self.input.current().kind) {
                    self.pattern_item(items);
                }
            }
            _ => self.missing_pattern(into),
        }
    }

    fn collecting(&mut self, text: &[u16], into: Patterns) {
        let marker = self.input.advance();
        if self.input.is(Kind::Star) {
            while self.input.is(Kind::Star) {
                self.input.advance();
            }
            if self.input.is(Kind::Identifier) {
                let name = self.input.advance().span;
                self.input
                    .error(Problem::RepeatedCollect(name), through(marker.span, name));
                self.binding(text, into, name, Binder::Fixed);
            } else {
                let extent = self.input.from(marker.span);
                self.input.error(Problem::MissingCollectName, extent);
                self.hole(into);
            }
            return;
        }
        let name = self.input.current();
        if !name.is(Kind::Identifier) {
            self.input.error(Problem::MissingCollectName, marker.span);
            if name.line.0 == marker.line.0 && !boundary(name) {
                self.schedule_pattern(Task::Atom(into));
            } else {
                self.hole(into);
            }
            return;
        }
        self.input.advance();
        if !lexer::attached(&marker, &name) {
            self.input.error(
                Problem::DetachedCollect(name.span),
                through(marker.span, name.span),
            );
            self.binding(text, into, name.span, Binder::Fixed);
            return;
        }
        if self.consume_postfix(Kind::Tilde) {
            self.input.error(Problem::GraceOnCollector, name.span);
        }
        self.binding(text, into, name.span, Binder::Collect(marker.span));
    }

    pub(super) fn consume_postfix(&mut self, kind: Kind) -> bool {
        let start = self.input.at;
        while self.input.is(kind) && self.input.continues() {
            self.input.advance();
        }
        self.input.at.0 > start.0
    }

    fn graced_pattern(&mut self, text: &[u16], into: Patterns) {
        let t = self.input.advance();
        while self.input.is(Kind::Tilde) && self.input.same_line() {
            self.input.advance();
        }
        let name = self.input.current();
        if name.is(Kind::Identifier) && self.input.same_line() {
            self.input.advance();
            self.consume_postfix(Kind::Tilde);
            let span = self.input.from(t.span);
            self.input.error(Problem::GraceInHead, span);
            self.binding(text, into, name.span, Binder::Fixed);
            return;
        }
        let span = self.input.from(t.span);
        self.input.error(Problem::GraceInHead, span);
        if boundary(name) {
            self.hole(into);
        } else {
            self.schedule_pattern(Task::Atom(into));
        }
    }

    fn negative_pattern(&mut self, into: Patterns) {
        let minus = self.input.advance();
        let t = self.input.current();
        if !t.is(Kind::Number) {
            self.input.here(Problem::MissingNegativeNumber);
            self.input.own();
            self.hole(into);
            return;
        }
        self.input.advance();
        if lexer::attached(&minus, &t) {
            self.tree.push_pattern(into, number(t, Some(minus.span)));
        } else {
            self.input
                .error(Problem::DetachedNegativePattern, minus.span);
            self.hole(into);
        }
    }

    fn identifier_pattern(&mut self, text: &[u16], into: Patterns) {
        let name = self.input.advance().span;
        if spells(text, name, b"meta")
            && self.input.same_line()
            && starts(self.input.current().kind)
        {
            let at = self.tree.arity(into);
            self.schedule_pattern(Task::Meta(into, at, name));
            self.schedule_pattern(Task::Atom(into));
            return;
        }
        if self.consume_postfix(Kind::Tilde) {
            let extent = self.input.from(name);
            self.input.error(Problem::GraceInHead, extent);
        }
        if self.input.is(Kind::Star)
            && !layout::unary(self.input.next().kind)
            && self.consume_postfix(Kind::Star)
        {
            let extent = self.input.from(name);
            self.input.error(Problem::SpreadInPattern(name), extent);
        }
        self.binding(text, into, name, Binder::Fixed);
    }

    fn missing_pattern(&mut self, into: Patterns) {
        let token = self.input.current();
        if boundary(token) && self.input.stand_in(None).is_some() {
            self.hole(into);
            return;
        }
        self.input.here(Problem::UnexpectedPattern(token.kind));
        if token.is(Kind::LBrace) {
            self.input.advance();
            let mut depth = 1usize;
            while depth > 0 && !self.input.is(Kind::EndOfFile) {
                let k = self.input.advance().kind;
                if matches!(k, Kind::LParen | Kind::LBracket | Kind::LBrace) {
                    depth = depth.saturating_add(1);
                } else if layout::closer(k) {
                    depth = depth.saturating_sub(1);
                }
            }
            self.input.own();
        } else if !layout::closer(token.kind) && !token.is(Kind::EndOfFile) {
            self.input.skip();
        }
        self.hole(into);
    }
}
