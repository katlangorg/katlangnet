//! [Recovery and cursor ownership][law]. Only advance consumes a
//! significant token. Trivia is visible to recovery through the index.
//! conformance: owed-closer-recovery-keeps-later-declarations, same-line-call-arguments-need-comma.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md

#![warn(clippy::arithmetic_side_effects)]

use crate::diagnostics::{Issue, Notices, Problem, Severity};
use crate::layout::{self, Head, Index, Tape};
use crate::lexer::{self, Kind, Line, Token};
use crate::recovery::{Close, End, Owed};
use crate::source::{Offset, Span, ascii};

/// Weighted levels of active nesting in the reference profile.
pub(crate) const REFERENCE: usize = 384;

/// Independent of the UTF-16 ceiling. The reference profile models
/// the weighted C# parser budget. Both use the same heap-based parser.
#[derive(Clone, Copy)]
pub enum Profile {
    Native,
    Reference,
    /// The reference budget of a module, less the given units that its
    /// importers hold while it is read.
    Nested(usize),
}

pub(crate) struct Reader {
    pub(crate) tape: Tape,
    pub(crate) at: Index,
    pub(crate) notes: Notices,
    pub(crate) owed: Owed,
    pub(crate) fill: Option<Offset>,
    pub(crate) first_reserved: Option<Offset>,
    pub(crate) recovered_literals: usize,
    pub(crate) stopped: bool,
    owned: Option<Offset>,
    reported: Option<Offset>,
    reserved: usize,
    nesting: usize,
    maximum: usize,
}

pub(crate) fn same_location(o: Option<Offset>, pos: Offset) -> bool {
    match o {
        Some(x) => x.0 == pos.0,
        None => false,
    }
}

pub(crate) fn spells(text: &[u16], name: Span, word: &[u8]) -> bool {
    match text.get(name.start.0..name.end.0) {
        Some(units) => ascii(units, word),
        None => false,
    }
}

pub(crate) fn through(first: Span, last: Span) -> Span {
    Span {
        start: first.start,
        end: last.end,
    }
}

impl Reader {
    pub(crate) fn new(tape: Tape, notes: Notices, profile: Profile) -> Self {
        let maximum = match profile {
            Profile::Native => 8192,
            Profile::Reference => REFERENCE,
            Profile::Nested(used) => REFERENCE.saturating_sub(used),
        };
        Self {
            tape,
            notes,
            maximum,
            at: Index(0),
            owed: Owed::empty(),
            fill: None,
            first_reserved: None,
            recovered_literals: 0,
            stopped: false,
            owned: None,
            reported: None,
            reserved: 0,
            nesting: 0,
        }
    }

    pub(crate) fn current(&self) -> Token {
        self.tape.at(self.at)
    }

    pub(crate) fn prev(&self) -> Token {
        self.tape.previous(self.at)
    }

    pub(crate) fn next(&self) -> Token {
        self.tape.at(self.at.next())
    }

    pub(crate) fn from(&self, first: Span) -> Span {
        through(first, self.prev().span)
    }

    pub(crate) fn is(&self, kind: Kind) -> bool {
        self.current().is(kind)
    }

    pub(crate) fn same_line(&self) -> bool {
        self.current().line.0 == self.prev().line.0
    }

    pub(crate) fn previous_leads(&self) -> bool {
        if self.at.0 == 0 {
            return false;
        }
        let p = self.at.previous();
        p.0 == 0 || self.tape.at(p.previous()).line.0 != self.prev().line.0
    }

    pub(crate) fn head(&self) -> Head {
        self.tape.head(self.at)
    }

    pub(crate) fn declares(&self) -> bool {
        self.tape.declares(self.at)
    }

    pub(crate) fn continues(&self) -> bool {
        self.tape.continues(self.at)
    }

    pub(crate) fn spread(&self) -> bool {
        self.tape.spread(self.at, self.fill)
    }

    pub(crate) fn advance(&mut self) -> Token {
        let t = self.current();
        if matches!(t.kind, Kind::Number | Kind::StringLiteral) && t.fault.is_some() {
            self.recovered_literals = self.recovered_literals.saturating_add(1);
        }
        if !t.is(Kind::EndOfFile) {
            self.at = self.at.next();
        }
        t
    }

    pub(crate) fn own(&mut self) {
        self.owned = Some(self.current().span.start);
    }

    pub(crate) fn owned(&self) -> bool {
        same_location(self.owned, self.current().span.start)
    }

    pub(crate) fn skip(&mut self) {
        self.advance();
        self.own();
    }

    pub(crate) fn stand_in(&mut self, line: Option<Line>) -> Option<Token> {
        let bad = self.tape.before(self.at);
        if let Some(t) = bad {
            if let Some(last) = self.fill
                && t.span.start.0 <= last.0
            {
                return None;
            }
            if let Some(required) = line
                && t.line.0 != required.0
            {
                return None;
            }
            self.fill = Some(t.span.start);
        }
        bad
    }

    pub(crate) fn recovery_errors(&self) -> usize {
        self.notes.errors.saturating_sub(self.reserved)
    }

    pub(crate) fn error(&mut self, issue: Problem, span: Span) {
        if !self.stopped {
            self.notes
                .report(Issue::Syntax(issue), Severity::Error, Some(span));
        }
    }

    pub(crate) fn here(&mut self, issue: Problem) {
        let span = self.current().span;
        self.error(issue, span);
    }

    pub(crate) fn warn(&mut self, issue: Problem, span: Span) {
        if !self.stopped {
            self.notes
                .report(Issue::Syntax(issue), Severity::Warning, Some(span));
        }
    }

    pub(crate) fn binding(&mut self, text: &[u16], name: Span) {
        if spells(text, name, b"load") {
            if self.first_reserved.is_none() {
                self.first_reserved = Some(name.start);
            }
            self.error(Problem::ReservedLoad, name);
            self.reserved = self.reserved.saturating_add(1);
        }
    }

    pub(crate) fn unseparated(&mut self, item: Token, issue: Problem) {
        let pos = item.span.start;
        if same_location(self.owned, pos) || same_location(self.reported, pos) {
            return;
        }
        self.reported = Some(pos);
        if self.current().span.start.0 == pos.0 && self.stand_in(None).is_some() {
            return;
        }
        self.error(issue, item.span);
    }

    pub(crate) fn enter(&mut self, weight: usize) -> bool {
        if weight > self.maximum.saturating_sub(self.nesting) {
            self.here(Problem::Nesting);
            self.stopped = true;
            return false;
        }
        self.nesting = self.nesting.saturating_add(weight);
        true
    }

    pub(crate) fn exit(&mut self, weight: usize) {
        self.nesting = self.nesting.saturating_sub(weight);
    }

    pub(crate) fn begin(&mut self, end: End, weight: usize) -> bool {
        if self.enter(weight) {
            self.owed.enter(end);
            return true;
        }
        false
    }

    pub(crate) fn finish(&mut self, end: End, weight: usize) {
        self.exit(weight);
        self.owed.exit(end);
        let token = self.current();
        let decision = self.owed.decide(end, &token);
        match decision {
            Close::Here => {
                self.advance();
            }
            Close::Wrong => {
                self.here(Problem::Expected(end.kind(), token.kind));
                self.skip();
            }
            Close::Leave => self.here(Problem::Expected(end.kind(), token.kind)),
        }
    }

    pub(crate) fn expect(&mut self, kind: Kind) {
        let t = self.current();
        if t.is(kind) {
            self.advance();
        } else {
            self.here(Problem::Expected(kind, t.kind));
        }
    }

    pub(crate) fn reject_chain(&mut self, op: Span) {
        self.error(Problem::Chain, op);
        self.stopped = true;
    }

    pub(crate) fn split_equals(&self) -> bool {
        let line = self.current().line.0;
        if self.at.0 == 0 || self.prev().line.0 < line {
            return true;
        }
        if !self.prev().is(Kind::RParen) {
            return false;
        }
        let mut i = self.at;
        let mut depth = 0usize;
        loop {
            if i.0 == 0 {
                return false;
            }
            i = i.previous();
            let t = self.tape.at(i);
            if t.line.0 != line || t.is(Kind::Equals) {
                return false;
            }
            if t.is(Kind::RParen) {
                depth = depth.saturating_add(1);
            } else if t.is(Kind::LParen) {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i.0 == 0 || self.tape.at(i.previous()).line.0 < line;
                }
            }
        }
    }

    pub(crate) fn primary_needs_recovery(&self) -> bool {
        !layout::starts(self.current().kind)
            || !self.same_line()
            || (layout::across(self.prev().kind) && self.previous_leads())
    }

    pub(crate) fn detached_minus(&self, minus: &Token) -> bool {
        let t = self.current();
        t.is(Kind::EndOfFile) || !lexer::attached(minus, &t)
    }
}
