//! Syntactic [line and declaration rules][lines]. Lookahead reads only tokens.
//! A right-to-left pass indexes balanced regions and same-line heads, so
//! probing every suffix of a malformed nested call or target list stays linear.
//! conformance: same-line-slots-need-comma, owed-closer-recovery-keeps-later-declarations.
//!
//! [lines]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#line-rules-and-declaration-heads

#![warn(clippy::arithmetic_side_effects)]
#![expect(clippy::wildcard_enum_match_arm, reason = "token lookahead")]

use crate::lexer::{self, Kind, Token};
use crate::source::Offset;

/// Index among significant tokens.
#[derive(Clone, Copy)]
pub(crate) struct Index(pub usize);

impl Index {
    pub(crate) fn next(self) -> Self {
        Self(self.0.saturating_add(1))
    }

    pub(crate) fn previous(self) -> Self {
        Self(self.0.saturating_sub(1))
    }
}

/// Index in the original token stream, including comments and bad tokens.
#[derive(Clone, Copy)]
pub(crate) struct Raw(pub usize);

/// The index in a clause head names its matched ')'. For an invalid
/// Boolean head it is the last token before the output markers and '='.
#[derive(Clone, Copy)]
pub(crate) enum Head {
    None,
    Open,
    PublicOpen,
    Property,
    PublicProperty,
    GracedProperty,
    Clause(Index),
    PublicClause(Index),
    Reserved(Index),
    Binding,
}

#[derive(Clone, Copy)]
struct Entry {
    raw: Raw,
    bad: Option<Raw>,
    faults: usize,
    barrier: Index,
    run_end: Index,
    head: Head,
}

pub(crate) struct Tape {
    entries: Vec<Entry>,
    pub(crate) tokens: Vec<Token>,
    end: Index,
}

pub(crate) fn closer(k: Kind) -> bool {
    matches!(k, Kind::RParen | Kind::RBrace | Kind::RBracket)
}

pub(crate) fn closes(l: Kind, r: Kind) -> bool {
    match l {
        Kind::LParen => matches!(r, Kind::RParen),
        Kind::LBrace => matches!(r, Kind::RBrace),
        Kind::LBracket => matches!(r, Kind::RBracket),
        _ => false,
    }
}

pub(crate) fn precedence(k: Kind) -> usize {
    match k {
        Kind::KeywordOr => 1,
        Kind::KeywordXor => 2,
        Kind::KeywordAnd => 3,
        Kind::LessThan
        | Kind::GreaterThan
        | Kind::LessEqual
        | Kind::GreaterEqual
        | Kind::EqualEqual
        | Kind::BangEqual => 5,
        Kind::Plus | Kind::Minus => 6,
        Kind::Star | Kind::Slash | Kind::KeywordDiv | Kind::KeywordMod => 7,
        _ => 0,
    }
}

#[expect(
    clippy::match_like_matches_macro,
    reason = "M1: visible token lookahead default"
)]
pub(crate) fn starts(k: Kind) -> bool {
    match k {
        Kind::Number
        | Kind::StringLiteral
        | Kind::KeywordTrue
        | Kind::KeywordFalse
        | Kind::Identifier
        | Kind::Minus
        | Kind::KeywordNot
        | Kind::Tilde
        | Kind::LParen
        | Kind::LBrace
        | Kind::LBracket
        | Kind::KeywordOpen => true,
        _ => false,
    }
}

pub(crate) fn unary(k: Kind) -> bool {
    starts(k) && !matches!(k, Kind::KeywordOpen | Kind::KeywordNot)
}

fn independent(t: &Token, next: &Token) -> bool {
    if matches!(t.kind, Kind::Minus) {
        unary(next.kind) && lexer::attached(t, next)
    } else {
        starts(t.kind)
    }
}

pub(crate) fn across(k: Kind) -> bool {
    matches!(k, Kind::Dot | Kind::Comma | Kind::Caret) || precedence(k) > 0
}

fn continues(prev: &Token, t: &Token, next: &Token, declaration: bool) -> bool {
    if t.line.0 == prev.line.0 {
        return matches!(
            t.kind,
            Kind::LParen | Kind::LBrace | Kind::LBracket | Kind::Colon | Kind::Tilde
        ) || across(t.kind);
    }
    across(t.kind) && !declaration && !independent(t, next)
}

fn postfix(prev: &Token, star: &Token, next: &Token, declaration: bool, decoration: bool) -> bool {
    if matches!(next.kind, Kind::EndOfFile) || next.line.0 != star.line.0 {
        return lexer::attached(prev, star);
    }
    !unary(next.kind) || declaration || decoration
}

fn skipped(t: &Token) -> bool {
    matches!(t.kind, Kind::Bad | Kind::Comment)
}

fn visible(tokens: &[Token]) -> Vec<Entry> {
    let mut entries = Vec::new();
    let mut bad = None;
    let mut faults = 0usize;
    let mut raw = 0usize;
    for t in tokens {
        if t.fault.is_some() {
            faults = faults.saturating_add(1);
        }
        if t.is(Kind::Bad) {
            bad = Some(Raw(raw));
        }
        if !skipped(t) {
            let at = Index(entries.len());
            entries.push(Entry {
                raw: Raw(raw),
                bad,
                faults,
                barrier: at,
                run_end: at,
                head: Head::None,
            });
            bad = None;
        }
        raw = raw.saturating_add(1);
    }
    entries
}

impl Tape {
    pub(crate) fn new(tokens: Vec<Token>) -> Self {
        let entries = visible(&tokens);
        let end = Index(entries.len().saturating_sub(1));
        let mut tape = Self {
            entries,
            tokens,
            end,
        };
        tape.index_heads();
        tape
    }

    fn index_heads(&mut self) {
        let mut i = self.end;
        while i.0 > 0 {
            i = i.previous();
            let entry = self.describe(i);
            let Some(slot) = self.entries.get_mut(i.0) else {
                unreachable!("invariant: the reverse scan starts at the end of the tape")
            };
            *slot = entry;
        }
    }

    // Probes beyond the end observe exactly EOF. The source-length
    // refusal has no tokens and never enters a grammar production.
    fn entry(&self, i: Index) -> Entry {
        let index = if i.0 > self.end.0 { self.end } else { i };
        match self.entries.get(index.0) {
            Some(&e) => e,
            None => unreachable!("invariant: a grammar tape includes EOF"),
        }
    }

    pub(crate) fn raw(&self, id: Raw) -> Token {
        match self.tokens.get(id.0) {
            Some(&t) => t,
            None => unreachable!("invariant: an indexed token is in the token stream"),
        }
    }

    pub(crate) fn previous(&self, i: Index) -> Token {
        if i.0 == 0
            && let Some(bad) = self.before(i)
        {
            return bad;
        }
        self.at(i.previous())
    }

    pub(crate) fn at(&self, i: Index) -> Token {
        self.raw(self.entry(i).raw)
    }

    pub(crate) fn before(&self, i: Index) -> Option<Token> {
        #[expect(
            clippy::manual_map,
            reason = "K5: explicit case analysis keeps closures out of the kernel"
        )]
        match self.entry(i).bad {
            Some(index) => Some(self.raw(index)),
            None => None,
        }
    }

    pub(crate) fn faulty(&self, first: Index, last: Index) -> bool {
        self.at(first).fault.is_some() || self.entry(first).faults != self.entry(last).faults
    }

    pub(crate) fn head(&self, i: Index) -> Head {
        self.entry(i).head
    }

    pub(crate) fn declares(&self, i: Index) -> bool {
        !matches!(self.head(i), Head::None)
    }

    pub(crate) fn continues(&self, i: Index) -> bool {
        continues(
            &self.previous(i),
            &self.at(i),
            &self.at(i.next()),
            self.declares(i),
        )
    }

    pub(crate) fn operand_end(&self, i: Index, fill: Option<Offset>) -> Token {
        let raw = self.entry(i).raw;
        if let Some(offset) = fill {
            let before = self.raw(Raw(raw.0.saturating_sub(1)));
            if before.is(Kind::Bad) && before.span.start.0 == offset.0 {
                return before;
            }
        }
        self.previous(i)
    }

    pub(crate) fn spread(&self, i: Index, fill: Option<Offset>) -> bool {
        let next = self.at(i.next());
        let decoration =
            next.is(Kind::Tilde) && self.at(self.entry(i.next()).run_end).is(Kind::Dot);
        postfix(
            &self.operand_end(i, fill),
            &self.at(i),
            &next,
            self.declares(i.next()),
            decoration,
        )
    }

    // The first token that is neither an atom nor the start of a balanced
    // region is the only possible closer for an immediately preceding opener.
    fn barrier(&self, i: Index, k: Kind) -> Index {
        if closer(k) || matches!(k, Kind::EndOfFile) {
            return i;
        }
        let stop = self.entry(i.next()).barrier;
        if matches!(k, Kind::LParen | Kind::LBrace | Kind::LBracket) {
            if closes(k, self.at(stop).kind) {
                return self.entry(stop.next()).barrier;
            }
            return i;
        }
        stop
    }

    fn after_markers(&self, i: Index) -> Index {
        let next = i.next();
        if self.at(next).is(Kind::Star) && self.at(next).line.0 == self.at(i).line.0 {
            return self.entry(next).run_end;
        }
        next
    }

    fn clause_close(&self, i: Index) -> Option<Index> {
        let l = i.next();
        if !self.at(l).is(Kind::LParen) || self.at(l).line.0 != self.at(i).line.0 {
            return None;
        }
        let r = self.entry(l.next()).barrier;
        if !self.at(r).is(Kind::RParen) {
            return None;
        }
        let e = self.at(self.after_markers(r));
        if e.is(Kind::Equals) && e.line.0 == self.at(r).line.0 {
            return Some(r);
        }
        None
    }

    fn named_head(&self, i: Index, kind: Kind) -> Head {
        let literal = matches!(kind, Kind::KeywordTrue | Kind::KeywordFalse);
        let line = self.at(i).line.0;
        let j = self.after_markers(i);
        let t = self.at(j);
        if t.is(Kind::Equals) && t.line.0 == line {
            if literal {
                return Head::Reserved(i);
            }
            return Head::Property;
        }
        if !literal && t.is(Kind::Comma) && self.target_list(j.next(), line) {
            return Head::Binding;
        }
        if let Some(close) = self.clause_close(i) {
            if literal {
                return Head::Reserved(close);
            }
            return Head::Clause(close);
        }
        Head::None
    }

    fn target_list(&self, i: Index, line: usize) -> bool {
        self.at(i).line.0 == line && matches!(self.head(i), Head::Property | Head::Binding)
    }

    fn public_head(&self, i: Index) -> Head {
        if self.at(i).line.0 != self.at(i.next()).line.0 {
            return Head::None;
        }
        match self.head(i.next()) {
            Head::Open => Head::PublicOpen,
            Head::Property => Head::PublicProperty,
            Head::Clause(r) => Head::PublicClause(r),
            Head::Reserved(r) => {
                if matches!(
                    self.at(i.next()).kind,
                    Kind::KeywordTrue | Kind::KeywordFalse
                ) {
                    return Head::Reserved(r);
                }
                Head::None
            }
            Head::None
            | Head::Binding
            | Head::GracedProperty
            | Head::PublicOpen
            | Head::PublicProperty
            | Head::PublicClause(_) => Head::None,
        }
    }

    fn classify(&self, i: Index, t: &Token) -> Head {
        match t.kind {
            Kind::KeywordOpen => Head::Open,
            Kind::KeywordPublic => self.public_head(i),
            Kind::Identifier | Kind::KeywordTrue | Kind::KeywordFalse => self.named_head(i, t.kind),
            Kind::Tilde
                if t.line.0 == self.at(i.next()).line.0
                    && matches!(
                        self.head(i.next()),
                        Head::GracedProperty | Head::Property | Head::PublicProperty
                    ) =>
            {
                Head::GracedProperty
            }
            Kind::Star if self.target_list(i.next(), t.line.0) => Head::Binding,
            _ => Head::None,
        }
    }

    fn describe(&self, i: Index) -> Entry {
        let t = self.at(i);
        let next = self.at(i.next());
        let marks = (t.is(Kind::Star) && next.is(Kind::Star) && t.line.0 == next.line.0)
            || (t.is(Kind::Tilde) && next.is(Kind::Tilde));
        let run_end = if marks {
            self.entry(i.next()).run_end
        } else {
            i.next()
        };
        Entry {
            barrier: self.barrier(i, t.kind),
            run_end,
            head: self.classify(i, &t),
            ..self.entry(i)
        }
    }
}
