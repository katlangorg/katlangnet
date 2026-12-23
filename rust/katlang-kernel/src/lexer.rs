//! [Physical lines, tokens and raw strings][law]. Includes comments and
//! rejected characters. Only the grammar cursor skips those tokens.
//! conformance: string-single-quoted-text-is-raw, string-double-quote-run-ends-with-its-line.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md

#![warn(clippy::arithmetic_side_effects)]

use crate::decimal::{self, Magnitude};
use crate::diagnostics::{Fault, Issue, Notices, Severity};
use crate::source::{Offset, Span, ascii, space};
use crate::unicode::{digit, start};

pub const MAX_SOURCE: usize = 2_097_152;
pub const MAX_NOTICES: usize = 1000;

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum Kind {
    Number,
    Identifier,
    StringLiteral,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    LessThan,
    GreaterThan,
    LessEqual,
    GreaterEqual,
    EqualEqual,
    BangEqual,
    KeywordDiv,
    KeywordMod,
    KeywordAnd,
    KeywordOr,
    KeywordXor,
    KeywordNot,
    KeywordPublic,
    KeywordOpen,
    KeywordTrue,
    KeywordFalse,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semicolon,
    Equals,
    Colon,
    Dot,
    Tilde,
    Comment,
    EndOfFile,
    Bad,
}

#[derive(Clone, Copy)]
pub struct Line(pub usize);
#[derive(Clone, Copy)]
pub struct Column(pub usize);
#[derive(Clone, Copy)]
pub struct NumberId(pub usize);

#[derive(Clone, Copy)]
pub enum Payload {
    Plain,
    Number(NumberId),
    Content(Span),
}

#[derive(Clone, Copy)]
pub struct Token {
    pub kind: Kind,
    pub span: Span,
    pub line: Line,
    pub column: Column,
    pub payload: Payload,
    pub fault: Option<Fault>,
}

impl Token {
    /// Compare the discriminants of the fieldless u8 enum. The parser
    /// does not order kinds or depend on a particular numbering.
    pub(crate) fn is(&self, k: Kind) -> bool {
        self.kind as u8 == k as u8
    }
}

pub struct Tokens {
    pub items: Vec<Token>,
    pub numbers: Vec<Magnitude>,
    pub diagnostics: Notices,
}

/// Exact source adjacency. Neither trivia nor a zero-column CR can intervene.
/// Infallible. Used for unary minus, Grace, collecting and spreading.
pub fn attached(left: &Token, right: &Token) -> bool {
    left.span.end.0 == right.span.start.0
}

pub(crate) fn range(start: usize, end: usize) -> Span {
    Span {
        start: Offset(start),
        end: Offset(end),
    }
}

// All cursor successors are on a bounded source, including lookahead at EOF.
fn after(i: usize) -> usize {
    i.saturating_add(1)
}

fn at(text: &[u16], i: usize) -> Option<u16> {
    #[expect(
        clippy::manual_map,
        reason = "K5: explicit case analysis keeps closures out of the kernel"
    )]
    match text.get(i) {
        Some(&unit) => Some(unit),
        None => None,
    }
}

fn word(word: &[u16]) -> Kind {
    if ascii(word, b"div") {
        return Kind::KeywordDiv;
    }
    if ascii(word, b"mod") {
        return Kind::KeywordMod;
    }
    if ascii(word, b"and") {
        return Kind::KeywordAnd;
    }
    if ascii(word, b"or") {
        return Kind::KeywordOr;
    }
    if ascii(word, b"xor") {
        return Kind::KeywordXor;
    }
    if ascii(word, b"not") {
        return Kind::KeywordNot;
    }
    if ascii(word, b"public") {
        return Kind::KeywordPublic;
    }
    if ascii(word, b"open") {
        return Kind::KeywordOpen;
    }
    if ascii(word, b"true") {
        return Kind::KeywordTrue;
    }
    if ascii(word, b"false") {
        return Kind::KeywordFalse;
    }
    Kind::Identifier
}

fn name_end(text: &[u16], mut end: usize) -> usize {
    while let Some(c) = at(text, end) {
        if !start(c) && !digit(c) {
            break;
        }
        end = after(end);
    }
    end
}

fn digit_at(text: &[u16], i: usize) -> bool {
    match at(text, i) {
        Some(unit) => digit(unit),
        None => false,
    }
}

// Commit through the last digit, not through an unpaired separator run.
fn digits(text: &[u16], begin: usize) -> usize {
    let mut end = after(begin);
    let mut probe = end;
    while let Some(c) = at(text, probe) {
        if digit(c) {
            end = after(probe);
        } else if c != 95 {
            break;
        }
        probe = after(probe);
    }
    end
}

fn number_end(text: &[u16], begin: usize) -> usize {
    let mut end = digits(text, begin);
    if matches!(at(text, end), Some(46)) && digit_at(text, after(end)) {
        end = digits(text, after(end));
    }
    if matches!(at(text, end), Some(101)) {
        let mut exponent = after(end);
        if matches!(at(text, exponent), Some(43 | 45)) {
            exponent = after(exponent);
        }
        if digit_at(text, exponent) {
            return digits(text, exponent);
        }
    }
    end
}

fn magnitude(text: &[u16], begin: usize, end: usize) -> Result<Magnitude, decimal::Refusal> {
    let Some(literal) = text.get(begin..end) else {
        return Err(decimal::Refusal::InvalidDigit);
    };
    decimal::convert(literal)
}

fn number(text: &[u16], token: &mut Token, values: &mut Vec<Magnitude>) {
    let begin = token.span.start.0;
    let end = number_end(text, begin);
    token.kind = Kind::Number;
    token.span.end = Offset(end);
    token.payload = Payload::Number(NumberId(values.len()));
    match magnitude(text, begin, end) {
        Ok(value) => values.push(value),
        Err(error) => {
            token.fault = Some(Fault::Number(error));
            values.push(decimal::zero());
        }
    }
}

fn run(text: &[u16], token: &mut Token, opener: u16) {
    let comment = opener == 35;
    let first = token.span.end.0;
    let mut end = first;
    let mut brace = false;
    let mut terminated = false;
    while let Some(c) = at(text, end) {
        if c == 10 || c == 13 {
            break;
        }
        if !comment && c == opener {
            terminated = true;
            break;
        }
        if c == 123 {
            brace = true;
        }
        end = after(end);
    }
    token.payload = Payload::Content(range(first, end));
    token.span.end = Offset(if terminated { after(end) } else { end });
    if comment {
        token.kind = Kind::Comment;
    } else {
        token.kind = Kind::StringLiteral;
        if opener == 34 {
            token.fault = Some(if brace {
                Fault::UnsupportedInterpolation
            } else {
                Fault::UnsupportedDouble
            });
        } else if !terminated {
            token.fault = Some(Fault::Unterminated);
        }
    }
}

fn pair(c: u16) -> Option<Kind> {
    match c {
        60 => Some(Kind::LessEqual),
        62 => Some(Kind::GreaterEqual),
        61 => Some(Kind::EqualEqual),
        33 => Some(Kind::BangEqual),
        _ => None,
    }
}

fn single(c: u16) -> Kind {
    match c {
        43 => Kind::Plus,
        45 => Kind::Minus,
        42 => Kind::Star,
        47 => Kind::Slash,
        94 => Kind::Caret,
        60 => Kind::LessThan,
        62 => Kind::GreaterThan,
        61 => Kind::Equals,
        40 => Kind::LParen,
        41 => Kind::RParen,
        123 => Kind::LBrace,
        125 => Kind::RBrace,
        91 => Kind::LBracket,
        93 => Kind::RBracket,
        44 => Kind::Comma,
        59 => Kind::Semicolon,
        58 => Kind::Colon,
        46 => Kind::Dot,
        126 => Kind::Tilde,
        _ => Kind::Bad,
    }
}

fn symbol(text: &[u16], token: &mut Token, c: u16) {
    let end = token.span.end.0;
    let following = at(text, end);
    if matches!(following, Some(61))
        && let Some(kind) = pair(c)
    {
        token.kind = kind;
        token.span.end = Offset(after(end));
        return;
    }
    token.kind = single(c);
    if matches!(token.kind, Kind::Bad) {
        token.fault = Some(Fault::Character);
        if matches!(c, 0xd800..=0xdbff) && matches!(following, Some(0xdc00..=0xdfff)) {
            token.span.end = Offset(after(end));
        }
    }
}

fn code(text: &[u16], token: &mut Token, c: u16, values: &mut Vec<Magnitude>) {
    if matches!(c, 35 | 39 | 34) {
        run(text, token, c);
    } else if digit(c) {
        number(text, token, values);
    } else if start(c) {
        let end = name_end(text, token.span.end.0);
        token.span.end = Offset(end);
        if let Some(name) = text.get(token.span.start.0..end) {
            token.kind = word(name);
        }
    } else {
        symbol(text, token, c);
    }
}

pub(crate) fn eof(offset: usize, line: usize, column: usize) -> Token {
    Token {
        kind: Kind::EndOfFile,
        span: range(offset, offset),
        line: Line(line),
        column: Column(column),
        payload: Payload::Plain,
        fault: None,
    }
}

/// Tokenize a complete UTF-16 document. An oversized document has no tokens.
/// The error prefix is capped at the host maximum. Raw units need not form UTF-8.
///
/// # Errors
/// Source errors, including unpaired surrogates in code, go to the sink.
///
/// # Panics
/// None. Source and column increments are bounded by MAX_SOURCE + 1.
pub fn tokenize(text: &[u16], capacity: usize) -> Tokens {
    let limit = if capacity > MAX_NOTICES {
        MAX_NOTICES
    } else {
        capacity
    };
    let mut result = Tokens {
        items: Vec::new(),
        numbers: Vec::new(),
        diagnostics: Notices::new(limit),
    };
    if text.len() > MAX_SOURCE {
        result
            .diagnostics
            .report(Issue::SourceLength(text.len()), Severity::Error, None);
        return result;
    }
    let mut i = 0usize;
    let mut line = 1usize;
    let mut column = 1usize;
    while let Some(c) = at(text, i) {
        if c == 10 {
            i = after(i);
            line = after(line);
            column = 1;
        } else if space(c) {
            i = after(i);
            if c != 13 {
                column = after(column);
            }
        } else {
            let mut token = eof(i, line, column);
            token.span.end = Offset(after(i));
            code(text, &mut token, c, &mut result.numbers);
            if let Some(fault) = token.fault {
                result
                    .diagnostics
                    .report(Issue::Lexical(fault), Severity::Error, Some(token.span));
            }
            column = column.saturating_add(token.span.end.0.saturating_sub(i));
            i = token.span.end.0;
            result.items.push(token);
        }
    }
    result.items.push(eof(i, line, column));
    result
}
