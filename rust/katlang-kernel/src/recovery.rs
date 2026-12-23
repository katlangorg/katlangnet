//! [Delimiter ownership][law]. A missing closer never consumes a token
//! claimed by an enclosing production. conformance: owed-closer-recovery-keeps-later-declarations.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#delimiters-grouping-extent-and-unary-spans

#![warn(clippy::arithmetic_side_effects)]

use crate::layout::closer;
use crate::lexer::{Kind, Token};

#[derive(Clone, Copy)]
pub(crate) enum End {
    Paren,
    Bracket,
    Brace,
}

impl End {
    pub(crate) fn kind(self) -> Kind {
        match self {
            Self::Paren => Kind::RParen,
            Self::Bracket => Kind::RBracket,
            Self::Brace => Kind::RBrace,
        }
    }
}

pub(crate) enum Close {
    Here,
    Wrong,
    Leave,
}

pub(crate) struct Owed {
    paren: usize,
    bracket: usize,
    brace: usize,
}

impl Owed {
    pub(crate) fn empty() -> Self {
        Self {
            paren: 0,
            bracket: 0,
            brace: 0,
        }
    }

    pub(crate) fn enter(&mut self, end: End) {
        match end {
            End::Paren => self.paren = self.paren.saturating_add(1),
            End::Bracket => self.bracket = self.bracket.saturating_add(1),
            End::Brace => self.brace = self.brace.saturating_add(1),
        }
    }

    pub(crate) fn exit(&mut self, end: End) {
        match end {
            End::Paren => self.paren = self.paren.saturating_sub(1),
            End::Bracket => self.bracket = self.bracket.saturating_sub(1),
            End::Brace => self.brace = self.brace.saturating_sub(1),
        }
    }

    pub(crate) fn inside(&self) -> bool {
        self.paren != 0 || self.bracket != 0 || self.brace != 0
    }

    pub(crate) fn owns(&self, k: Kind) -> bool {
        #[expect(clippy::wildcard_enum_match_arm, reason = "token lookahead")]
        match k {
            Kind::RParen => self.paren > 0,
            Kind::RBracket => self.bracket > 0,
            Kind::RBrace => self.brace > 0,
            _ => false,
        }
    }

    /// Called after leaving the inner production.
    pub(crate) fn decide(&self, expected: End, current: &Token) -> Close {
        if current.is(expected.kind()) {
            return Close::Here;
        }
        if closer(current.kind) && !self.owns(current.kind) {
            return Close::Wrong;
        }
        Close::Leave
    }
}
