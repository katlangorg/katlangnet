//! Tokens and exact attachment coordinates. [Physical lines][law] use LF alone.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#lexical-identity-and-physical-lines-q-65

#![warn(clippy::arithmetic_side_effects, clippy::string_slice)]

/// A zero-based UTF-16 offset, including CR. Never a byte index or column.
#[derive(Clone, Copy)]
pub struct Offset(pub usize);

/// A half-open interval of the original text.
#[derive(Clone, Copy)]
pub struct Span {
    pub start: Offset,
    pub end: Offset,
}

pub enum Limit {
    Length,
    Syntax,
    BodyCall,
    Repeated,
    Binding,
    NestedCall,
    Invariant,
}

pub(crate) fn ascii(word: &[u16], spelling: &[u8]) -> bool {
    if word.len() != spelling.len() {
        return false;
    }
    let mut units = word.iter();
    for letter in spelling {
        match units.next() {
            Some(unit) if *unit == *letter as u16 => {}
            Some(_) | None => return false,
        }
    }
    true
}

pub(crate) fn space(unit: u16) -> bool {
    // All White_Space except LF. The lexer handles LF as a line change.
    matches!(unit, 9 | 11..=13 | 32 | 0x85 | 0xa0 | 0x1680 | 0x2000..=0x200a |
        0x2028 | 0x2029 | 0x202f | 0x205f | 0x3000)
}

pub(crate) fn same(text: &[u16], a: &Span, b: &Span) -> bool {
    let Some(left) = text.get(a.start.0..a.end.0) else {
        return false;
    };
    let Some(right) = text.get(b.start.0..b.end.0) else {
        return false;
    };
    left == right
}

pub(crate) fn setting(text: &[u16], name: &Span) -> bool {
    let Some(word) = text.get(name.start.0..name.end.0) else {
        return true;
    };
    ascii(word, b"MinDecimalPlaces") || ascii(word, b"MaxDecimalPlaces")
}

/// Coordinates for a KatLang diagnostic, both one-based.
pub struct Position {
    pub line: usize,
    pub column: usize,
}

/// Locate an offset in the original UTF-16 text.
///
/// # Errors
/// An out-of-bounds offset or coordinate is an implementation failure.
///
/// # Panics
/// None. Bounds and both increments are checked.
pub fn position(text: &[u16], offset: Offset) -> Result<Position, Limit> {
    let Some(prefix) = text.get(0..offset.0) else {
        return Err(Limit::Invariant);
    };
    let mut line = 1usize;
    let mut column = 1usize;
    for &unit in prefix {
        if unit == 10 {
            let Some(next) = line.checked_add(1) else {
                return Err(Limit::Length);
            };
            line = next;
            column = 1;
        } else if unit != 13 {
            let Some(next) = column.checked_add(1) else {
                return Err(Limit::Length);
            };
            column = next;
        }
    }
    Ok(Position { line, column })
}

/// A UTF-8 byte boundary. It cannot be substituted for an Offset.
#[derive(Clone, Copy)]
pub struct Byte(pub usize);

fn width(unit: u16) -> usize {
    if unit < 128 {
        1
    } else if unit < 2048 {
        2
    } else {
        3
    }
}

/// Convert the boundary of a UTF-16 prefix to the byte index used by str.
/// There is no byte boundary inside a pair, after a malformed prefix,
/// or outside the admitted document. Infallible.
pub fn byte_offset(text: &[u16], offset: Offset) -> Option<Byte> {
    if text.len() > crate::lexer::MAX_SOURCE {
        return None;
    }
    #[expect(
        clippy::question_mark,
        reason = "K2: pinned Option has no Try implementation in Aeneas"
    )]
    let Some(prefix) = text.get(0..offset.0) else {
        return None;
    };
    let mut bytes = 0usize;
    let mut high = false;
    for &unit in prefix {
        if high {
            if !matches!(unit, 0xdc00..=0xdfff) {
                return None;
            }
            high = false;
            bytes = bytes.saturating_add(4);
        } else if matches!(unit, 0xd800..=0xdbff) {
            high = true;
        } else if matches!(unit, 0xdc00..=0xdfff) {
            return None;
        } else {
            bytes = bytes.saturating_add(width(unit));
        }
    }
    if high { None } else { Some(Byte(bytes)) }
}
