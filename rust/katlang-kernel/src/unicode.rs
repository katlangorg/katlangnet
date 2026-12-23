//! [SYN-01](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/constitution/constitution.md#law-syn-01).
//! The classifier takes a single code unit, including an isolated surrogate.

#![warn(clippy::arithmetic_side_effects)]

mod data;

// An upper bound search. An odd insertion point is inside a range.
// Both endpoints are bounded by the table length, at most 2^16.
fn member(unit: u16, boundaries: &[u16]) -> bool {
    let mut lo = 0usize;
    let mut hi = boundaries.len();
    while lo < hi {
        let middle = lo.saturating_add(hi.saturating_sub(lo) / 2);
        let Some(&cut) = boundaries.get(middle) else {
            return false;
        };
        if unit < cut {
            hi = middle;
        } else {
            lo = middle.saturating_add(1);
        }
    }
    lo % 2 == 1
}

/// True for the five letter categories or underscore. Infallible.
pub fn start(unit: u16) -> bool {
    if unit < 128 {
        unit == 95 || matches!(unit, 65..=90 | 97..=122)
    } else {
        member(unit, data::LETTERS)
    }
}

/// Decimal digit (Nd). Infallible. Conversion separately requires ASCII.
pub fn digit(unit: u16) -> bool {
    if unit < 128 {
        matches!(unit, 48..=57)
    } else {
        member(unit, data::DIGITS)
    }
}
