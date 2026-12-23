//! [Q-56 and literal patterns][law]. Only unsigned finite Decimal128 inputs.
//! The lexer retains the original UTF-16 range and supplies the selected text.
//! The pattern owns a minus sign, including on zero. No floating-point detour.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#numerics

#![warn(clippy::arithmetic_side_effects)]

const BIAS: usize = 6176;
const MAX_QUANTUM: usize = 12287;
const PRECISION: usize = 34;
const CARRY: u128 = 10_000_000_000_000_000_000_000_000_000_000_000;

/// The finite Decimal128 coefficient and biased quantum. The value is
/// coefficient × 10^(quantum - 6176). Trailing zeros are significant here.
#[derive(Clone, Copy)]
pub struct Magnitude {
    pub coefficient: u128,
    pub quantum: usize,
}

#[derive(Clone, Copy)]
pub enum Refusal {
    InvalidDigit,
    Overflow,
    Underflow,
}

pub(crate) fn zero() -> Magnitude {
    Magnitude {
        coefficient: 0,
        quantum: BIAS,
    }
}

struct Dimensions {
    significant: usize,
    positive: usize,
    negative: usize,
}

// After 2^22 an exponent dominates even the longest permitted significand.
// Still examine the whole run for non-ASCII digits.
fn exponent_step(acc: usize, digit: u16) -> usize {
    if acc >= 4_194_304 {
        return acc;
    }
    let Some(times_ten) = acc.checked_mul(10) else {
        return 4_194_304;
    };
    let value = times_ten.saturating_add(usize::from(digit));
    if value > 4_194_304 { 4_194_304 } else { value }
}

struct Scan {
    significant: usize,
    places: usize,
    fraction: bool,
    exponent: bool,
    negative: bool,
    power: usize,
}

fn measure_unit(mut state: Scan, unit: u16) -> Option<Scan> {
    match unit {
        95 | 43 => {}
        46 => state.fraction = true,
        101 => state.exponent = true,
        45 => state.negative = true,
        48..=57 => {
            if state.exponent {
                state.power = exponent_step(state.power, unit.saturating_sub(48));
            } else {
                if state.fraction {
                    state.places = state.places.saturating_add(1);
                }
                if unit != 48 || state.significant > 0 {
                    state.significant = state.significant.saturating_add(1);
                }
            }
        }
        _ => return None,
    }
    Some(state)
}

fn measure(text: &[u16]) -> Option<Dimensions> {
    let mut state = Scan {
        significant: 0,
        places: 0,
        fraction: false,
        exponent: false,
        negative: false,
        power: 0,
    };
    for &unit in text {
        #[expect(
            clippy::question_mark,
            reason = "K2: pinned Option has no Try implementation in Aeneas"
        )]
        let Some(next) = measure_unit(state, unit) else {
            return None;
        };
        state = next;
    }
    if state.negative {
        Some(Dimensions {
            significant: state.significant,
            positive: BIAS,
            negative: state.places.saturating_add(state.power),
        })
    } else {
        Some(Dimensions {
            significant: state.significant,
            positive: BIAS.saturating_add(state.power),
            negative: state.places,
        })
    }
}

struct Round {
    coefficient: u128,
    seen: usize,
    guard: u16,
    sticky: bool,
}

fn keep_unit(state: Round, unit: u16, keep: usize) -> Option<Round> {
    if !matches!(unit, 48..=57) || (unit == 48 && state.seen == 0) {
        return Some(state);
    }
    keep_digit(state, unit.saturating_sub(48), keep)
}

fn keep_digit(mut state: Round, digit: u16, keep: usize) -> Option<Round> {
    if state.seen < keep {
        #[expect(
            clippy::question_mark,
            reason = "K2: pinned Option has no Try implementation in Aeneas"
        )]
        let Some(product) = state.coefficient.checked_mul(10) else {
            return None;
        };
        #[expect(
            clippy::question_mark,
            reason = "K2: pinned Option has no Try implementation in Aeneas"
        )]
        let Some(sum) = product.checked_add(u128::from(digit)) else {
            return None;
        };
        state.coefficient = sum;
    } else if state.seen == keep {
        state.guard = digit;
    } else if digit != 0 {
        state.sticky = true;
    }
    state.seen = state.seen.saturating_add(1);
    Some(state)
}

/// A single guard digit and a sticky bit round once, even at gradual underflow.
fn rounded(text: &[u16], keep: usize) -> Option<u128> {
    let mut state = Round {
        coefficient: 0,
        seen: 0,
        guard: 0,
        sticky: false,
    };
    for &unit in text {
        if unit == 101 {
            break;
        }
        #[expect(
            clippy::question_mark,
            reason = "K2: pinned Option has no Try implementation in Aeneas"
        )]
        let Some(next) = keep_unit(state, unit, keep) else {
            return None;
        };
        state = next;
    }
    finish_rounding(state)
}

fn finish_rounding(state: Round) -> Option<u128> {
    if state.guard > 5 || (state.guard == 5 && (state.sticky || state.coefficient % 2 == 1)) {
        state.coefficient.checked_add(1)
    } else {
        Some(state.coefficient)
    }
}

fn finite(mut coefficient: u128, mut quantum: usize) -> Result<Magnitude, Refusal> {
    if coefficient == 0 {
        return Err(Refusal::Underflow);
    }
    if coefficient == CARRY {
        coefficient /= 10;
        quantum = quantum.saturating_add(1);
    }
    // Clamp a large exponent only if the coefficient has room.
    while quantum > MAX_QUANTUM {
        if coefficient >= CARRY / 10 {
            return Err(Refusal::Overflow);
        }
        let Some(next) = coefficient.checked_mul(10) else {
            return Err(Refusal::Overflow);
        };
        coefficient = next;
        quantum = quantum.saturating_sub(1);
    }
    Ok(Magnitude {
        coefficient,
        quantum,
    })
}

pub(crate) fn convert(text: &[u16]) -> Result<Magnitude, Refusal> {
    let Some(size) = measure(text) else {
        return Err(Refusal::InvalidDigit);
    };
    if size.significant == 0 {
        let q = size.positive.saturating_sub(size.negative);
        return Ok(Magnitude {
            coefficient: 0,
            quantum: if q > MAX_QUANTUM { MAX_QUANTUM } else { q },
        });
    }
    let precision = size.significant.saturating_sub(PRECISION);
    let scale = size.negative.saturating_sub(size.positive);
    let discard = if precision > scale { precision } else { scale };
    if discard > size.significant {
        return Err(Refusal::Underflow);
    }
    let quantum = size
        .positive
        .saturating_add(discard)
        .saturating_sub(size.negative);
    let Some(coefficient) = rounded(text, size.significant.saturating_sub(discard)) else {
        return Err(Refusal::Overflow);
    };
    finite(coefficient, quantum)
}

// Pattern comparison is numerical. Do not feed this form back into the tree.
pub(crate) fn reduced(mut value: Magnitude) -> Magnitude {
    if value.coefficient == 0 {
        return zero();
    }
    while value.coefficient.is_multiple_of(10) {
        value.coefficient /= 10;
        value.quantum = value.quantum.saturating_add(1);
    }
    value
}

/// Value equality of two unsigned literal magnitudes. Infallible.
pub fn equal(left: Magnitude, right: Magnitude) -> bool {
    let a = reduced(left);
    let b = reduced(right);
    a.coefficient == b.coefficient && a.quantum == b.quantum
}
