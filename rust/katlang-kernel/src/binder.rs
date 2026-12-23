//! Allocate an already formed supply at one [pattern level][patterns].
//! Each child of a structural pattern belongs to a later level. The caller
//! must form explicit spreads before this gate and defer ordinary demands.
//!
//! [patterns]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns

#![warn(clippy::arithmetic_side_effects)]

/// One outer position of a KatLang need pattern.
pub enum PatternKind {
    Normal,
    Collecting,
    Meta,
    Sequence,
    List,
    Unpack,
    Literal,
}

/// Number of cells after opening explicit spreads.
pub struct Supplied(pub usize);

/// A malformed level. The front end owns diagnostics for invalid signatures.
pub enum LayoutError {
    MultipleCollectors,
}

/// Reusable summary of a level with at most one collecting position.
pub struct Layout {
    positions: usize,
    fixed: usize,
    collector: Option<usize>,
}

impl Layout {
    /// Classify a level in a single pass, without inspecting its children.
    ///
    /// # Errors
    /// Returns [`LayoutError::MultipleCollectors`] at the second collector.
    ///
    /// # Panics
    /// None. The fixed count is bounded by the slice length.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "RustBinder.validate bounds the fixed count by the slice length"
    )]
    pub fn new(patterns: &[PatternKind]) -> Result<Self, LayoutError> {
        let mut fixed = 0usize;
        let mut collector = None;
        for pattern in patterns {
            match pattern {
                PatternKind::Collecting => {
                    if collector.is_some() {
                        return Err(LayoutError::MultipleCollectors);
                    }
                    // Every preceding position is fixed.
                    collector = Some(fixed);
                }
                PatternKind::Normal
                | PatternKind::Meta
                | PatternKind::Sequence
                | PatternKind::List
                | PatternKind::Unpack
                | PatternKind::Literal => fixed += 1,
            }
        }
        Ok(Self {
            positions: patterns.len(),
            fixed,
            collector,
        })
    }

    /// The arity payload's expected count, including META positions.
    /// This operation is infallible and cannot panic.
    pub fn minimum(&self) -> usize {
        self.fixed
    }

    /// Test the formed count without demanding any cell. Infallible, no panics.
    // conformance: collecting-parameters/collecting-minimum-arity
    // conformance: spread-and-empty-values/fixed-empty-spread-zero-items
    pub fn accepts(&self, supplied: &Supplied) -> bool {
        match self.collector {
            None => supplied.0 == self.fixed,
            Some(_) => supplied.0 >= self.fixed,
        }
    }
}

/// A family attempt is one pattern match within clause selection.
/// The family's own call-arity check is separate.
pub enum CallContext {
    Ordinary,
    FamilyAttempt,
}

/// Only an accepted level gives access to a plan.
#[must_use]
pub enum Decision {
    Accepted(Plan),
    ArityMismatch { minimum: usize, actual: usize },
    NoMatch,
}

/// Constant-size description of a single accepted supply.
pub struct Plan {
    positions: usize,
    collector: Option<usize>,
    width: usize,
}

impl Layout {
    /// Apply the cardinality gate to one supply. Ordinary rejections carry
    /// both counts. A rejected family attempt leaves the next clause eligible.
    ///
    /// # Panics
    /// None. Only accepted supplies reach the subtraction.
    // conformance: call-by-need/need-wrong-arity-precedes-cell-demand
    // conformance: call-by-need/need-explicit-spread-precedes-arity
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "RustBinder.allocate_eq proves the accepted supply covers all fixed positions"
    )]
    pub fn allocate(&self, supplied: Supplied, context: CallContext) -> Decision {
        if !self.accepts(&supplied) {
            return match context {
                CallContext::Ordinary => Decision::ArityMismatch {
                    minimum: self.fixed,
                    actual: supplied.0,
                },
                CallContext::FamilyAttempt => Decision::NoMatch,
            };
        }
        Decision::Accepted(Plan {
            positions: self.positions,
            collector: self.collector,
            // Subtract the fixed count directly, even for usize::MAX cells.
            width: supplied.0 - self.fixed,
        })
    }
}

/// Validate and allocate one level. Reuse [`Layout`] for repeated invocations.
///
/// # Errors
/// Returns [`LayoutError::MultipleCollectors`] for a malformed level.
/// Arity failures are ordinary [`Decision`]s.
///
/// # Panics
/// None. Both operations accept all slice lengths and supplied counts.
pub fn plan_level(
    patterns: &[PatternKind],
    supplied: Supplied,
    context: CallContext,
) -> Result<Decision, LayoutError> {
    match Layout::new(patterns) {
        Ok(layout) => Ok(layout.allocate(supplied, context)),
        Err(error) => Err(error),
    }
}

/// An index into the original supply or a half-open range of that supply.
pub enum Source {
    Cell(usize),
    Collector { start: usize, end: usize },
}

impl Plan {
    /// Locate a position without inspecting or copying cells. Returns `None`
    /// for a position outside this level. The collecting range may be empty.
    ///
    /// # Panics
    /// None. Each endpoint is bounded by the supplied count.
    // conformance: clause-dispatch/literal-clause-sequence-pattern-collects-between-fixed-positions
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "RustBinder.source_at proves cell and range bounds, RustBinder.outside covers absence"
    )]
    pub fn source(&self, position: usize) -> Option<Source> {
        if position >= self.positions {
            return None;
        }
        if let Some(start) = self.collector {
            if position == start {
                return Some(Source::Collector {
                    start,
                    end: start + self.width,
                });
            }
            if position > start {
                // Remove the collector position before adding its width.
                return Some(Source::Cell((position - 1) + self.width));
            }
        }
        Some(Source::Cell(position))
    }
}
