//! [Bounded diagnostic lists][law]. The parser observes reported errors
//! even when their messages would fall past the retained prefix.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#bounded-diagnostic-lists

#![warn(clippy::arithmetic_side_effects)]

use crate::decimal;
use crate::lexer::Kind;
use crate::raw::{Node, Patterns};
use crate::source::Span;

#[derive(Clone, Copy)]
pub enum Fault {
    Character,
    Unterminated,
    UnsupportedDouble,
    UnsupportedInterpolation,
    Number(decimal::Refusal),
}

#[derive(Clone, Copy)]
pub enum Issue {
    SourceLength(usize),
    Lexical(Fault),
    Syntax(Problem),
}

#[derive(Clone, Copy)]
pub enum Severity {
    Warning,
    Error,
}

#[derive(Clone, Copy)]
pub struct Diagnostic {
    pub issue: Issue,
    pub location: Option<Span>,
    pub severity: Severity,
}

/// Host limits are observable even when the report that stops the
/// front end falls beyond the prefix. Each bit answers a single
/// HasReported query on the entire history, without retaining its text.
#[derive(Clone, Copy)]
pub struct Limits {
    pub source: bool,
    pub nesting: bool,
    pub chain: bool,
    pub structure: bool,
}

impl Limits {
    fn including(self, issue: Issue) -> Self {
        if matches!(issue, Issue::SourceLength(_)) {
            return Self {
                source: true,
                ..self
            };
        }
        if matches!(issue, Issue::Syntax(Problem::Nesting)) {
            return Self {
                nesting: true,
                ..self
            };
        }
        if matches!(issue, Issue::Syntax(Problem::Chain)) {
            return Self {
                chain: true,
                ..self
            };
        }
        if matches!(issue, Issue::Syntax(Problem::Structure)) {
            return Self {
                structure: true,
                ..self
            };
        }
        self
    }
}

/// The marker has no location, and does not occupy a place in the prefix.
pub struct Notices {
    pub prefix: Vec<Diagnostic>,
    pub dropped: Option<Severity>,
    pub errors: usize,
    pub first_error: Option<Diagnostic>,
    pub count: usize,
    pub capacity: usize,
    pub limits: Limits,
}

impl Notices {
    pub(crate) fn new(capacity: usize) -> Self {
        Self {
            prefix: Vec::new(),
            dropped: None,
            errors: 0,
            first_error: None,
            count: 0,
            capacity,
            limits: Limits {
                source: false,
                nesting: false,
                chain: false,
                structure: false,
            },
        }
    }

    pub(crate) fn report(&mut self, issue: Issue, severity: Severity, location: Option<Span>) {
        self.count = self.count.saturating_add(1);
        self.limits = self.limits.including(issue);
        if matches!(severity, Severity::Error) {
            if self.first_error.is_none() {
                self.first_error = Some(Diagnostic {
                    issue,
                    location,
                    severity,
                });
            }
            self.errors = self.errors.saturating_add(1);
        }
        if self.prefix.len() < self.capacity {
            self.prefix.push(Diagnostic {
                issue,
                location,
                severity,
            });
        } else if self.dropped.is_none() || matches!(severity, Severity::Error) {
            self.dropped = Some(severity);
        }
    }

    /// The RUN-04 gate. Includes dropped errors. Infallible.
    pub fn blocked(&self) -> bool {
        self.errors != 0
    }
}

/// Structured payloads for all recoverable and terminal raw syntax findings.
/// Text rendering belongs to the source API. Spans in payloads name the
/// declarations or operands to quote, independently of the blame location.
#[derive(Clone, Copy)]
pub enum Problem {
    Expected(Kind, Kind),
    Unexpected(Kind),
    UnexpectedPattern(Kind),
    StrayCloser(Kind),
    SplitEquals,
    SameLineEquals,
    ReservedBoolean(Kind),
    MissingOperand {
        after: Kind,
        same_line: bool,
    },
    MissingProduct,
    MissingMember,
    DeclarationMember {
        same_line: bool,
    },
    Unseparated,
    UnseparatedPattern,
    Semicolon,
    RetiredColon,
    InitialColon,
    DetachedMinus,
    MisplacedNot,
    CollectInExpression,
    MissingCollectName,
    DetachedCollect(Span),
    RepeatedCollect(Span),
    SpreadInPattern(Span),
    DetachedSpread(Node),
    MisplacedSpread,
    ContinuedSpread,
    MissingNegativeNumber,
    DetachedNegativePattern,
    InvalidGrace,
    DetachedGrace(Span),
    GraceInHead,
    GraceOnCollector,
    GraceOnProperty,
    InvalidMeta,
    FamilyMeta(Span),
    SingletonPattern,
    MultipleCollectors,
    RepeatedCollectorName,
    DirectCollector(Span),
    ReservedLoad,
    DetachedOutput {
        name: Span,
        clause: bool,
    },
    RepeatedOutput {
        name: Span,
        clause: bool,
    },
    MixedMarkers(Span),
    MarkedTarget(Span),
    MarkedModule(Span),
    DeclarationInGroup,
    OpenInGroup,
    MultipleAssignmentCollectors,
    Duplicate(Span),
    DuplicateBranch(Span),
    Visibility(Span),
    BranchArity {
        name: Span,
        reference: usize,
        expected: usize,
        branch: usize,
        actual: usize,
        output: bool,
    },
    Unreachable {
        name: Span,
        parameters: Patterns,
        line: usize,
    },
    AssignmentCount {
        targets: Patterns,
        fixed: usize,
        collects: bool,
        actual: usize,
    },
    MissingOutput,
    DuplicateOpen,
    LateOpen,
    PublicOpen,
    ExpressionOpen,
    MissingOpenTarget,
    MissingOpenItem,
    OpenSemicolon,
    UnseparatedOpen,
    CapturedOpen,
    GraceOpen,
    CallOpen(Span),
    BadOpen(Node),
    Nesting,
    Chain,
    Structure,
}
