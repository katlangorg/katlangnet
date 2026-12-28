//! [Diagnostic coordinates][law] and structured ordinary arity failures.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#explicit-value-type-source-locations

use katlang_kernel::{
    self as kernel,
    source::{self, Limit},
};

/// One-based line and UTF-16 column alongside the zero-based UTF-16 offset.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Position {
    pub offset: usize,
    pub line: usize,
    pub column: usize,
}

/// Half-open range in the worksheet.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Span {
    pub start: Position,
    pub end: Position,
}

/// Front-end codes retain the reference DiagnosticCode discriminants.
#[non_exhaustive]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum DiagnosticCode {
    UnexpectedCharacter = 1,
    UnterminatedStringLiteral = 2,
    NumberLiteralTooLarge = 3,
    UnexpectedToken = 4,
    UnsupportedSemicolon = 5,
    NestingTooDeep = 6,
    ExpressionChainTooDeep = 7,
    DuplicateProperty = 8,
    DeclarationInParentheses = 9,
    InvalidOpenDeclaration = 10,
    InvalidOpenTargetList = 11,
    BadOpenForm = 12,
    DuplicateBranchPattern = 13,
    BranchArityMismatch = 14,
    BranchOutputArityMismatch = 15,
    ClauseVisibilityMismatch = 16,
    InvalidGraceMarker = 17,
    InvalidCollectMarker = 18,
    InvalidCollectingBinding = 19,
    MisplacedSpread = 20,
    ExplicitParametersRequireOutput = 22,
    AstDepthLimitExceeded = 24,
    SourceLengthExceeded = 26,
    AstCycleDetected = 25,
    UndeclaredIdentifier = 23,
    AggregateSourceLengthExceeded = 27,
    ModuleImportDepthExceeded = 28,
    ModuleCountExceeded = 29,
    ModuleNestingTooDeep = 30,
    ModuleElaborationStackExhausted = 31,
    InvalidLoadDirective = 32,
    InvalidLoadUrl = 33,
    LoadCycle = 34,
    LoadFetchFailed = 35,
    InvalidLoadedSource = 36,
    LoadElaborationUnavailable = 37,
    ParameterPropertyCollision = 39,
    OpenTargetIsParameter = 42,
    IllegalInOpen = 44,
    UnresolvedOpenTarget = 45,
    UnforwardableParameter = 49,
    UnliftableClauseFamily = 50,
    UnforwardableCallable = 51,
    AmbiguousOpen = 52,
    UnboundLoadReference = 62,
    OutputSpreadReferenceNeedsCall = 69,
    LocalOnlyProperty = 73,
    InvalidSpreadMarker = 40,
    UnseparatedSameLineItem = 41,
    InvalidNumberLiteral = 43,
    DiagnosticCountExceeded = 46,
    SingletonSequencePattern = 48,
    RetiredColonSelection = 58,
    InvalidMetaParameter = 59,
    SelfDependentInferredParameters = 60,
    StaticStructureLimitExceeded = 61,
    UnsupportedDoubleQuotedString = 63,
    DetachedOutputSpreadMarker = 64,
    RepeatedOutputSpreadMarker = 65,
    OutputSpreadMarkerOnAlias = 66,
    MixedOutputSpreadMarkers = 67,
    OutputSpreadMarkerOnDeconstructionTarget = 68,
    DeferredBranchForwardsEnclosingParameter = 70,
    UnreachableClauseAfterCatchAll = 71,
    ReservedLoadBinding = 72,
    DeconstructionCountMismatch = 74,
}

/// Public run codes retain the reference KatLangErrorCode discriminants.
#[non_exhaustive]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ErrorCode {
    ArityMismatch = 10,
    UnexpectedToken = 36,
    InvalidCollectingBinding = 46,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: DiagnosticCode,
    pub error_code: ErrorCode,
    pub span: Span,
    pub message: &'static str,
}

/// Innermost error, before any call contexts have been added.
#[derive(Debug, PartialEq, Eq)]
pub enum EvalError {
    ArityMismatch {
        expected: usize,
        actual: usize,
    },
    // Why: match the reference EvalError variant name so hosts can compare
    // the callee and minimum for a signature with a collecting parameter.
    VariadicArityMismatch {
        /// Bounded diagnostic spelling, as in the call context.
        callee: String,
        minimum: usize,
        actual: usize,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct CallFrame {
    /// The rendered callee. This string is never used for lookup.
    pub callee: String,
    pub span: Span,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Failure {
    pub code: ErrorCode,
    pub inner: EvalError,
    pub span: Span,
    pub contexts: Vec<CallFrame>,
    pub message: String,
}

pub(crate) fn name(text: &[u16], id: source::Span) -> Result<String, Limit> {
    let Some(units) = text.get(id.start.0..id.end.0) else {
        return Err(Limit::Invariant);
    };
    match String::from_utf16(units) {
        Ok(spelling) => Ok(spelling),
        Err(_) => Err(Limit::Invariant),
    }
}

fn locate(text: &[u16], offset: source::Offset) -> Result<Position, Limit> {
    let point = source::position(text, offset)?;
    Ok(Position {
        offset: offset.0,
        line: point.line,
        column: point.column,
    })
}

pub(crate) fn span(text: &[u16], range: source::Span) -> Result<Span, Limit> {
    Ok(Span {
        start: locate(text, range.start)?,
        end: locate(text, range.end)?,
    })
}

pub(crate) fn rejection(
    source: &str,
    text: &[u16],
    issue: kernel::Diagnostic,
) -> Result<crate::Outcome, Limit> {
    Ok(crate::Outcome::ParseError(match issue {
        kernel::Diagnostic::Source(mut doc) => {
            crate::frontend::complete_length(source, &mut doc);
            return Ok(crate::Outcome::SyntaxErrors(crate::frontend::present(
                text, &doc,
            )?));
        }
        kernel::Diagnostic::UnexpectedToken(site) => Diagnostic {
            code: DiagnosticCode::UnexpectedToken,
            error_code: ErrorCode::UnexpectedToken,
            span: span(text, site)?,
            message: "Unexpected ')'.",
        },
        kernel::Diagnostic::InvalidCollectingBinding(site) => Diagnostic {
            code: DiagnosticCode::InvalidCollectingBinding,
            error_code: ErrorCode::InvalidCollectingBinding,
            span: span(text, site)?,
            message: "Only one collecting binding is allowed per pattern level.",
        },
    }))
}

fn signature(text: &[u16], callee: &str, procedure: &kernel::Procedure) -> Result<String, Limit> {
    let mut buffer = callee.to_owned();
    if !procedure.parameters.is_empty() {
        buffer.push('(');
        for (i, parameter) in procedure.parameters.iter().enumerate() {
            if i != 0 {
                buffer.push_str(", ");
            }
            if parameter.collecting {
                buffer.push('*');
            }
            buffer.push_str(&name(text, parameter.name)?);
        }
        buffer.push(')');
    }
    Ok(buffer)
}

fn count(number: usize, noun: &str) -> String {
    let plural = if number == 1 { "" } else { "s" };
    format!("{number} {noun}{plural}")
}

pub(crate) fn failure(
    text: &[u16],
    procedure: &kernel::Procedure,
    arity: kernel::Arity,
) -> Result<Failure, Limit> {
    let kernel::Arity {
        minimum,
        actual,
        site,
        level,
    } = arity;
    let callee = crate::frontend::render::bound(text, procedure.name)?;
    let display = signature(text, &callee, procedure)?;
    let span = span(text, site)?;
    let frames = match level {
        kernel::CallLevel::Root => 1,
        kernel::CallLevel::Nested => 2,
    };
    let mut contexts = Vec::new();
    let mut message = String::new();
    for index in 0..frames {
        contexts.push(CallFrame {
            callee: callee.clone(),
            span,
        });
        // The fixed-arity formatter already names the innermost call.
        if index != 0 || procedure.collecting {
            message.push_str(&format!("while evaluating call to {callee}: "));
        }
    }
    let inner = if procedure.collecting {
        message.push_str(&format!(
            "Callable `{display}` expects at least {}, but received {}.",
            count(minimum, "item"),
            count(actual, "item")
        ));
        EvalError::VariadicArityMismatch {
            callee,
            minimum,
            actual,
        }
    } else {
        message.push_str(&format!(
            "Callable `{display}` expects {}, but was called with {}.",
            count(minimum, "argument"),
            count(actual, "argument")
        ));
        EvalError::ArityMismatch {
            expected: minimum,
            actual,
        }
    };
    Ok(Failure {
        code: ErrorCode::ArityMismatch,
        inner,
        span,
        contexts,
        message,
    })
}
