//! Parse, elaborate and admit KatLang source, then evaluate the supported [single output row][law].
//!
//! ```
//! use katlang::{eval, Outcome, View};
//!
//! let run = eval("Id(a) = a\nId(true)");
//! let Outcome::Success { value, emitted } = run.outcome else { panic!("expected success") };
//! assert_eq!(emitted, 1);
//! assert_eq!(value.view(), View::Boolean(true));
//! ```
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#output-bundles-capture-and-algorithm-identity

#![warn(clippy::missing_errors_doc, clippy::missing_panics_doc)]

// Compile and run the complete public example in the workspace guide.
#[cfg(doctest)]
#[doc = include_str!("../../README.md")]
mod readme {}

#[cfg(doctest)]
#[doc = include_str!("../../ELABORATION.md")]
mod elaboration_guide {}

mod diagnostic;
mod format_chars;
mod frontend;
pub mod host;
pub mod modules;
mod semantic;
mod value;

pub use frontend::{ModuleOrigin, Notice, Phase, Severity};

pub use diagnostic::{
    CallFrame, Diagnostic, DiagnosticCode, ErrorCode, EvalError, Failure, Position, Span,
};
use katlang_kernel::{self as kernel, source::Limit};
pub use value::{Value, View};

/// A passive observation of a zero-supply property entry.
#[derive(Debug, PartialEq, Eq)]
pub struct Publication {
    pub name: String,
    pub value: Value,
}

/// Exactly one terminal outcome. A clean worksheet can exceed the current
/// execution fragment. This limit carries no KatLang error code.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Success {
        value: Value,
        emitted: usize,
    },
    /// Original compact representation for one of the two M2 diagnostics.
    ParseError(Diagnostic),
    /// Other front-end failures retain syntax and later reports in order, including warnings
    /// and a final omission marker if the diagnostic budget was exceeded.
    SyntaxErrors(Vec<Notice>),
    EvalError(Failure),
    /// Program admission failed before any output row ran.
    AdmissionError(host::SourceRefusal),
    Unsupported {
        reason: &'static str,
    },
    InternalFailure,
}

/// Completed run. A publication can survive a later evaluation failure.
#[derive(Debug, PartialEq, Eq)]
pub struct Observation {
    pub outcome: Outcome,
    pub publication: Option<Publication>,
    /// A clean front end may still warn, even if admission refuses the
    /// program or its execution is unsupported.
    pub warnings: Vec<Notice>,
}

fn limit(error: Limit) -> Outcome {
    let reason = match error {
        Limit::Length => "execution currently supports at most 4096 UTF-16 code units",
        Limit::Syntax => "elaboration or execution outside the single-row fragment",
        Limit::BodyCall => "calls in the declaration body are not supported yet",
        Limit::Repeated => "repeated parameter names need the inspecting binder",
        Limit::Binding => "a binding or setting is outside the closed worksheet",
        Limit::NestedCall => "nested calls must have an empty argument list",
        Limit::Invariant => return Outcome::InternalFailure,
    };
    Outcome::Unsupported { reason }
}

fn observe(source: &str, text: &[u16]) -> Result<Observation, Limit> {
    let kernel::Delivery {
        mut input,
        execution,
    } = kernel::run(text);
    frontend::complete_length(source, &mut input.document);
    let Some(result) = execution else {
        let mut warnings = Vec::new();
        let outcome = if let Some(verdict) = input.admission
            && let Some(error) = host::refusal(&input.program, verdict)
        {
            warnings = semantic::notices(&input, text)?;
            Outcome::AdmissionError(host::SourceRefusal::new(error, text)?)
        } else if input.reports.errors == 0 {
            Outcome::InternalFailure
        } else if input.reports.prefix.is_empty()
            && input.reports.errors == input.reports.syntax_errors
        {
            diagnostic::rejection(source, text, kernel::refusal(input.document))?
        } else {
            Outcome::SyntaxErrors(semantic::notices(&input, text)?)
        };
        return Ok(Observation {
            outcome,
            publication: None,
            warnings,
        });
    };
    let warnings = semantic::notices(&input, text)?;
    let kernel::Report {
        procedure,
        state,
        answer,
    } = match result {
        Ok(report) => report,
        Err(error) => {
            return Ok(Observation {
                outcome: limit(error),
                publication: None,
                warnings,
            });
        }
    };
    let publication = match state.publication {
        None => None,
        Some(item) => {
            let Some(ref head) = procedure else {
                return Err(Limit::Invariant);
            };
            Some(Publication {
                name: diagnostic::name(text, head.name)?,
                value: Value::item(item),
            })
        }
    };
    let outcome = match answer {
        kernel::Answer::Malformed(issue) => diagnostic::rejection(source, text, issue)?,
        kernel::Answer::ArityMismatch(arity) => {
            let Some(ref head) = procedure else {
                return Err(Limit::Invariant);
            };
            Outcome::EvalError(diagnostic::failure(text, head, arity)?)
        }
        kernel::Answer::Value { value, emitted } => Outcome::Success {
            value: Value::completed(value),
            emitted,
        },
    };
    Ok(Observation {
        outcome,
        publication,
        warnings,
    })
}

/// Evaluate one worksheet with fresh bindings, need cells and publication state.
/// All outcomes, including implementation limits, are returned as data.
///
/// # Panics
/// None. Buffer at most one unit beyond the source limit. Count a rejected
/// source in full to report its length. Never run a recovered tree.
pub fn eval(source: &str) -> Observation {
    let units = frontend::units(source);
    match observe(source, &units) {
        Ok(run) => run,
        Err(error) => Observation {
            outcome: limit(error),
            publication: None,
            warnings: Vec::new(),
        },
    }
}
