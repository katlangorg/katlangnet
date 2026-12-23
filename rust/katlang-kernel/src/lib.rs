//! Safe sequential computations shared by the engine and the extracted Lean model.
//! See [source syntax](../../SYNTAX.md), the [execution contract](../../FRAGMENT.md)
//! and [one-level binder][binding].
//!
//! [binding]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#collecting-parameters

// Keep propagation an explicit match in the extracted code. The pinned
// backend cannot reconstruct Try's shared residual block inside a loop.
macro_rules! supported {
    ($operation:expr) => {
        match $operation {
            Ok(value) => value,
            Err(error) => return Err(error),
        }
    };
}

pub mod binder;
mod catalog;
pub mod decimal;
pub mod diagnostics;
mod elaboration;
mod evaluation;
mod layout;
mod parser;
pub use parser::parse;
pub mod raw;
mod reader;
mod recovery;
pub use reader::Profile;
pub mod lexer;
pub mod source;
mod syntax;
pub mod unicode;

pub use elaboration::{Diagnostic, Procedure};
pub use evaluation::{Answer, Arity, CallLevel, Event, Item, Report, State, Value};
pub use syntax::Parameter;

/// Parse the full UTF-16 source and evaluate the supported fragment.
///
/// # Errors
/// Unsupported worksheets return an implementation limit. Source
/// diagnostics and evaluation errors are observations in the report.
///
/// # Panics
/// None. Binding and position invariant failures are reported separately.
pub fn run(text: &[u16]) -> Result<Report, source::Limit> {
    let tree = parse(text, lexer::MAX_NOTICES, Profile::Native);
    match supported!(elaboration::elaborate(text, tree)) {
        elaboration::Elaboration::Accepted(program) => evaluation::execute(program),
        elaboration::Elaboration::Refused(issue) => Ok(Report {
            procedure: None,
            state: State::empty(),
            answer: Answer::Malformed(issue),
        }),
    }
}
