//! The [eval command][cli] writes one completed observation.
//!
//! [cli]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/cli.md#output-and-exit-status

use katlang::{Outcome, Severity, eval};
use std::ffi::OsString;
use std::io::{self, Write};
use std::process::ExitCode;

#[cfg(windows)]
const NEWLINE: &str = "\r\n";
#[cfg(not(windows))]
const NEWLINE: &str = "\n";

fn report(message: &str) -> io::Result<ExitCode> {
    let mut err = io::stderr().lock();
    write!(err, "{message}{NEWLINE}")?;
    err.flush()?;
    Ok(ExitCode::FAILURE)
}

fn source_argument() -> Option<OsString> {
    let mut arguments = std::env::args_os().skip(1);
    if arguments.next()? != "eval" {
        return None;
    }
    let first = arguments.next()?;
    let source = if first == "--" {
        arguments.next()?
    } else if first.as_encoded_bytes().starts_with(b"--") {
        return None;
    } else {
        first
    };
    arguments.next().is_none().then_some(source)
}

fn command() -> io::Result<ExitCode> {
    let Some(source) = source_argument() else {
        return report("Usage: katlang eval [--] <source>");
    };
    let Some(source) = source.to_str() else {
        return report("katlang: the source argument is not valid Unicode");
    };
    match eval(source).outcome {
        Outcome::Success { value, emitted: _ } => {
            let rendered = value.to_string();
            let mut out = io::stdout().lock();
            write!(out, "{rendered}{NEWLINE}")?;
            out.flush()?;
            Ok(ExitCode::SUCCESS)
        }
        Outcome::ParseError(error) => {
            let at = error.span.start;
            report(&format!("[{}:{}] {}", at.line, at.column, error.message))
        }
        Outcome::SyntaxErrors(notices) => {
            let mut err = io::stderr().lock();
            for notice in notices.iter().filter(|n| n.severity == Severity::Error) {
                write!(err, "{}{NEWLINE}", notice.terminal_message())?;
            }
            err.flush()?;
            Ok(ExitCode::FAILURE)
        }
        Outcome::EvalError(error) => {
            let at = error.span.start;
            report(&format!("[{}:{}] {}", at.line, at.column, error.message))
        }
        Outcome::Unsupported { reason } => {
            report(&format!("katlang: implementation limit: {reason}"))
        }
        Outcome::AdmissionError(error) => report(&error.terminal_message()),
        Outcome::InternalFailure => report("katlang: internal binding or position failure"),
    }
}

fn main() -> ExitCode {
    match command() {
        Ok(status) => status,
        Err(_) => ExitCode::FAILURE,
    }
}
