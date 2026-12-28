//! [Source diagnostics][law] for the public entry and the raw-stage tests.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#explicit-value-type-source-locations

#![warn(clippy::arithmetic_side_effects)]

use crate::{DiagnosticCode, Position, Span};
use katlang_kernel::{
    diagnostics::{self, Issue},
    lexer::MAX_SOURCE,
    raw::Document,
    source::{self, Limit},
};

pub(crate) mod message;

#[cfg(test)]
#[path = "../tests/raw/observer.rs"]
mod raw_tests;
pub(crate) mod render;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Input,
    Lexer,
    Parser,
    Analysis,
    Loading,
    Detection,
    Selection,
    Rewrite,
    Validation,
    Exposure,
    Admission,
    Retention,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Warning,
    Error,
}

pub(crate) fn severity(value: diagnostics::Severity) -> Severity {
    match value {
        diagnostics::Severity::Warning => Severity::Warning,
        diagnostics::Severity::Error => Severity::Error,
    }
}

/// A module report retains separate coordinates only when the
/// module parser supplied them. The primary span still belongs to
/// the document which imported the unit.
#[derive(Debug, PartialEq, Eq)]
pub struct ModuleOrigin {
    pub url: String,
    pub span: Option<Span>,
    pub message: Option<String>,
}

/// A retained report. An unlocated limit is distinct from an empty EOF span.
#[derive(Debug, PartialEq, Eq)]
pub struct Notice {
    pub phase: Phase,
    pub severity: Severity,
    pub code: DiagnosticCode,
    pub span: Option<Span>,
    pub message: String,
    pub module: Option<ModuleOrigin>,
}

/// Cap temporary storage while still reporting the exact rejected length.
pub(crate) fn units(source: &str) -> Vec<u16> {
    source
        .encode_utf16()
        .take(MAX_SOURCE.saturating_add(1))
        .collect()
}

pub(crate) fn complete_length(source: &str, document: &mut Document) {
    if let Some(first) = document.diagnostics.prefix.first_mut()
        && let Issue::SourceLength(n) = &mut first.issue
    {
        *n = source.encode_utf16().count();
    }
}

/// Every raw diagnostic endpoint is a boundary of a token. Tokens contain
/// neither CR nor LF, so a token end advances by its UTF-16 width.
fn locate(doc: &Document, offset: source::Offset) -> Result<Position, Limit> {
    let at = doc.tokens.partition_point(|t| t.span.end.0 < offset.0);
    let Some(t) = doc.tokens.get(at) else {
        return Err(Limit::Invariant);
    };
    if t.span.start.0 > offset.0 {
        return Err(Limit::Invariant);
    }
    let width = offset
        .0
        .checked_sub(t.span.start.0)
        .ok_or(Limit::Invariant)?;
    let column = t.column.0.checked_add(width).ok_or(Limit::Invariant)?;
    Ok(Position {
        offset: offset.0,
        line: t.line.0,
        column,
    })
}

pub(crate) fn retained(mut message: String) -> String {
    const LIMIT: usize = 4096;
    if message.len() > LIMIT {
        let mut used = 0usize;
        for (index, c) in message.char_indices() {
            used = used.saturating_add(c.len_utf16());
            if used > LIMIT {
                message.truncate(index);
                message.push('…');
                break;
            }
        }
    }
    message
}

enum Message {
    Text(String),
    Units(Vec<u16>),
}

pub(crate) fn present(text: &[u16], doc: &Document) -> Result<Vec<Notice>, Limit> {
    reports(text, doc, |phase, severity, code, span, message| {
        let message = match message {
            Message::Text(s) => s,
            Message::Units(units) => {
                String::from_utf16(&units).map_err(|_invalid_utf16| Limit::Invariant)?
            }
        };
        Ok(Notice {
            phase,
            severity,
            code,
            span,
            message,
            module: None,
        })
    })
}

fn one(
    text: &[u16],
    doc: &Document,
    d: &diagnostics::Diagnostic,
) -> Result<(Phase, DiagnosticCode, Option<Span>, Message), Limit> {
    let span = match d.location {
        Some(s) => Some(Span {
            start: locate(doc, s.start)?,
            end: locate(doc, s.end)?,
        }),
        None => None,
    };
    let (phase, code, message) = match d.issue {
        Issue::SourceLength(n) => (
            Phase::Input,
            DiagnosticCode::SourceLengthExceeded,
            Message::Text(format!(
                "Source length {n} UTF-16 code units exceeds the maximum of {MAX_SOURCE} UTF-16 code units."
            )),
        ),
        Issue::Lexical(fault) => {
            let (code, message) =
                message::lexical(text, fault, d.location.ok_or(Limit::Invariant)?)?;
            (Phase::Lexer, code, Message::Text(message))
        }
        Issue::Syntax(problem) => {
            let (code, message) = message::syntax(text, doc, problem)?;
            (Phase::Parser, code, message)
        }
    };
    let capped = match message {
        Message::Text(s) => Message::Text(retained(s)),
        // Detached-spread suggestions have a 512-unit operand and fixed framing.
        Message::Units(units) => Message::Units(units),
    };

    Ok((phase, code, span, capped))
}

pub(crate) fn original(
    text: &[u16],
    doc: &Document,
    d: &diagnostics::Diagnostic,
) -> Result<Notice, Limit> {
    let (phase, code, span, content) = one(text, doc, d)?;
    let message = match content {
        Message::Text(s) => s,
        Message::Units(units) => String::from_utf16(&units).or(Err(Limit::Invariant))?,
    };
    Ok(Notice {
        phase,
        severity: severity(d.severity),
        code,
        span,
        message,
        module: None,
    })
}

fn reports<T>(
    text: &[u16],
    doc: &Document,
    mut emit: impl FnMut(Phase, Severity, DiagnosticCode, Option<Span>, Message) -> Result<T, Limit>,
) -> Result<Vec<T>, Limit> {
    let mut result = Vec::new();
    for d in &doc.diagnostics.prefix {
        let (phase, code, span, capped) = one(text, doc, d)?;
        result.push(emit(phase, severity(d.severity), code, span, capped)?);
    }
    if let Some(dropped) = doc.diagnostics.dropped {
        let limit = doc.diagnostics.capacity;
        let plural = if limit == 1 { "" } else { "s" };
        let message = format!(
            "Diagnostic limit of {limit} diagnostic{plural} reached: later diagnostics were omitted."
        );
        result.push(emit(
            Phase::Retention,
            severity(dropped),
            DiagnosticCode::DiagnosticCountExceeded,
            None,
            Message::Text(message),
        )?);
    }
    Ok(result)
}

/// Emit one line without interpreting controls or format characters.
impl Notice {
    pub fn terminal_message(&self) -> String {
        terminal(self.span, &self.message)
    }
}

pub(crate) fn terminal(span: Option<Span>, message: &str) -> String {
    let mut line = match span {
        Some(s) => format!("[{}:{}] ", s.start.line, s.start.column),
        None => String::new(),
    };
    for ch in message.chars() {
        if ch.is_control()
            || matches!(ch, '\u{2028}' | '\u{2029}')
            || crate::format_chars::FORMAT.partition_point(|x| *x <= u32::from(ch)) % 2 == 1
        {
            for unit in ch.encode_utf16(&mut [0; 2]) {
                line.push_str(&format!("\\u{unit:04X}"));
            }
        } else {
            line.push(ch);
        }
    }
    line
}
