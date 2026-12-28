//! Structured observations for [cases and neutral probes][spec].
//!
//! [spec]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/conformance/README.md#running-the-cases

use super::corpus::{optional, text};
use katlang::{ErrorCode, EvalError, Observation, Outcome};
use serde_json::{Value as Json, json};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Grade {
    Passed,
    Failed,
    Unsupported,
    Unexecuted,
}

impl Grade {
    pub fn label(self) -> &'static str {
        match self {
            Self::Passed => "passed",
            Self::Failed => "failed",
            Self::Unsupported => "unsupported",
            Self::Unexecuted => "unexecuted",
        }
    }

    fn compared(matches: bool) -> Self {
        if matches { Self::Passed } else { Self::Failed }
    }
}

pub(super) struct Check {
    pub status: Grade,
    pub actual: Json,
    pub displays: Vec<Grade>,
    pub cache: Option<Grade>,
}

// The public error for a collecting parameter includes the callee.
// The canonical innermost arity payload contains only the two counts.
fn error(inner: &EvalError) -> (&'static str, Json) {
    let (minimum, supplied) = match inner {
        EvalError::ArityMismatch { expected, actual } => (expected, actual),
        EvalError::VariadicArityMismatch {
            callee: _,
            minimum,
            actual,
        } => (minimum, actual),
    };
    (
        "arity",
        json!({"kind":"arity","names":[],"counts":[minimum,supplied]}),
    )
}

// Separate the immutable observations from their grades. The strict gate
// checks the exported observations against the current programs and their
// current expectations without executing a second suite.
fn observe(expect: &Json, run: &Observation) -> Json {
    let mut actual = match &run.outcome {
        Outcome::Unsupported { reason } => return json!({"kind":"limit","reason":reason}),
        Outcome::AdmissionError(found) => {
            let failure = &found.refusal;
            return json!({"kind":"admission","reason":format!("{:?}",failure.reason),"message":failure.message});
        }
        Outcome::InternalFailure => return json!({"kind":"internal"}),
        Outcome::Success { value, emitted } => {
            // No admitted value contains a number. The requested decimal
            // settings are inert. Render each entry on the same completion.
            let display: Vec<_> = optional(expect, "displayChecks")
                .iter()
                .map(|_| value.to_string())
                .collect();
            json!({"kind":"value","raw":value.raw(),"emitted":emitted,"display":display})
        }
        Outcome::ParseError(issue) => json!({
            "kind":"parse","diagnostics":[{
                "severity":"Error","code":format!("{:?}", issue.code),"message":issue.message,
                "phase":"Parser"
            }]
        }),
        Outcome::SyntaxErrors(notices) => {
            let diagnostics: Vec<_> = notices.iter().map(|d|json!({
                "severity":format!("{:?}",d.severity),"code":format!("{:?}",d.code),"message":d.message,
                "phase":format!("{:?}",d.phase)
            })).collect();
            json!({"kind":"parse","diagnostics":diagnostics})
        }
        Outcome::EvalError(failure) => {
            let (category, payload) = error(&failure.inner);
            json!({
                "kind":"error","category":category,"payload":payload,
                "code":format!("{:?}", failure.code)
            })
        }
    };
    // A one-declaration worksheet can publish at most one entry. A null
    // observation means zero publications, including on an error path.
    actual["published"] = json!(run.publication.as_ref().map(|p| &p.name));
    actual
}

fn primary(expect: &Json, probe: bool, actual: &Json) -> Grade {
    let matches = match text(actual, "kind") {
        "limit" => {
            assert!(!text(actual, "reason").is_empty());
            return Grade::Unsupported;
        }
        "internal" | "admission" => return Grade::Failed,
        "value" => {
            let raw = text(actual, "raw");
            let emitted = actual["emitted"].as_u64().unwrap();
            if probe {
                expect["expectedNeutral"] == format!("ok raw={raw} n={emitted}")
            } else {
                expect["outcome"] == "Evaluates"
                    && expect["expectedRaw"] == raw
                    && expect["expectedEmittedCount"] == emitted
            }
        }
        "parse" => {
            // LanguageSpecRunnerTests asks two independent questions. The
            // message fragment and error code need not occur on the same row.
            let diagnostics = actual["diagnostics"].as_array().unwrap();
            !probe
                && expect["outcome"] == "ParseError"
                && diagnostics.iter().any(|d| {
                    text(d, "severity") == "Error"
                        && expect["expectedDiagnosticCode"] == text(d, "code")
                })
                && expect
                    .get("expectedParseDiagnosticFragment")
                    .is_none_or(|s| {
                        diagnostics
                            .iter()
                            .any(|d| text(d, "message").contains(s.as_str().unwrap()))
                    })
        }
        "error" => {
            let category = text(actual, "category");
            let payload = actual.get("payload").unwrap();
            let matches = if probe {
                expect["expectedNeutral"] == format!("err {category}")
            } else {
                expect["outcome"] == "EvalError"
                    && expect["expectedErrorCategory"] == category
                    && match expect.get("expectedErrorPayload") {
                        Some(wanted) => wanted == payload,
                        None => category != "type" || payload.is_null(),
                    }
            };
            matches
                && category == "arity"
                && text(actual, "code") == format!("{:?}", ErrorCode::ArityMismatch)
        }
        other => panic!("unknown observation {other}"),
    };
    Grade::compared(matches)
}

pub(super) fn assess(expect: &Json, probe: bool, actual: Json) -> Check {
    let mut status = primary(expect, probe, &actual);
    let displays = optional(expect, "displayChecks");
    let displays: Vec<_> = if actual["kind"] == "value" {
        let rendered = actual["display"].as_array().unwrap();
        assert_eq!(rendered.len(), displays.len());
        rendered
            .iter()
            .zip(displays)
            .map(|(value, settings)| Grade::compared(*value == text(settings, "text")))
            .collect()
    } else {
        vec![Grade::Unexecuted; displays.len()]
    };
    let cache = expect.get("expectedCachePublications").map(|wanted| {
        if matches!(
            actual["kind"].as_str(),
            Some("limit" | "internal" | "admission")
        ) {
            return Grade::Unexecuted;
        }
        let counts = wanted.as_object().unwrap();
        let name = actual.get("published").unwrap();
        assert!(name.is_null() || name.is_string());
        let published = name.as_str();
        let total: u64 = counts.values().map(|v| v.as_u64().unwrap()).sum();
        let correct = counts
            .iter()
            .all(|(name, count)| *count == u64::from(published == Some(name.as_str())))
            && total == u64::from(published.is_some());
        Grade::compared(correct)
    });
    if status == Grade::Passed
        && displays
            .iter()
            .chain(cache.iter())
            .any(|&s| s != Grade::Passed)
    {
        status = Grade::Failed;
    }
    Check {
        status,
        actual,
        displays,
        cache,
    }
}

pub(super) fn compare(expect: &Json, probe: bool, run: &Observation) -> Check {
    assess(expect, probe, observe(expect, run))
}
