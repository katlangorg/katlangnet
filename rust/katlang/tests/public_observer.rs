//! Public execution differential. The [observer][reference] on the other
//! side uses only the public .NET library, including passive publications.
//!
//! [reference]: ../../scripts/syntax/Public/Program.cs

#![allow(clippy::unwrap_used, reason = "fail on missing evidence or I/O errors")]

use katlang::{EvalError, Outcome, Severity, Span, eval};
use serde_json::{Value as Json, json};
use std::env;
use std::fs;
use std::io::{BufWriter, Write};

fn span(s: &Span) -> Json {
    json!({
        "Start":{"Line":s.start.line,"Column":s.start.column},
        "End":{"Line":s.end.line,"Column":s.end.column},"IsEmpty":s.start == s.end
    })
}

fn diagnostic(code: String, site: Option<&Span>, message: &str) -> Json {
    json!({
        "code":code,"Span":site.map(span),"Message":message,
        "inner":null,"innerSpan":null,"counts":null,"callee":null,"contexts":[]
    })
}

fn read(source: &str) -> Json {
    let run = eval(source);
    let (kind, info) = match run.outcome {
        Outcome::Success { value, emitted } => (
            "Success",
            json!({
                "raw":value.raw(),"display":value.to_string(),"emitted":emitted,"rows":[emitted]
            }),
        ),
        Outcome::ParseError(issue) => (
            "ParseFailure",
            json!([diagnostic(
                format!("{:?}", issue.error_code),
                Some(&issue.span),
                issue.message
            )]),
        ),
        Outcome::SyntaxErrors(notices) => {
            let errors: Vec<_> = notices
                .iter()
                .filter(|n| n.severity == Severity::Error)
                .map(|n| diagnostic(format!("{:?}", n.code), n.span.as_ref(), &n.message))
                .collect();
            assert!(!errors.is_empty());
            ("ParseFailure", json!(errors))
        }
        Outcome::EvalError(err) => {
            let (inner, counts, callee) = match err.inner {
                EvalError::ArityMismatch { expected, actual } => {
                    ("ArityMismatch", [expected, actual], None)
                }
                EvalError::VariadicArityMismatch {
                    minimum,
                    actual,
                    callee,
                } => ("VariadicArityMismatch", [minimum, actual], Some(callee)),
            };
            let frames: Vec<_> = err.contexts.iter().map(|f| json!({
                "Context":format!("while evaluating call to {}",f.callee),"Span":span(&f.span)
            })).collect();
            (
                "EvalFailure",
                json!([{
                    "code":format!("{:?}",err.code),"Span":span(&err.span),"Message":err.message,
                    "inner":inner,"innerSpan":null,"counts":counts,"callee":callee,"contexts":frames
                }]),
            )
        }
        Outcome::Unsupported { reason } => ("Unsupported", json!(reason)),
        Outcome::AdmissionError(failure) => (
            "AdmissionFailure",
            json!({
                "message":failure.refusal.message,
                "phase":format!("{:?}",failure.refusal.phase),
                "range":failure.refusal.range
            }),
        ),
        Outcome::InternalFailure => ("InternalFailure", Json::Null),
    };
    let pubs: Vec<_> = run
        .publication
        .into_iter()
        .map(|p| {
            json!({
        "Name":p.name,"raw":p.value.raw()})
        })
        .collect();
    json!({"source":source,"kind":kind,"observation":info,"pubs":pubs})
}

#[test]
#[ignore = "Run by rust/scripts/syntax/Execution.py with an external evidence directory"]
fn public_execution() {
    let input = env::var_os("KATLANG_EXECUTION_INPUT").unwrap();
    let output = env::var_os("KATLANG_EXECUTION_OUTPUT").unwrap();
    let sources: Vec<String> = serde_json::from_slice(&fs::read(input).unwrap()).unwrap();
    assert!(!sources.is_empty());
    let mut dest = BufWriter::new(fs::File::create_new(output).unwrap());
    for source in &sources {
        writeln!(&mut dest, "{}", read(source)).unwrap();
    }
    dest.flush().unwrap();
    println!("Public Rust observations {}", sources.len());
}
