//! Public reports and recovery at the [elaboration boundary][law].
//! conformance: ownership-open-target-inferred-parameter-rejected,
//! closed-list-must-fallback-name-is-checked, closed-list-may-fallback-name-is-runtime.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#bounded-diagnostic-lists

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::{DiagnosticCode as Code, Notice, Outcome, Phase, Severity, eval};
use katlang_kernel::{Profile, analyze, reports::Reason};

fn errors(s: &str) -> Vec<Notice> {
    let result = eval(s);
    assert!(result.publication.is_none());
    let Outcome::SyntaxErrors(list) = result.outcome else {
        panic!("{s}: {:?}", result.outcome)
    };
    list
}

#[test]
fn syntax_does_not_hide_unavailable() {
    let reports = errors("open \"here\"\n2");
    assert_eq!(reports.len(), 2);
    for (d, code, phase) in [
        (
            &reports[0],
            Code::UnsupportedDoubleQuotedString,
            Phase::Lexer,
        ),
        (
            &reports[1],
            Code::LoadElaborationUnavailable,
            Phase::Loading,
        ),
    ] {
        assert_eq!(d.code, code);
        assert_eq!(d.phase, phase);
        assert_eq!(d.severity, Severity::Error);
        let s = d.span.unwrap();
        assert_eq!(
            (s.start.line, s.start.column, s.end.line, s.end.column),
            (1, 6, 1, 12)
        );
    }
    let reports = errors("open 'here'\nF(x) = missing\nF()");
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].code, Code::LoadElaborationUnavailable);
}

#[test]
fn parameter_head_after_promotion() {
    let reports = errors("F = {\n open Lib\n Lib.X\n}\n1");
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].code, Code::OpenTargetIsParameter);
    assert_eq!(reports[0].phase, Phase::Detection);
    let list = errors("F(Lib) = {\n open Lib.Sub\n X, Lib.X\n}\n1");
    assert_eq!(list.len(), 2);
    assert_eq!(list[0].code, Code::OpenTargetIsParameter);
    assert_eq!(list[1].code, Code::UndeclaredIdentifier);
    assert!(list[0].message.contains("first name 'Lib'"));
}

#[test]
fn explicit_demand_and_runtime_alternative() {
    let bad = errors("F(a) = 5.size + size\nF(1)");
    assert_eq!(bad.len(), 1);
    assert_eq!(bad[0].code, Code::UndeclaredIdentifier);
    assert!(bad[0].message.contains("size(5)"));
    assert!(matches!(
        eval("F(a) = a.size\nF(1)").outcome,
        Outcome::Unsupported { .. }
    ));
    for n in 4095..=4097 {
        let mut s = "F() = typo\nF()".to_owned();
        s.push_str(&" ".repeat(n - s.len()));
        let reports = errors(&s);
        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].code, Code::UndeclaredIdentifier);
    }
}

#[test]
fn late_miss_retains_its_order_across_caps() {
    let s = "Mk(n) = n + 1\nR = Mk.Algorithm\nUnused = R.load + load\n1";
    let all = errors(s);
    assert_eq!(all.len(), 2);
    assert_eq!(all[0].span.unwrap().start.column, 12);
    assert_eq!(all[1].span.unwrap().start.column, 19);
    for cap in 0..=3 {
        let a = analyze(
            &s.encode_utf16().collect::<Vec<_>>(),
            cap,
            Profile::Reference,
        );
        assert_eq!(a.reports.count, 2);
        assert_eq!(a.reports.syntax_errors, 0);
        assert_eq!(a.reports.errors, 2);
        assert_eq!(a.reports.prefix.len(), cap.min(2));
        assert_eq!(a.reports.dropped.is_some(), cap < 2);
        for (i, d) in a.reports.prefix.iter().enumerate() {
            assert!(matches!(d.reason, Reason::Detection(_)));
            assert_eq!(
                d.site.unwrap().span.start.0,
                all[i].span.unwrap().start.offset
            );
        }
    }
}
