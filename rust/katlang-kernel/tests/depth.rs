//! Structural admission on the [published tree][law]. The limits and
//! witnesses are shared with ElaboratedTreeDepthGateTests.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::budget::Policy;
use katlang_kernel::modules::{Inputs, Limits, Resource, Response};
use katlang_kernel::preflight::Rejection;
use katlang_kernel::reports::Reason;
use katlang_kernel::{Analysis, Profile, with_modules};

fn source(s: &str, table: Option<&Inputs>) -> Analysis {
    let a = with_modules(
        &s.encode_utf16().collect::<Vec<_>>(),
        100,
        Profile::Reference,
        &[],
        Policy::standard(),
        table,
    );
    assert_eq!(a.document.diagnostics.errors, 0);
    a
}
fn blocked(a: &Analysis) {
    assert!(matches!(a.structural, Some(Rejection::Depth(300, _))));
    assert!(matches!(
        a.reports.prefix.last().unwrap().reason,
        Reason::Structure(_)
    ));
    assert!(a.program.body(a.root.unwrap()).properties.is_empty());
    assert!(!a.modules.published && !a.exposure.complete);
}
fn calls(n: usize, script: &str, explicit: bool) -> String {
    format!(
        "{}{}{}",
        "A(".repeat(n),
        script,
        if explicit { ")*" } else { ")" }.repeat(n)
    )
}
#[test]
fn the_gate_reads_the_inserted_spread_in_every_position() {
    for explicit in [false, true] {
        for property in [false, true] {
            for n in [99, 100] {
                let row = calls(n, "1", explicit);
                let body = if property {
                    format!("K = {row}\nK")
                } else {
                    row
                };
                let marker = if explicit { "" } else { "*" };
                let s = format!("A(x){marker} = x\n{body}");
                let a = source(&s, None);
                if n == 99 {
                    assert!(a.structural.is_none() && a.modules.published);
                } else {
                    blocked(&a);
                    assert_eq!(!a.selection.finished, explicit);
                }
            }
        }
    }
}

#[test]
fn a_provisional_tree_cannot_hide_a_gate_failure() {
    let s = format!("Lib = load('u')\nA(x)* = x\n{}", calls(100, "1", false));
    let a = source(&s, None);
    blocked(&a);
    assert_eq!(a.reports.errors, 2);
    assert!(matches!(a.reports.prefix[0].reason, Reason::Unavailable));
}

#[test]
fn lifting_rebuilds_an_unused_formula_at_the_source_location() {
    for minus in [295, 296] {
        let s = format!("Inc(x) = x + 1\nG = {}Inc\nG(1)\n", "-".repeat(minus));
        let a = source(&s, None);
        if minus == 295 {
            assert!(a.modules.published);
        } else {
            blocked(&a);
            let span = a.reports.prefix[0].site.unwrap().span;
            assert_eq!(&s[span.start.0..span.end.0], "Inc");
        }
    }
}

// The gate also judges the tree that the rewrite has finished. The record
// of the rewrite stays complete. That does not make the program eligible.
#[test]
fn a_finished_rewrite_does_not_publish_a_refused_program() {
    let minus = |n: usize| "-".repeat(n);
    for (text, rewritten) in [
        (format!("{}1", minus(301)), false),
        (format!("Inc(x) = x + 1\nG = {}Inc\nG(1)", minus(296)), true),
        (format!("F(x) = x\nG(x) = {}F\ntrue", minus(297)), true),
        (format!("A(x)* = x\n{}", calls(100, "1", false)), true),
    ] {
        let a = source(&text, None);
        blocked(&a);
        assert_eq!(a.rewrites.complete, rewritten, "{text}");
        assert!(a.admission.is_none());
    }
}

#[test]
fn a_direct_import_is_located_at_the_local_declaration() {
    let row = calls(20, &format!("y{}", "*".repeat(250)), false);
    let text = format!("A(x)* = x\ny = 5\npublic X = {row}\n");
    let table = Inputs {
        limits: Limits::standard(),
        resources: vec![Resource {
            canonical: vec![117],
            aliases: vec![],
            response: Response::Source(text.encode_utf16().collect()),
        }],
    };
    let s = "1\nLibrary = load('u')\n";
    let a = source(s, Some(&table));
    blocked(&a);
    let site = a.reports.prefix[0].site.unwrap();
    assert!(site.in_document());
    assert_eq!(&s[site.span.start.0..site.span.end.0], "Library");
}
#[test]
fn self_dependent_recovery_itself_can_cross_the_gate() {
    let witness = "L = { public m = P.R }\nL2 = { public n = { public m = 1 } }\nP = {\n    public R = C\n    C = {\n        open L\n        public n = 1\n        m\n    }\n    N = {\n        open L2\n        public S = n\n        0\n    }\n    R.n + N.S.m\n}";
    for edges in [59, 60] {
        let row = format!("{}A(1){}", "A(".repeat(edges), ".F)".repeat(edges));
        let s = format!("{witness}\nA(x)* = x\nF(y) = y\nD = {row}\n5\n");
        let a = source(&s, None);
        assert!(!a.selection.finished);
        assert!(matches!(a.reports.prefix[0].reason, Reason::Detection(_)));
        if edges == 60 {
            blocked(&a);
        } else {
            assert!(a.structural.is_none());
        }
    }
}
