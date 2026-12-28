//! Isolated [parser limit][law] cases. The shipped code, including its
//! explicit syntax walks, diagnostic rendering and drop, runs on a small
//! stack. Each child has its own allocator and an independent exit code.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "exact hostile input assertions in isolated children"
)]

use katlang::{DiagnosticCode, Outcome, eval};
use katlang_kernel::{
    Profile,
    diagnostics::{Issue, Problem, Severity},
    lexer::{Kind, MAX_NOTICES, MAX_SOURCE},
    parse,
    raw::Document,
};
use std::process::Command;

fn document(source: &str, profile: Profile) -> Document {
    parse(
        &source.encode_utf16().collect::<Vec<_>>(),
        MAX_NOTICES,
        profile,
    )
}

#[derive(Debug, PartialEq, Eq)]
enum Stop {
    None,
    Nesting,
    Structure,
    Chain,
}

fn stop(doc: &Document) -> Stop {
    for d in &doc.diagnostics.prefix {
        match d.issue {
            Issue::Syntax(Problem::Chain) => return Stop::Chain,
            Issue::Syntax(Problem::Nesting) => return Stop::Nesting,
            Issue::Syntax(Problem::Structure) => return Stop::Structure,
            Issue::Lexical(_) | Issue::SourceLength(_) | Issue::Syntax(_) => {}
        }
    }
    Stop::None
}

fn depth_case(profile: Profile, source: &str, expected: Stop, clean: bool) {
    let doc = document(source, profile);
    assert_eq!(
        stop(&doc),
        expected,
        "{} units, head {:?}",
        source.len(),
        source.get(..30)
    );
    let reached = doc.diagnostics.limits;
    assert_eq!(reached.nesting, expected == Stop::Nesting);
    assert_eq!(reached.chain, expected == Stop::Chain);
    assert_eq!(reached.structure, expected == Stop::Structure);
    assert!(!reached.source);
    assert_eq!(doc.root.is_some(), expected == Stop::None);
    assert_eq!(doc.height.is_some(), expected == Stop::None);
    assert_eq!(doc.diagnostics.blocked(), !clean || expected != Stop::None);
    assert!(matches!(doc.tokens.last().unwrap().kind, Kind::EndOfFile));
}

fn weighted(profile: Profile, limit: usize) {
    for debt in [limit - 1, limit, limit + 1] {
        let over = debt > limit;
        for (start, end, cost) in [
            ("(", ")", 4),
            ("{", "}", 4),
            ("[", "]", 3),
            ("f(", ")", 3),
            ("f{", "}", 5),
        ] {
            let count = (debt - 2) / cost;
            let spare = debt - 2 - count * cost;
            let source = format!(
                "{}{}x{}",
                start.repeat(count),
                "-".repeat(spare),
                end.repeat(count)
            );
            let expected = if over {
                Stop::Nesting
            } else if start != "(" && limit > 640 {
                Stop::Structure
            } else {
                Stop::None
            };
            depth_case(profile, &source, expected, true);
        }
        for word in ["not ", "-", "1^"] {
            let expected = if over {
                Stop::Nesting
            } else if word == "1^" {
                Stop::Chain
            } else if debt > 640 {
                Stop::Structure
            } else {
                Stop::None
            };
            depth_case(
                profile,
                &format!("{}x", word.repeat(debt - 2)),
                expected,
                true,
            );
        }

        // Each nested list, contextual meta or alternating misplaced
        // marker adds exactly one atom frame. Each marker reports its own
        // recovery so the nesting error can be behind the omission marker.
        let lists = format!("F({}x{})=true", "[".repeat(debt - 1), "]".repeat(debt - 1));
        depth_case(
            profile,
            &lists,
            if over {
                Stop::Nesting
            } else if limit > 640 {
                Stop::Structure
            } else {
                Stop::None
            },
            true,
        );
        let meta = format!("F({}x)=true", "meta ".repeat(debt - 1));
        depth_case(
            profile,
            &meta,
            if over { Stop::Nesting } else { Stop::None },
            false,
        );
        for prefix in ["*~", "~*"] {
            let run = prefix.chars().cycle().take(debt).collect::<String>();
            let doc = document(&format!("F({run}x)=true"), profile);
            assert!(doc.diagnostics.blocked());
            assert_eq!(doc.root.is_none(), over);
            assert_eq!(doc.diagnostics.limits.nesting, over);
            if limit > MAX_NOTICES {
                assert!(matches!(doc.diagnostics.dropped, Some(Severity::Error)));
            } else {
                assert_eq!(stop(&doc) == Stop::Nesting, over);
            }
        }
    }
}

fn other_limits(profile: Profile) {
    for h in 639..=641 {
        let s = format!(
            "[[x{}{}",
            "+x".repeat(h - 428),
            format!("]{}", "+x".repeat(212)).repeat(2)
        );
        let doc = document(&s, profile);
        if h <= 640 {
            assert_eq!(doc.height, Some(h));
            assert!(!doc.diagnostics.blocked());
        } else {
            assert_eq!(stop(&doc), Stop::Structure);
            assert!(doc.root.is_none());
        }
    }
    for n in 255..=257 {
        for s in [
            format!("{}x", "x+".repeat(n)),
            format!("{}x", "x^".repeat(n)),
            format!("x{}", ".m".repeat(n)),
            format!("x{}", "[0]".repeat(n)),
        ] {
            depth_case(
                profile,
                &s,
                if n > 256 { Stop::Chain } else { Stop::None },
                true,
            );
        }
        // One comparison expression regardless of the number of links.
        depth_case(profile, &format!("{}x", "x<".repeat(n)), Stop::None, true);
    }
    for n in [MAX_SOURCE - 1, MAX_SOURCE, MAX_SOURCE + 1] {
        let s = format!("{}true", " ".repeat(n - 4));
        let doc = document(&s, profile);
        assert_eq!(doc.tokens.is_empty(), n > MAX_SOURCE);
        assert_eq!(doc.diagnostics.limits.source, n > MAX_SOURCE);
        assert_eq!(doc.diagnostics.errors, usize::from(n > MAX_SOURCE));
    }
    for n in [MAX_NOTICES - 1, MAX_NOTICES, MAX_NOTICES + 1] {
        let doc = document(&"!".repeat(n), profile);
        assert_eq!(doc.diagnostics.errors, n);
        assert_eq!(doc.diagnostics.prefix.len(), n.min(MAX_NOTICES));
        assert_eq!(doc.diagnostics.dropped.is_some(), n > MAX_NOTICES);
    }
}

fn width_and_drop() {
    // At the ceiling with over a million distinct slots. The height is two.
    let mut row = "x,".repeat(MAX_SOURCE / 2);
    row.pop();
    row.push(' ');
    let doc = document(&row, Profile::Native);
    assert_eq!(doc.height, Some(2));
    assert!(!doc.diagnostics.blocked());
    let root = &doc.tree.bodies[doc.root.unwrap().0];
    assert_eq!(doc.tree.bundles[root.output.0].len(), MAX_SOURCE / 2);
    drop(doc);

    let chain = format!("{}x", "x<".repeat(150_000));
    let doc = document(&chain, Profile::Native);
    assert_eq!(doc.height, Some(3));
    assert_eq!(doc.tree.links[0].len(), 150_000);
    drop(doc);
    let source = format!("{}x{}", "f(".repeat(60_000), ")".repeat(59_999));
    depth_case(Profile::Native, &source, Stop::Nesting, false);
}

fn render_and_drop() {
    let source = format!("({}x) *, false", "-".repeat(638));
    let output = eval(&source);
    let Outcome::SyntaxErrors(err) = output.outcome else {
        panic!("missing detached spread")
    };
    assert_eq!(err[0].code, DiagnosticCode::InvalidSpreadMarker);
    assert!(err[0].terminal_message().contains('…'));

    let flood = eval(&"@".repeat(MAX_SOURCE));
    let Outcome::SyntaxErrors(notes) = flood.outcome else {
        panic!("lexical error flood was lost")
    };
    assert_eq!(notes.len(), MAX_NOTICES + 1);
    assert_eq!(
        notes.last().unwrap().code,
        DiagnosticCode::DiagnosticCountExceeded
    );
    assert!(flood.publication.is_none());
}

// An admitted non-fragment and an earlier static refusal both exceed
// the execution cutoff. The wide program has one root input with thousands
// of occurrences. Keep its membership distinct from its occurrences.
fn published_and_blocked() {
    use katlang_kernel::{admission::Verdict, analyze, preflight::Rejection};

    let source = format!("F(x)=x\n{}y", "F(y),".repeat(12_000));
    for profile in [Profile::Native, Profile::Reference] {
        let a = analyze(&source.encode_utf16().collect::<Vec<_>>(), 1000, profile);
        assert!(a.document.diagnostics.errors == 0 && a.reports.errors == 0);
        assert!(a.exposure.complete && a.modules.published);
        assert!(matches!(a.admission, Some(Verdict::Admitted)));
        let input = a.exposure.rows.as_ref().unwrap();
        assert_eq!(input.names.len(), 12_001);
        assert!(
            input
                .names
                .iter()
                .all(|row| row.len() == 1 && row[0].0 == input.names[0][0].0)
        );
    }
    let report = eval(&source);
    assert!(matches!(report.outcome, Outcome::Unsupported { .. }));
    assert!(report.publication.is_none());

    let oversized = format!("F(x)=x\n{}1{}", "F(".repeat(180), ")".repeat(180));
    let a = analyze(
        &oversized.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Native,
    );
    assert!(!a.document.diagnostics.blocked());
    assert!(matches!(a.structural, Some(Rejection::Depth(300, _))));
    assert!(a.admission.is_none() && !a.modules.published);

    let closed = format!("F()=Missing\n0{}", " ".repeat(80_000));
    let report = eval(&closed);
    let Outcome::SyntaxErrors(notes) = report.outcome else {
        panic!("missed closed-list refusal")
    };
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0].code, DiagnosticCode::UndeclaredIdentifier);
    assert!(report.publication.is_none());
}

fn hostile(label: &str) {
    match label {
        "native" => {
            weighted(Profile::Native, 8192);
            other_limits(Profile::Native);
        }
        "reference" => {
            weighted(Profile::Reference, 384);
            other_limits(Profile::Reference);
        }
        "width" => width_and_drop(),
        "reports" => render_and_drop(),
        "published" => published_and_blocked(),
        _ => panic!("invalid child scenario"),
    }
}

#[test]
fn isolated_source_budgets() {
    const CHILD: &str = "KATLANG_TEST_SYNTAX_CHILD";
    if let Ok(label) = std::env::var(CHILD) {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || hostile(&label))
            .unwrap()
            .join()
            .unwrap();
        return;
    }
    let exe = std::env::current_exe().unwrap();
    let mut failures = Vec::new();
    for label in ["reference", "native", "width", "reports", "published"] {
        let result = Command::new(&exe)
            .args(["--exact", "isolated_source_budgets", "--nocapture"])
            .env(CHILD, label)
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&result.stdout);
        let err = String::from_utf8_lossy(&result.stderr);
        eprintln!("{label} {} on 256 KiB stack\n{log}\n{err}", result.status);
        if !result.status.success() || !log.contains("1 passed; 0 failed; 0 ignored;") {
            failures.push(label);
        }
    }
    assert!(failures.is_empty(), "isolated failures {failures:?}");
}
