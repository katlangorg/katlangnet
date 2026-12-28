//! Public refusals at the [final signature][law] boundary.
//! conformance: ownership-lifted-parameter-property-collision,
//! open-parameterized-provider-rejected, open-reference-private-member-keeps-private-names.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#inferred-signatures-are-held-to-the-rules-of-written-ones-x-02

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::{DiagnosticCode as Code, Notice, Outcome, Phase, eval};
use katlang_kernel::{
    graph::{Spelling, Term},
    run,
};

fn reject(source: &str, code: Code, phase: Phase) -> Notice {
    let result = eval(source);
    assert!(result.publication.is_none());
    let Outcome::SyntaxErrors(mut list) = result.outcome else {
        panic!("{source}: {:?}", result.outcome)
    };
    assert_eq!(list.len(), 1, "{source}: {list:#?}");
    let notice = list.pop().unwrap();
    assert_eq!(notice.code, code);
    assert_eq!(notice.phase, phase);
    notice
}

#[test]
fn collision_uses_selected_declaration() {
    let s = "Need(v) = v\nOuter = { v = 5\nInner = v\nNeed + Inner }\nOuter(7)";
    let issue = reject(s, Code::ParameterPropertyCollision, Phase::Validation);
    assert!(issue.message.ends_with("line 1, column 6."));
    let pos = issue.span.unwrap().start;
    assert_eq!((pos.line, pos.column), (2, 11));
    assert!(matches!(
        eval("Outer() = { v = 5\nv }\nv").outcome,
        Outcome::Unsupported { .. }
    ));
}

#[test]
fn rejected_open_operands_retain_the_block_without_detector_reports() {
    let block = "{ F(x) = typo\n1 }";
    for target in [
        format!("({block}, 2)"),
        format!("1 + {block}"),
        format!("items[{block}]"),
        format!("Foo({block})"),
        format!("[({block}, 1)]"),
    ] {
        reject(
            &format!("open {target}\n0"),
            Code::BadOpenForm,
            Phase::Parser,
        );
    }
    reject(
        &format!("open {block}\n0"),
        Code::UndeclaredIdentifier,
        Phase::Detection,
    );
    let Outcome::SyntaxErrors(list) = eval(&format!("open [{block}]\n0")).outcome else {
        panic!()
    };
    assert_eq!(list.len(), 2);
    assert_eq!(list[0].code, Code::BadOpenForm);
    assert_eq!(list[1].code, Code::UndeclaredIdentifier);
}

#[test]
fn open_selects_only_public_targets_with_empty_signatures() {
    for (s, code, why) in [
        (
            "open F\nF([]) = 0\n0",
            Code::IllegalInOpen,
            "empty effective parameter list.",
        ),
        (
            "open A\nA = F\nF(*x) = x\n1",
            Code::IllegalInOpen,
            "found: x",
        ),
        ("open count\n0", Code::IllegalInOpen, "builtin callable"),
        (
            "open { public A = 1 }.Nope\n1",
            Code::UnresolvedOpenTarget,
            "has no property named 'Nope'",
        ),
        (
            "open Lib.A\nLib = { A = 7 }\n1",
            Code::UnresolvedOpenTarget,
            "is not public",
        ),
    ] {
        let d = reject(s, code, Phase::Validation);
        assert!(d.message.contains(why), "{d:?}");
    }
}

#[test]
fn combining_valid_signatures_reports_the_second_collector() {
    let s = "C1(a, *p) = a\nC2(b, *q) = b\nK = C1 + C2\n1";
    let d = reject(s, Code::InvalidCollectingBinding, Phase::Rewrite);
    assert!(
        d.message
            .contains("'*p' (needed by 'C1') and '*q' (needed by 'C2')")
    );
    let pos = d.span.unwrap().start;
    assert_eq!((pos.line, pos.column), (3, 10));
    let r = run(&s.encode_utf16().collect::<Vec<_>>());
    assert!(r.execution.is_none());
    assert!(r.input.selected().unwrap().refusals.is_empty());
}

#[test]
fn only_indeterminate_and_consequential_roles_need_a_call() {
    let helpers = "Q(x) = [[x]]\nP* = Q[0]\nAdd(a, b) = a + b\nInc(x) = x + 1\n";
    for use_site in ["reduce(P, Add, Inc)", "P.reduce(Add, Inc)"] {
        let d = reject(
            &format!("{helpers}H = {use_site}\n1"),
            Code::OutputSpreadReferenceNeedsCall,
            Phase::Rewrite,
        );
        assert!(d.message.contains("only parameter inference decides"));
    }
    for use_site in [
        "reduce(P, Add, 1)",
        "if(P, Inc, Inc)",
        "reduce(P(1), Add, Inc)",
    ] {
        let answer = eval(&format!("{helpers}H = {use_site}\n1"));
        assert!(
            matches!(answer.outcome, Outcome::Unsupported { .. }),
            "{use_site}: {answer:?}"
        );
    }
}

#[test]
fn marked_alias_keeps_target_and_wrapper_suggestion() {
    let issue = reject(
        "A(x, y)* = x, y\nB* = A\nB(1,2)",
        Code::OutputSpreadMarkerOnAlias,
        Phase::Rewrite,
    );
    assert!(issue.message.contains("B(x, y)* = A(x, y)"));
    assert_eq!(issue.span.unwrap().start.column, 2);
}

#[test]
fn lifted_extension_receiver_is_spread_once() {
    let s = "P(x)* = [x]\nAdd(a,b) = a+b\nInc(y) = y + 1\nH = P.reduce(Add, Inc)\nH(1)";
    let r = run(&s.encode_utf16().collect::<Vec<_>>());
    let a = &r.input;
    assert_eq!(a.reports.errors, 0);
    let g = &a.program;
    let h=g.body(a.root.unwrap()).properties.iter().map(|&m|g.property(m))
        .find(|p|matches!(&g.names.words[p.name.0],Spelling::Text(s) if String::from_utf16(s).unwrap()=="H")).unwrap();
    let b = g.body(h.body);
    assert_eq!(g.items(b.parameters).len(), 1);
    let Term::Call(_, args) = g.expr(g.only(b.output).unwrap()).term else {
        panic!()
    };
    let list = g.bundle_items(args);
    assert_eq!(list.len(), 3);
    let Term::Spread(inner, None) = g.expr(list[0]).term else {
        panic!()
    };
    assert!(matches!(g.expr(inner).term, Term::Call(..)));
    assert!(matches!(g.expr(list[2]).term, Term::Read(_)));
}
