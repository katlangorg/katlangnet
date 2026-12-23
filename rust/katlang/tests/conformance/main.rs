//! Rust consumer of [schema v3][spec]. The engine is the public library.
//!
//! [spec]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/conformance/README.md#running-the-cases

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "test code"
)]

mod compare;
mod corpus;
mod report;

use compare::{Grade, compare};
use corpus::discover;
use report::{check_inventory, evaluate};
use serde_json::{Value as Json, json};
use std::env;
use std::fs;

const REPORT: &str = "KATLANG_CONFORMANCE_REPORT";

#[test]
fn portable_manifest() {
    let corpus = discover();
    let report = evaluate(&corpus);
    let complete = check_inventory(&corpus, &report);
    println!("Totals {}", report["totals"]);
    println!(
        "M3 execution floor passed={} strict full conformance passed={complete}",
        report["milestone"]
    );
    if let Some(path) = env::var_os(REPORT) {
        let file = fs::File::create_new(&path).unwrap();
        serde_json::to_writer_pretty(file, &report).unwrap();
        println!("Inventory written to {path:?}");
    }
    assert_eq!(
        report["milestone"], true,
        "missing or mismatched checks: {}",
        report["missingRequired"]
    );
}

#[test]
#[ignore = "Strict full-language gate on an inventory exported by portable_manifest"]
fn strict_full_language() {
    let path =
        env::var_os(REPORT).unwrap_or_else(|| panic!("set {REPORT} to the completed inventory"));
    let report: Json = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let complete = check_inventory(&discover(), &report);
    assert!(
        complete,
        "incomplete full conformance: {}",
        report["totals"]
    );
}

// The canonical worksheets for some observer paths need later features.
// These hand-written adapter tests exercise the path and its negative control.
// None contributes a pass to the shared corpus.
#[test]
fn diagnostics_require_code_and_fragment() {
    let run = katlang::eval("Id(a)=a\nId(true, )");
    let mut case = json!({"outcome":"ParseError","expectedDiagnosticCode":"UnexpectedToken",
        "expectedParseDiagnosticFragment":"Unexpected ')'"});
    assert_eq!(compare(&case, false, &run).status, Grade::Passed);
    case["expectedParseDiagnosticFragment"] = json!("unrelated");
    assert_eq!(compare(&case, false, &run).status, Grade::Failed);
    case["expectedParseDiagnosticFragment"] = json!("Unexpected");
    case["expectedDiagnosticCode"] = json!("InvalidCollectingBinding");
    assert_eq!(compare(&case, false, &run).status, Grade::Failed);
}

#[test]
fn errors_retain_payload_and_publications() {
    let run = katlang::eval("Z()=true\nZ(Z()*)");
    let mut case = json!({"outcome":"EvalError","expectedErrorCategory":"arity",
        "expectedErrorPayload":{"kind":"arity","counts":[0,1],"names":[]},
        "expectedCachePublications":{"Z":1,"z":0}});
    assert_eq!(compare(&case, false, &run).status, Grade::Passed);
    for wrong in [json!({"z":1}), json!({}), json!({"Z":0})] {
        let mut bad = case.clone();
        bad["expectedCachePublications"] = wrong;
        let result = compare(&bad, false, &run);
        assert_eq!(result.cache, Some(Grade::Failed));
        assert_eq!(result.status, Grade::Failed);
    }
    for (field, wrong) in [
        ("counts", json!([1, 0])),
        ("names", json!(["Z"])),
        ("kind", json!("badArity")),
    ] {
        let mut bad = case.clone();
        bad["expectedErrorPayload"][field] = wrong;
        assert_eq!(compare(&bad, false, &run).status, Grade::Failed);
    }
    case["expectedErrorCategory"] = json!("type");
    assert_eq!(compare(&case, false, &run).status, Grade::Failed);
    assert_eq!(
        compare(&json!({"expectedNeutral":"err arity"}), true, &run).status,
        Grade::Passed
    );
    assert_eq!(
        compare(&json!({"expectedNeutral":"err type"}), true, &run).status,
        Grade::Failed
    );
}

#[test]
fn completed_values_keep_structure_and_rendering_separate() {
    let run = katlang::eval("L(*x)=x\nL(true,(),false)");
    let case = json!({"outcome":"Evaluates","expectedRaw":"L[true, S[], false]","expectedEmittedCount":1,
        "displayChecks":[{"text":"[true, (), false]"},{"maxDecimalPlaces":2,"text":"[true, (), false]"}],
        "expectedCachePublications":{}});
    assert_eq!(compare(&case, false, &run).status, Grade::Passed);
    for (key, wrong) in [
        ("expectedRaw", json!("S[true, S[], false]")),
        ("expectedEmittedCount", json!(3)),
        (
            "displayChecks",
            json!([{"text":"[true, (), false]"},{"maxDecimalPlaces":2,"text":"[]"}]),
        ),
    ] {
        let mut bad = case.clone();
        bad[key] = wrong;
        assert_eq!(compare(&bad, false, &run).status, Grade::Failed);
    }
    let missing = compare(&case, false, &katlang::eval("1 / 3"));
    assert_eq!(missing.status, Grade::Unsupported);
    assert_eq!(missing.displays, [Grade::Unexecuted, Grade::Unexecuted]);
    assert_eq!(missing.cache, Some(Grade::Unexecuted));
}

fn exported_row() -> (Json, Json) {
    let case = json!({"id":"a","source":"()","outcome":"Evaluates","expectedRaw":"S[]","expectedEmittedCount":1});
    let report = evaluate(&[corpus::Feature {
        file: "witness.json".to_owned(),
        cases: vec![case.clone()],
    }]);
    (case, report["features"][0]["items"][0].clone())
}

#[test]
#[should_panic(expected = "inconsistent status at a")]
fn strict_gate_rechecks_observations_instead_of_trusting_grades() {
    let (case, mut row) = exported_row();
    row["observed"]["emitted"] = json!(0);
    report::check_row("a", None, &case, &row);
}

#[test]
#[should_panic(expected = "stale source at a")]
fn strict_gate_rejects_replaced_source_with_the_same_id_and_result() {
    let (mut case, row) = exported_row();
    case["source"] = json!("(())");
    report::check_row("a", None, &case, &row);
}

#[test]
fn any_error_may_witness_the_required_code() {
    let source = "a, b = 1\n1 2\n)";
    let run = katlang::eval(source);
    let mut case = json!({"outcome":"ParseError","expectedDiagnosticCode":"UnseparatedSameLineItem",
        "expectedParseDiagnosticFragment":"top level"});
    assert_eq!(compare(&case, false, &run).status, Grade::Passed);
    case["expectedDiagnosticCode"] = json!("UnexpectedToken");
    assert_eq!(compare(&case, false, &run).status, Grade::Passed);
    case["expectedDiagnosticCode"] = json!("DeconstructionCountMismatch");
    assert_eq!(compare(&case, false, &run).status, Grade::Failed);
}
