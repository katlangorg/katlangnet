//! Per-file evidence for [every program and secondary check][spec].
//!
//! [spec]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/conformance/README.md#other-observations

use super::compare::{Check, Grade, assess, compare};
use super::corpus::{Feature, optional, text};
use serde_json::{Value as Json, json};
use std::collections::BTreeSet;

#[derive(Default)]
struct Tally {
    passed: usize,
    failed: usize,
    unsupported: usize,
    unexecuted: usize,
}

impl Tally {
    fn record(&mut self, grade: Grade) {
        match grade {
            Grade::Passed => self.passed += 1,
            Grade::Failed => self.failed += 1,
            Grade::Unsupported => self.unsupported += 1,
            Grade::Unexecuted => self.unexecuted += 1,
        }
    }

    fn count(&self) -> usize {
        self.passed + self.failed + self.unsupported + self.unexecuted
    }

    fn json(&self) -> Json {
        json!({
            "passed":self.passed,"failed":self.failed,"unsupported":self.unsupported,
            "unexecuted":self.unexecuted,"total":self.count()
        })
    }
}

#[derive(Default)]
struct Totals {
    cases: Tally,
    probes: Tally,
    displays: Tally,
    publications: Tally,
}

impl Totals {
    fn include(&mut self, result: &Check, probe: bool) {
        if probe {
            self.probes.record(result.status);
        } else {
            self.cases.record(result.status);
        }
        for &score in &result.displays {
            self.displays.record(score);
        }
        if let Some(score) = result.cache {
            self.publications.record(score);
        }
    }

    fn json(&self) -> Json {
        json!({
            "cases": self.cases.json(), "probes": self.probes.json(),
            "displayChecks": self.displays.json(), "publications": self.publications.json()
        })
    }

    fn complete(&self) -> bool {
        [
            &self.cases,
            &self.probes,
            &self.displays,
            &self.publications,
        ]
        .iter()
        .all(|t| t.count() == t.passed)
    }
}

// Positive coverage floor from independent inspection of the v3 programs.
// No case is exempted by this list. Every additional supported result must
// also agree. Probe positions are zero-based, irrespective of the parent.
const REQUIRED: &[(&str, Option<usize>)] = &[
    ("empty-literal", None),
    ("empty-wrapped", None),
    ("empty-wrapped-twice", None),
    ("fixed-empty-arg-visible", None),
    ("fixed-empty-spread-zero-items", None),
    ("variadic-empty-arg-vs-spread", Some(4)),
    ("variadic-capture-collects-list", Some(3)),
    ("values-stay-values", Some(0)),
    ("values-stay-values", Some(2)),
    ("output-less-argument-is-not-an-omitted-argument", Some(0)),
    ("output-less-argument-is-not-an-omitted-argument", Some(1)),
    ("output-less-argument-is-not-an-omitted-argument", Some(6)),
    ("output-less-argument-is-not-an-omitted-argument", Some(9)),
    ("zero-argument-demand-follows-actual-call-arity", Some(0)),
    ("zero-argument-demand-follows-actual-call-arity", Some(11)),
    ("zero-argument-demand-follows-actual-call-arity", Some(13)),
    // The full grammar also recognizes fluent explicit spread as a call.
    ("dot-receiver-passes-a-value", Some(12)),
];

// Hand-classified syntax failures in the pinned cases. Other ParseError
// cases depend on later elaboration, even where a diagnostic code (e.g.
// InvalidGraceMarker) is also used here. Every grade still comes from
// the case's own canonical expectations.
const SYNTAX_FAILURES: &str = include_str!("raw-rejections.txt");
const LATER_FAILURES: &str = include_str!("later-rejections.txt");
// Keep the original refusal inventories independently countable.
const MERGED_RAW: &[&str] = &["output-spread-marked-reader-of-a-repeated-name"];
const MERGED_LATER: &[&str] = &[
    "dot-branch-only-member-stops-before-the-extension",
    "dot-failed-receiver-stops-before-the-extension",
    "dot-extension-requires-its-captured-parameter",
    "open-of-a-root-input-name-is-unresolved",
    "output-spread-marker-beside-an-ineffective-grace-marker",
    "grace-on-a-cyclic-path-head-rejected",
];

fn syntax_failures() -> impl Iterator<Item = &'static str> {
    SYNTAX_FAILURES.lines().chain(MERGED_RAW.iter().copied())
}

fn later_failures() -> impl Iterator<Item = &'static str> {
    LATER_FAILURES.lines().chain(MERGED_LATER.iter().copied())
}

const REQUIRED_DISPLAYS: &[(&str, usize)] = &[
    ("empty-literal", 0),
    ("empty-wrapped", 0),
    ("empty-wrapped-twice", 0),
    ("fixed-empty-arg-visible", 0),
];

fn refusals() -> Json {
    json!({
        "raw": SYNTAX_FAILURES.lines().collect::<Vec<_>>(),
        "later": LATER_FAILURES.lines().collect::<Vec<_>>(),
        "mergedRaw": MERGED_RAW,
        "mergedLater": MERGED_LATER
    })
}

fn required() -> BTreeSet<(&'static str, Option<usize>)> {
    assert_eq!(REQUIRED.iter().filter(|(_, p)| p.is_none()).count(), 5);
    assert_eq!(REQUIRED.len(), 17);
    assert_eq!(SYNTAX_FAILURES.lines().count(), 53);
    assert_eq!(LATER_FAILURES.lines().count(), 136);
    let rows: BTreeSet<_> = REQUIRED
        .iter()
        .copied()
        .chain(syntax_failures().map(|id| (id, None)))
        .chain(later_failures().map(|id| (id, None)))
        .collect();
    assert_eq!(
        rows.len(),
        194 + 12 + 7,
        "duplicate or overlapping required IDs"
    );
    rows
}

fn earns_credit(id: &str, index: Option<usize>, check: &Check) -> bool {
    if check.status != Grade::Passed {
        return false;
    }
    if index.is_some() {
        return true;
    }
    for &(case, at) in REQUIRED_DISPLAYS {
        if case == id && check.displays.get(at) != Some(&Grade::Passed) {
            return false;
        }
    }
    if check.actual["kind"] != "parse" {
        return true;
    }
    let raw = check.actual["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["severity"] == "Error" && matches!(text(d, "phase"), "Lexer" | "Parser"));
    if raw {
        syntax_failures().any(|case| case == id)
    } else {
        later_failures().any(|case| case == id)
    }
}

fn programs(case: &Json) -> impl Iterator<Item = (Option<usize>, &Json)> {
    std::iter::once((None, case)).chain(
        optional(case, "probes")
            .iter()
            .enumerate()
            .map(|(index, probe)| (Some(index), probe)),
    )
}

fn sufficient(total: &Totals, missing: &BTreeSet<(&str, Option<usize>)>) -> bool {
    missing.is_empty()
        && total.cases.failed == 0
        && total.probes.failed == 0
        && total.displays.failed == 0
        && total.publications.failed == 0
        && total.cases.unexecuted == 0
        && total.probes.unexecuted == 0
}

pub(super) fn evaluate(corpus: &[Feature]) -> Json {
    let mut total = Totals::default();
    let mut features = Vec::new();
    let mut missing = required();
    for feature in corpus {
        let mut local = Totals::default();
        let mut items = Vec::new();
        for case in &feature.cases {
            let id = text(case, "id");
            for (index, expect) in programs(case) {
                let probe = index.is_some();
                // No parent state, exclusion or prior rendering can cross this boundary.
                let run = katlang::eval(text(expect, "source"));
                let check = compare(expect, probe, &run);
                local.include(&check, probe);
                total.include(&check, probe);
                if earns_credit(id, index, &check) {
                    missing.remove(&(id, index));
                } else if check.status == Grade::Failed {
                    eprintln!(
                        "{} {id} {index:?} expected {expect}, saw {:?}",
                        feature.file, run
                    );
                }
                items.push(json!({
                    "id":id, "probe":index, "source":text(expect, "source"), "status":check.status.label(),
                    "leanExcluded":expect.get("leanExclusionReason").is_some(),
                    "observed":check.actual,
                    "displays":check.displays.iter().map(|g| g.label()).collect::<Vec<_>>(),
                    "cache":check.cache.map(Grade::label)
                }));
            }
        }
        println!("{} {}", feature.file, local.json());
        features.push(json!({"file":feature.file,"totals":local.json(),"items":items}));
    }
    let milestone = sufficient(&total, &missing);
    json!({
        "schemaVersion":3, "featureCount":features.len(), "features":features, "totals":total.json(),
        "requiredRefusals":refusals(), "requiredDisplays":REQUIRED_DISPLAYS,
        "missingRequired":missing, "milestone":milestone, "fullConformance":total.complete()
    })
}

pub(super) fn check_row(id: &str, index: Option<usize>, expect: &Json, row: &Json) -> Check {
    assert_eq!(row["id"], id);
    assert_eq!(row.get("probe"), Some(&json!(index)));
    assert_eq!(
        text(row, "source"),
        text(expect, "source"),
        "stale source at {id} {index:?}"
    );
    assert_eq!(
        row["leanExcluded"],
        expect.get("leanExclusionReason").is_some()
    );
    let result = assess(expect, index.is_some(), row["observed"].clone());
    assert_eq!(
        row["status"],
        result.status.label(),
        "inconsistent status at {id} {index:?}"
    );
    let displays: Vec<_> = result.displays.iter().map(|g| g.label()).collect();
    assert_eq!(row["displays"], json!(displays), "{id} {index:?}");
    assert_eq!(
        row.get("cache"),
        Some(&json!(result.cache.map(Grade::label))),
        "{id} {index:?}"
    );
    result
}

// The strict gate can consume the report from the same execution. Recount
// independently from the schema so a missing row or subcheck is a failure.
pub(super) fn check_inventory(corpus: &[Feature], report: &Json) -> bool {
    assert_eq!(report["schemaVersion"], 3);
    assert_eq!(report["requiredRefusals"], refusals());
    assert_eq!(report["requiredDisplays"], json!(REQUIRED_DISPLAYS));
    let expected: BTreeSet<_> = corpus
        .iter()
        .flat_map(|f| &f.cases)
        .filter(|case| case["outcome"] == "ParseError")
        .map(|case| text(case, "id"))
        .collect();
    assert_eq!(
        expected,
        syntax_failures().chain(later_failures()).collect()
    );
    let list = report["features"].as_array().unwrap();
    assert_eq!(report["featureCount"], corpus.len());
    assert_eq!(list.len(), corpus.len());
    let mut total = Totals::default();
    let mut missing = required();
    for (feature, data) in corpus.iter().zip(list) {
        assert_eq!(data["file"], feature.file);
        let mut local = Totals::default();
        let mut rows = data["items"].as_array().unwrap().iter();
        for case in &feature.cases {
            for (index, expect) in programs(case) {
                let row = rows.next().unwrap();
                let result = check_row(text(case, "id"), index, expect, row);
                if earns_credit(text(case, "id"), index, &result) {
                    missing.remove(&(text(case, "id"), index));
                }
                total.include(&result, index.is_some());
                local.include(&result, index.is_some());
            }
        }
        assert!(
            rows.next().is_none(),
            "extra report rows in {}",
            feature.file
        );
        assert_eq!(data["totals"], local.json());
    }
    assert_eq!(report["missingRequired"], json!(missing));
    assert_eq!(report["milestone"], sufficient(&total, &missing));
    assert_eq!(report["totals"], total.json());
    assert_eq!(report["fullConformance"], total.complete());
    // Changing the shared corpus requires explicitly reviewing these pins.
    assert_eq!(
        (
            corpus.len(),
            total.cases.count(),
            total.probes.count(),
            total.displays.count(),
            total.publications.count()
        ),
        (54, 1102, 2012, 683, 15)
    );
    total.complete() && missing.is_empty()
}
