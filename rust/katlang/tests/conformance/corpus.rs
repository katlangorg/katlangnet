//! Discovery rules for the [portable schema v3 corpus][spec].
//!
//! [spec]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/conformance/README.md#running-the-cases

use serde_json::Value as Json;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub(super) struct Feature {
    pub file: String,
    pub cases: Vec<Json>,
}

pub(super) fn optional<'a>(item: &'a Json, field: &str) -> &'a [Json] {
    item.get(field)
        .map_or(&[], |items| items.as_array().unwrap().as_slice())
}

pub(super) fn text<'a>(item: &'a Json, key: &str) -> &'a str {
    item[key]
        .as_str()
        .unwrap_or_else(|| panic!("expected text at {key} in {item}"))
}

fn read(path: &Path) -> Json {
    let source = fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&source).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn check_file_list(root: &Path, manifest: &Json) -> Vec<String> {
    assert_eq!(manifest["schemaVersion"], 3);
    let mut found = BTreeSet::new();
    for entry in fs::read_dir(root.join("features")).unwrap() {
        let entry = entry.unwrap();
        assert!(entry.file_type().unwrap().is_file(), "{entry:?}");
        let file = entry.file_name().into_string().unwrap();
        if file.ends_with(".json") {
            found.insert(format!("features/{file}"));
        }
    }
    let mut files = Vec::new();
    for name in manifest["files"].as_array().unwrap() {
        let file = name.as_str().unwrap();
        assert!(found.remove(file), "missing or repeated feature {file}");
        files.push(file.to_owned());
    }
    assert!(found.is_empty(), "unlisted feature files {found:?}");
    assert!(!files.is_empty(), "empty corpus");
    files
}

fn places(check: &Json, key: &str) -> Option<u64> {
    check
        .get(key)
        .filter(|v| !v.is_null())
        .map(|v| v.as_u64().unwrap())
}

fn validate(case: &Json, manifest: &Json, ids: &mut BTreeSet<String>) {
    let id = text(case, "id");
    assert!(
        id.split('-').all(|part| !part.is_empty()
            && part
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())),
        "{id}"
    );
    assert!(ids.insert(id.to_owned()), "duplicate case {id}");
    assert!(
        manifest["categories"]
            .as_array()
            .unwrap()
            .contains(&case["category"]),
        "{id}"
    );
    text(case, "source");
    match text(case, "outcome") {
        "Evaluates" => {
            text(case, "expectedRaw");
            assert!(case["expectedEmittedCount"].is_u64(), "{id}");
        }
        "ParseError" => {
            text(case, "expectedDiagnosticCode");
            if let Some(fragment) = case.get("expectedParseDiagnosticFragment") {
                assert!(fragment.is_string(), "{id}");
            }
        }
        "EvalError" => {
            text(case, "expectedErrorCategory");
            if let Some(payload) = case.get("expectedErrorPayload") {
                text(payload, "kind");
                assert!(
                    payload["names"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(Json::is_string),
                    "{id}"
                );
                assert!(
                    payload["counts"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(Json::is_u64),
                    "{id}"
                );
            }
        }
        other => panic!("unknown outcome {other} at {id}"),
    }
    let mut seen = BTreeSet::new();
    for display in optional(case, "displayChecks") {
        assert_eq!(case["outcome"], "Evaluates", "{id}");
        text(display, "text");
        let key = (
            places(display, "minDecimalPlaces"),
            places(display, "maxDecimalPlaces"),
        );
        assert!(seen.insert(key), "duplicate display settings at {id}");
    }
    if let Some(cache) = case.get("expectedCachePublications") {
        assert!(
            cache.as_object().unwrap().values().all(Json::is_u64),
            "{id}"
        );
    }
    for probe in optional(case, "probes") {
        text(probe, "source");
        text(probe, "expectedNeutral");
    }
}

pub(super) fn discover() -> Vec<Feature> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let manifest = read(&root.join("cases.json"));
    let files = check_file_list(&root, &manifest);
    let mut ids = BTreeSet::new();
    let mut corpus = Vec::new();
    for file in files {
        let Json::Array(cases) = read(&root.join(&file)) else {
            panic!("expected case array in {file}");
        };
        assert!(!cases.is_empty(), "empty feature {file}");
        for case in &cases {
            validate(case, &manifest, &mut ids);
        }
        corpus.push(Feature { file, cases });
    }
    corpus
}
