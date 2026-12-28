//! Public acquisition and handoff, with no test-only injection into the loader.

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::modules::{Inputs, Limits, Prepared, Resource, Response, RootInputs, Status, prepare};

fn u(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

fn unit(url: &str, source: &str) -> Resource {
    Resource {
        canonical: u(url),
        aliases: vec![],
        response: Response::Source(u(source)),
    }
}

fn read(s: &str, resources: Vec<Resource>) -> Prepared {
    prepare(
        s,
        Inputs {
            resources,
            limits: Limits::standard(),
        },
        100,
    )
}

fn deferred(resource: Resource) -> Prepared {
    let p = read(
        "H(0) = 42\nH(n) = {\nopen 'm'\nn + Missing\n}\nH(0)",
        vec![resource],
    );
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    assert_eq!(p.pending().len(), 1);
    assert!(p.requests().is_empty());
    assert_eq!(p.root_inputs(), Some(RootInputs::Ready));
    p
}

fn next(p: Prepared) -> Prepared {
    let pending = p.pending();
    assert_eq!(pending.len(), 1);
    p.require(pending[0]).expect("the retained branch")
}

#[test]
fn an_anonymous_inference_refusal_names_the_module_and_its_first_import() {
    use katlang::{DiagnosticCode, Phase};

    let body = "T(v) = 0\nQ = 1 + {\n    L = { public x = R }\n    R = C\n    C = {\n        open L\n        public T = { public x = 1 }\n        x\n    }\n    R.T.x + 0\n}";
    let pending = read(
        "F(0) = 0\nF(n) = {\n    M = load('m')\n    n\n}\nF(0)",
        vec![unit("m", body)],
    );
    assert_eq!(pending.status(), Status::Admitted);
    assert!(pending.requests().is_empty());
    let direct = read("M = load('m')\nN = load('m')\n0", vec![unit("m", body)]);
    let nested = read(
        "0\nOuter = load('parent')",
        vec![unit("parent", "M = load('m')\n0"), unit("m", body)],
    );
    for (p, place) in [
        (read(body, vec![]), None),
        (direct, Some((1, 1, 2))),
        (nested, Some((2, 1, 6))),
        (next(pending), Some((3, 5, 6))),
    ] {
        let seen = p.diagnostics().unwrap();
        assert_eq!(seen.len(), 1, "{seen:?}");
        let d = &seen[0];
        assert_eq!(d.code, DiagnosticCode::SelfDependentInferredParameters);
        assert_eq!(d.phase, Phase::Detection);
        assert!(d.message.contains("'<anonymous>'"), "{d:?}");
        if let Some((line, first, last)) = place {
            assert_eq!(
                d.module.as_ref().map(|m| m.url.as_str()),
                Some("m"),
                "{d:?}"
            );
            let m = d.module.as_ref().unwrap();
            assert!(m.span.is_none() && m.message.is_none());
            assert!(d.message.starts_with("[while loading m] "), "{d:?}");
            let span = d.span.unwrap();
            assert_eq!((span.start.line, span.start.column), (line, first));
            assert_eq!((span.end.line, span.end.column), (line, last));
        } else {
            assert!(d.module.is_none() && d.span.is_none(), "{d:?}");
            assert!(d.message.starts_with("Cannot infer parameters"));
        }
    }
}

#[test]
fn an_opened_import_is_displayed_as_its_own_algorithm() {
    let p = read("open load('m')\n1", vec![unit("m", "missing")]);
    let list = p.diagnostics().unwrap();
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(
        list[0].message,
        "'{...}' cannot be opened because open providers must have an empty effective parameter list (found: missing)."
    );
}

#[test]
fn a_message_shows_only_the_start_of_a_long_url() {
    use katlang::DiagnosticCode::{UndeclaredIdentifier, UnreachableClauseAfterCatchAll};
    let start = "https://modules.example/";
    let long = format!("{start}{}.kat", "a".repeat(4100));
    let cut = format!("{start}{}...", "a".repeat(200 - start.len()));
    // The bound falls inside a character of two units.
    let wide = format!("{start}{}😀.kat", "a".repeat(199 - start.len()));
    let split = format!("{start}{}\\uD83D...", "a".repeat(199 - start.len()));
    for (url, visible) in [(&long, &cut), (&wide, &split)] {
        for (module, code, text) in [
            ("F() = typo\n0", UndeclaredIdentifier, "'typo'"),
            (
                "F(x) = 1\nF(0) = 2\n0",
                UnreachableClauseAfterCatchAll,
                "'F(x)'",
            ),
        ] {
            let mut resource = unit(url, module);
            resource.aliases.push(u("m"));
            let seen = read("open 'm'\n1", vec![resource]).diagnostics().unwrap();
            assert_eq!(seen.len(), 1, "{seen:?}");
            assert_eq!(seen[0].code, code);
            let message = &seen[0].message;
            let prefix = format!("[while loading {visible}] ");
            assert!(message.starts_with(&prefix), "{message}");
            assert!(message.contains(text), "{message}");
            assert_eq!(seen[0].module.as_ref().unwrap().url, *url);
        }
    }
}

#[test]
fn the_same_open_can_succeed_or_fail_only_at_selection() {
    let ok = next(deferred(unit("m", "public Missing = 42")));
    assert_eq!(ok.requests(), [u("m")]);
    assert!(ok.pending().is_empty());
    assert_eq!(ok.status(), Status::Admitted, "{:?}", ok.diagnostics());
    let refused = next(deferred(unit("m", "public Other = 42")));
    assert_eq!(refused.requests(), [u("m")]);
    assert_eq!(
        refused.status(),
        Status::Rejected,
        "{:?}",
        refused.diagnostics()
    );
    assert_eq!(refused.diagnostics().unwrap().len(), 1);
    assert!(refused.root_inputs().is_none());
}

#[test]
fn an_independent_error_is_fixed_even_in_an_unselected_clause() {
    let p = read(
        "H(0) = 42\nH(n) = {\nTmp = load('m')\nTmp + Missing\n}\nH(0)",
        vec![unit("m", "public Missing = 42")],
    );
    assert_eq!(p.status(), Status::Rejected);
    assert!(p.requests().is_empty());
    let selected = p.pending()[0];
    assert!(p.require(selected).is_none());
}

#[test]
fn mod10_dot_misses_and_bare_forwarding_keep_separate_verdicts() {
    use katlang::DiagnosticCode::{UndeclaredIdentifier, UnforwardableParameter};

    for (use_of_a, output, error) in [
        ("A.foo", "n", UndeclaredIdentifier),
        ("A", "Tmp + n", UnforwardableParameter),
    ] {
        for row in ["~x", "x~", "~x.f", "x + 1", "x"] {
            for outer in [false, true] {
                let binding = format!("A = {row}\n");
                let (before, inside) = if outer {
                    (binding.as_str(), "")
                } else {
                    ("", binding.as_str())
                };
                let source = format!(
                    "{before}H(0) = 42\nH(n) = {{\nTmp = load('m')\n{inside}G() = {use_of_a}\n{output}\n}}\nH(0)"
                );
                let p = read(&source, vec![unit("m", "public B = 1")]);
                assert!(p.requests().is_empty());
                let p = if row == "x" && use_of_a == "A" {
                    assert_eq!(p.status(), Status::Admitted, "{source}");
                    next(p)
                } else {
                    p
                };
                assert_eq!(p.status(), Status::Rejected, "{source}");
                let list = p.diagnostics().unwrap();
                // The path also infers its fallback f.
                let count = if row == "~x.f" && use_of_a == "A" {
                    2
                } else {
                    1
                };
                assert_eq!(list.len(), count, "{source}");
                assert!(list.iter().all(|d| d.code == error), "{source}");
            }
        }
    }
}

// MOD-10. A closed body's certain miss is fixed when the receiver's
// inferred input and structure and the absence of the fallback are fixed.
// Grace on the input changes none of those facts.
#[test]
fn mod10_fixed_miss_prevents_selection_even_without_grace() {
    use katlang::{DiagnosticCode, Phase};

    let url = "https://katlang.org/fixed-verdicts/a.kat";
    for row in ["x", "~x", "x~"] {
        for end in ["n", "Tmp + n"] {
            let source = format!(
                "H(0) = 42\nH(n) = {{\nTmp = load('{url}')\nA = {row}\nG() = A.foo\n{end}\n}}\nH(0)"
            );
            let p = read(&source, vec![unit(url, "public A = 1")]);
            assert_eq!(p.status(), Status::Rejected, "{source}");
            assert!(p.requests().is_empty());
            assert!(p.root_inputs().is_none());
            let list = p.diagnostics().unwrap();
            assert_eq!(list.len(), 1, "{source}");
            let d = &list[0];
            assert_eq!(d.code, DiagnosticCode::UndeclaredIdentifier);
            assert_eq!(d.phase, Phase::Detection);
            assert!(d.module.is_none());
            assert!(d.message.contains("foo(A)"), "{d:?}");
            let span = d.span.unwrap();
            assert_eq!((span.start.line, span.start.column), (5, 9));
            assert_eq!((span.end.line, span.end.column), (5, 12));
            let clause = p.pending()[0];
            assert!(p.require(clause).is_none());
        }
    }
}

#[test]
fn mod10_module_can_still_change_the_receiver_or_supply_the_fallback() {
    use katlang::DiagnosticCode::UndeclaredIdentifier;

    for (clause, supplied) in [
        // The open can turn A into a reference with a member.
        (
            "open 'm'\nA = x\nG() = A.foo",
            "public x = { public foo = 1 }",
        ),
        // A's signature is fixed outside G. Its miss is certain, but
        // the open in G can provide the extension.
        (
            "Tmp = load('m')\nA = x\nG() = {\nopen Tmp\nA.foo\n}",
            "public foo(v) = 1",
        ),
        // The name of the receiver is fixed. Its structure is not.
        ("Tmp = load('m')\nA = Tmp\nG() = A.foo", "public foo = 1"),
    ] {
        let source = format!("H(0) = 42\nH(n) = {{\n{clause}\nn\n}}\nH(0)");
        for (contents, expected) in [
            (supplied, Status::Admitted),
            ("public Other = 1", Status::Rejected),
        ] {
            let p = read(&source, vec![unit("m", contents)]);
            assert_eq!(
                p.status(),
                Status::Admitted,
                "{source} {:?}",
                p.diagnostics()
            );
            assert!(p.requests().is_empty());
            assert!(p.diagnostics().unwrap().is_empty());
            let p = next(p);
            assert_eq!(p.requests(), [u("m")]);
            assert_eq!(
                p.status(),
                expected,
                "{source} {contents} {:?}",
                p.diagnostics()
            );
            let list = p.diagnostics().unwrap();
            if expected == Status::Rejected {
                assert_eq!(list.len(), 1, "{source}");
                assert_eq!(list[0].code, UndeclaredIdentifier, "{source}");
            } else {
                assert!(list.is_empty());
            }
        }
    }
}

// MOD-10. An open in Y can change Outer even though the lookup from G
// does not visit Y. Y.X.foo either selects a member or infers an input.
#[test]
fn mod10_a_module_can_supply_an_enclosing_input_without_opening_it_in_the_reader() {
    use katlang::DiagnosticCode::UndeclaredIdentifier;

    for row in ["x", "~x", "x~"] {
        let source = format!(
            "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\nA = {row}\nOuter = {{\n\
             Y = {{ open 'm'\npublic X = k\n0 }}\n\
             G() = A.foo\nG() + Y.X.foo\n}}\nn\n}}\nH(0)"
        );
        for (contents, expected) in [
            ("public k = 5", Status::Admitted),
            ("public Other = 5", Status::Rejected),
        ] {
            let p = read(&source, vec![unit("m", contents)]);
            assert_eq!(
                p.status(),
                Status::Admitted,
                "{source} {:?}",
                p.diagnostics()
            );
            assert!(p.requests().is_empty());
            assert!(p.diagnostics().unwrap().is_empty());
            let p = next(p);
            assert_eq!(p.requests(), [u("m")]);
            assert_eq!(
                p.status(),
                expected,
                "{source} {contents} {:?}",
                p.diagnostics()
            );
            let list = p.diagnostics().unwrap();
            if expected == Status::Rejected {
                assert_eq!(list.len(), 1, "{source}");
                assert_eq!(list[0].code, UndeclaredIdentifier);
                assert!(list[0].message.contains("'foo'"));
            } else {
                assert!(list.is_empty());
            }
        }
    }
}

// An enclosing list can acquire a binding without any module open
// being visible to the reader. A new parameter even shadows two
// providers opened by the reader.
#[test]
fn mod10_check_the_owner_chain_before_reporting_a_missing_or_ambiguous_name() {
    use katlang::{DiagnosticCode, Phase};

    for (body, code) in [
        ("foo", DiagnosticCode::UndeclaredIdentifier),
        ("{ open U, V\nfoo }", DiagnosticCode::AmbiguousOpen),
        ("{ open U, V\nA.foo }", DiagnosticCode::AmbiguousOpen),
    ] {
        let source = format!(
            "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\nA = x\nU = {{ public foo = 2 }}\nV = {{ public foo = 3 }}\n\
             Outer = {{\nY = {{ open 'm'\npublic X = k\n0 }}\nG() = {body}\nG() + Y.X.foo\n}}\nn\n}}\nH(0)"
        );
        for contents in ["public k = 5", "public Other = 5"] {
            let p = read(&source, vec![unit("m", contents)]);
            assert_eq!(
                p.status(),
                Status::Admitted,
                "{source} {:?}",
                p.diagnostics()
            );
            assert!(p.requests().is_empty());
            assert!(p.diagnostics().unwrap().is_empty());
            let p = next(p);
            assert_eq!(p.requests(), [u("m")]);
            let list = p.diagnostics().unwrap();
            if contents == "public k = 5" {
                assert_eq!(p.status(), Status::Admitted, "{source} {list:?}");
                assert!(list.is_empty());
            } else {
                assert_eq!(p.status(), Status::Rejected, "{source} {list:?}");
                assert_eq!(list.len(), 1);
                assert_eq!(list[0].code, code, "{source} {list:?}");
                assert_eq!(list[0].phase, Phase::Detection);
            }
        }
    }
}

// An open beyond the deciding level cannot intervene. That level and
// its children cannot promote a name already supplied by both providers.
#[test]
fn mod10_a_more_distant_open_cannot_change_a_nearer_ambiguity() {
    use katlang::{DiagnosticCode, Phase};

    for row in ["X", "G() = X\nG()", "G() = 1.X\nG()"] {
        let source = format!(
            "A1 = {{ public X = 1 }}\nB1 = {{ public X = 2 }}\nH(0) = 42\nH(n) = {{\n\
             open 'm'\nC = {{\nopen A1, B1\n{row}\n}}\nC\n}}\nH(0)"
        );
        for contents in ["public A = 1", "public X = 3"] {
            let p = read(&source, vec![unit("m", contents)]);
            assert_eq!(p.status(), Status::Rejected, "{source}");
            assert!(p.requests().is_empty());
            let list = p.diagnostics().unwrap();
            assert_eq!(list.len(), 1, "{source} {list:?}");
            assert_eq!(list[0].phase, Phase::Detection);
            assert_eq!(list[0].code, DiagnosticCode::AmbiguousOpen);
        }
    }
}

// A different name in Outer can change between a member and an input.
// Its inferred list has no candidate for foo in any of its own rows.
#[test]
fn mod10_only_an_owner_with_a_use_of_the_name_can_acquire_it() {
    use katlang::{DiagnosticCode, Phase};

    for row in ["foo", "A.foo"] {
        let source = format!(
            "open P\nP = {{ public k = {{ public other = 1\n0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\nA = x\nOuter = {{\n\
             Y = {{ open 'm'\npublic X = k\n0 }}\nG() = {row}\nG() + Y.X.other\n}}\nn\n}}\nH(0)"
        );
        let p = read(&source, vec![unit("m", "public k = 5")]);
        assert_eq!(p.status(), Status::Rejected, "{source}");
        assert!(p.requests().is_empty());
        let list = p.diagnostics().unwrap();
        assert_eq!(list.len(), 1, "{source} {list:?}");
        assert_eq!(list[0].code, DiagnosticCode::UndeclaredIdentifier);
        assert!(list[0].message.contains("'foo'"));
        assert_eq!(list[0].phase, Phase::Detection);
    }
}

#[test]
fn mod10_fixed_bare_absence_survives_an_unrelated_module() {
    use katlang::{DiagnosticCode, Phase};

    for clause in [
        "Tmp = load('m')\nG() = foo",
        "Y = { open 'm'\n0 }\nG() = foo",
        "Tmp = load('m')\nOuter = { G() = foo\nx + 1 }",
    ] {
        let source = format!("H(0) = 42\nH(n) = {{\n{clause}\nn\n}}\nH(0)");
        let p = read(&source, vec![unit("m", "public foo = 3")]);
        assert_eq!(
            p.status(),
            Status::Rejected,
            "{source} {:?}",
            p.diagnostics()
        );
        assert!(p.requests().is_empty());
        let list = p.diagnostics().unwrap();
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].code, DiagnosticCode::UndeclaredIdentifier);
        assert_eq!(list[0].phase, Phase::Detection);
        assert!(list[0].message.contains("'foo'"));
    }
}

#[test]
fn mod10_a_changing_receiver_or_lookup_level_delays_a_dot_verdict() {
    use katlang::DiagnosticCode::{AmbiguousOpen, UnboundLoadReference};

    for (clause, code) in [
        ("A = Tmp\nG() = { open P, Q\nA.foo }", AmbiguousOpen),
        ("A = Tmp\nG() = A.load", UnboundLoadReference),
        ("A = x\nG() = { open P, Q, Tmp\nA.foo }", AmbiguousOpen),
    ] {
        let source = format!(
            "H(0) = 42\nH(n) = {{\nTmp = load('m')\nP = {{ public foo = 1 }}\n\
             Q = {{ public foo = 2 }}\n{clause}\nn\n}}\nH(0)"
        );
        let p = read(&source, vec![unit("m", "public Other = 1")]);
        assert_eq!(
            p.status(),
            Status::Admitted,
            "{source} {:?}",
            p.diagnostics()
        );
        assert!(p.requests().is_empty());
        let p = next(p);
        assert_eq!(
            p.status(),
            Status::Rejected,
            "{source} {:?}",
            p.diagnostics()
        );
        assert_eq!(p.requests(), [u("m")]);
        let list = p.diagnostics().unwrap();
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].code, code, "{source} {list:?}");
    }
}

#[test]
fn mod10_ambiguity_and_the_reserved_directive_on_a_fixed_dot_miss() {
    use katlang::DiagnosticCode::{AmbiguousOpen, UnboundLoadReference};

    for row in ["x", "~x", "x~"] {
        for (body, code) in [
            ("{ open P, Q\nA.foo }", AmbiguousOpen),
            ("A.load", UnboundLoadReference),
        ] {
            let source = format!(
                "H(0) = 42\nH(n) = {{\nTmp = load('m')\nP = {{ public foo = 1 }}\n\
                 Q = {{ public foo = 2 }}\nA = {row}\nG() = {body}\nn\n}}\nH(0)"
            );
            let p = read(&source, vec![unit("m", "public Other = 1")]);
            assert_eq!(
                p.status(),
                Status::Rejected,
                "{source} {:?}",
                p.diagnostics()
            );
            assert!(p.requests().is_empty());
            let list = p.diagnostics().unwrap();
            assert_eq!(list.len(), 1, "{source} {list:?}");
            assert_eq!(list[0].code, code, "{source} {list:?}");
        }
    }
}

#[test]
fn mod10_a_signature_alone_does_not_establish_a_missing_extension() {
    for clause in [
        "A = n\nG() = A.foo",
        "A = x\nfoo(v) = 1\nG() = A.foo",
        "A = { public foo = 1\nx }\nG() = A.foo",
    ] {
        let source = format!("H(0) = 42\nH(n) = {{\nTmp = load('m')\n{clause}\nn\n}}\nH(0)");
        let p = read(&source, vec![unit("m", "public Other = 1")]);
        assert_eq!(
            p.status(),
            Status::Admitted,
            "{source} {:?}",
            p.diagnostics()
        );
        assert!(p.requests().is_empty());
        let p = next(p);
        assert_eq!(p.requests(), [u("m")]);
        assert_eq!(
            p.status(),
            Status::Admitted,
            "{source} {:?}",
            p.diagnostics()
        );
    }
}

#[test]
fn mod10_only_the_unknown_receiver_is_fixed_while_the_miss_is_provisional() {
    use katlang::DiagnosticCode::UndeclaredIdentifier;

    let source = "H(0) = 42\nH(n) = {\nTmp = load('m')\nBox.R + R\n}\nH(0)";
    let p = read(source, vec![unit("m", "public Other = 1")]);
    assert_eq!(p.status(), Status::Rejected);
    assert!(p.requests().is_empty());
    let list = p.diagnostics().unwrap();
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(list[0].code, UndeclaredIdentifier);
    assert!(list[0].message.contains("'Box'"));
    let span = list[0].span.unwrap();
    assert_eq!(
        (span.start.line, span.start.column, span.end.column),
        (4, 1, 4)
    );
}

#[test]
fn a_cancelled_acquisition_is_terminal() {
    let p = next(deferred(Resource {
        canonical: u("m"),
        aliases: vec![],
        response: Response::Cancelled,
    }));
    assert_eq!(p.requests(), [u("m")]);
    assert_eq!(p.status(), Status::Cancelled);
    assert!(p.root_inputs().is_none());
}

#[test]
fn a_cached_splice_reuses_the_original_unit() {
    let p = read(
        "A = load('m')\nH(0) = 42\nH(n) = {\nopen 'm'\nn + Missing\n}\nH(0)",
        vec![unit("m", "public Missing = 42")],
    );
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    assert_eq!(p.requests(), [u("m")]);
    let selected = p.pending()[0];
    let resumed = next(p);
    assert_eq!(
        resumed.status(),
        Status::Admitted,
        "{:?}",
        resumed.diagnostics()
    );
    assert_eq!(resumed.requests(), [u("m")]);
    assert!(resumed.require(selected).is_none());
}

#[test]
fn cycle_can_close_on_a_hit_after_selection() {
    let p = read(
        "Root = load('a')\n0",
        vec![
            unit("a", "B = load('b')\n0"),
            unit("b", "H(0) = 42\nH(n) = {\nA = load('a')\nn\n}\nH(0)"),
        ],
    );
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    assert_eq!(p.requests(), [u("a"), u("b")]);
    let selected = next(p);
    assert_eq!(selected.requests(), [u("a"), u("b")]);
    assert_eq!(selected.status(), Status::Provisional);
    let diagnostics = selected.diagnostics().unwrap();
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, katlang::DiagnosticCode::LoadCycle);
}

#[test]
fn the_row_handoff_preserves_earlier_effects_and_failure_opportunities() {
    let p = read("tick()\n1 / 0\nx + y + x\nz", vec![]);
    assert_eq!(
        p.root_inputs(),
        Some(RootInputs::Before {
            row: 2,
            names: vec!["x".into(), "y".into()]
        })
    );
    let q = read("tick()\n1 / 0\nx + y + x\nz", vec![]);
    assert!(q.require(0).is_none());
}

/// A program that keeps a copy of a declaration from a waiting clause.
/// The program writes the clause, or a module that it imports does.
fn submission(member: &str, change: bool, fresh: bool, imported: bool) -> Prepared {
    let family = "F(0) = {\nopen 'm'\nP = { 5 }\nQ = { A + 1 }\nP + Q\n}\nF(n) = n";
    let mut resources = vec![unit("m", "public A = 10")];
    let source = if imported {
        resources.push(unit("lib", &format!("{family}\npublic R = F(0)")));
        "open 'lib'\nHolder = 0\nOther = { 6 }\nR".to_owned()
    } else {
        format!("Holder = 0\nOther = {{ 6 }}\n{family}\nF(0)")
    };
    let p = read(&source, resources);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    let clause = katlang::host::Instance(p.pending()[0]);
    let changes = [katlang::modules::CopyBlock {
        clause,
        member: u(member),
        holder: u("Holder"),
        output_from: change.then(|| u("Other")),
        opens_from: None,
        fresh,
    }];
    let app = p.submit_copies(&changes).unwrap();
    assert_eq!(app.status(), Status::Admitted);
    assert_eq!(app.requests().len(), usize::from(imported));
    assert_eq!(app.root_inputs(), None);
    app
}

// The difference of an algorithm names no position. The refusal stands at
// the load of the module that writes the clause, if there is one
// (DeclarationAdmissionJoiningBodyTests).
#[test]
fn the_host_copy_is_compared_only_where_its_original_joins() {
    use katlang::host::{Difference, Reason};
    for (member, imported) in [("P", false), ("Q", false), ("P", true), ("Q", true)] {
        let refused = next(submission(member, true, false, imported));
        assert_eq!(refused.requests().last(), Some(&u("m").as_slice()));
        let Status::AdmissionError(found) = refused.status() else {
            panic!("missing conflict for {member}: {:?}", refused.status())
        };
        let place = found
            .span
            .map(|s| [s.start.line, s.start.column, s.end.line, s.end.column]);
        assert_eq!(place, imported.then_some([1, 6, 1, 11]));
        let e = found.refusal;
        assert!(matches!(
            e.reason,
            Reason::Declaration {
                field: Difference::Output,
                ..
            }
        ));
        assert_eq!(e.range.is_some(), imported);
        assert_eq!(
            next(submission(member, false, false, imported)).status(),
            Status::Admitted
        );
        assert_eq!(
            next(submission(member, true, true, imported)).status(),
            Status::Admitted
        );
    }
}

// The clause replaces this declaration by the module. Nothing of its text
// joins, so no copy of it is compared.
#[test]
fn a_host_copy_of_an_import_is_not_compared() {
    let source = "Holder = 0\nOther = { 6 }\nF(0) = {\nM = load('m')\n5\n}\nF(n) = n\nF(0)";
    for (change, fresh) in [(true, false), (false, false), (true, true)] {
        let p = read(source, vec![unit("m", "42")]);
        let clause = katlang::host::Instance(p.pending()[0]);
        let app = p
            .submit_copies(&[katlang::modules::CopyBlock {
                clause,
                member: u("M"),
                holder: u("Holder"),
                output_from: change.then(|| u("Other")),
                opens_from: None,
                fresh,
            }])
            .unwrap();
        assert_eq!(app.status(), Status::Admitted);
        let joined = next(app);
        assert_eq!(joined.status(), Status::Admitted, "{change} {fresh}");
        assert_eq!(joined.requests(), [u("m")]);
        assert!(joined.pending().is_empty());
    }
}

// MalformedSourceLoadingDecisionTests.DeferredSelections_Controls, stopped
// after admission of the required body, before Probe or a KatLang row.
#[test]
fn deferred_selection_controls() {
    use katlang::DiagnosticCode::{ModuleNestingTooDeep, ReservedLoadBinding};
    use katlang::modules::{Operation, prepare_with_operations};
    let deep = format!("Deep = {}1{}\n1", "(".repeat(600), ")".repeat(600));
    for (name, body, expected) in [
        (
            "typo",
            "public A = 1\npublic B = 2\npublic C = (1, 2\nA",
            None,
        ),
        ("good", "public Value = 10\nValue", None),
        (
            "reserved",
            "public A = 1\npublic load = 5\nA",
            Some((ReservedLoadBinding, 51)),
        ),
        ("deep", deep.as_str(), Some((ModuleNestingTooDeep, 47))),
    ] {
        let url = format!("https://modules.example/{name}.kat");
        let row = if name == "typo" {
            "F(0) + Probe()"
        } else {
            "Probe() + F(1)"
        };
        let source = format!("F(0) = 42\nF(n) = {{\n  M = load('{url}')\n  M.Value + n\n}}\n{row}");
        let table = Inputs {
            resources: vec![unit(&url, body)],
            limits: Limits::standard(),
        };
        if name == "deep" {
            let native = next(prepare_with_operations(
                &source,
                Inputs {
                    resources: vec![unit(&url, body)],
                    limits: Limits::standard(),
                },
                100,
                katlang::modules::Profile::Native,
                &[Operation {
                    name: u("Probe"),
                    parameters: vec![],
                }],
            ));
            let seen = native.diagnostics().unwrap();
            assert_eq!(native.status(), Status::Rejected, "{seen:?}");
            assert_eq!(seen.len(), 1);
            assert_eq!(seen[0].code, katlang::DiagnosticCode::UndeclaredIdentifier);
        }
        let p = prepare_with_operations(
            &source,
            table,
            100,
            katlang::modules::Profile::Reference,
            &[Operation {
                name: u("Probe"),
                parameters: vec![],
            }],
        );
        assert_eq!(
            p.status(),
            Status::Admitted,
            "{name}: {:?}",
            p.diagnostics()
        );
        assert_eq!(p.root_inputs(), Some(RootInputs::Ready));
        assert!(p.requests().is_empty());
        assert_eq!(p.pending().len(), 1);
        if name == "typo" {
            continue;
        }
        let selected = next(p);
        assert_eq!(selected.requests(), [u(&url)]);
        let seen = selected.diagnostics().unwrap();
        if let Some((code, end)) = expected {
            assert_eq!(selected.status(), Status::Provisional);
            assert_eq!(seen.len(), 1);
            assert_eq!(seen[0].code, code);
            let span = seen[0].span.as_ref().unwrap();
            assert_eq!(
                (
                    span.start.line,
                    span.start.column,
                    span.end.line,
                    span.end.column
                ),
                (3, 7, 3, end)
            );
        } else {
            assert_eq!(selected.status(), Status::Admitted, "{seen:?}");
            assert!(seen.is_empty());
        }
    }
}

// Distinct names on a failed bare row retain their first written
// position even when two rows can share their omission list.
#[test]
fn forwarding_prefix_filters_each_callers_bindings_and_preserves_its_blame() {
    use katlang::DiagnosticCode::{DiagnosticCountExceeded, UnforwardableParameter};
    let text = "G(a,b,c,d,e,e) = a\nFirst(q) = G\nOuter(a,b) = {\n\
                Inner([a],b) = G\nAccepted(c,d,e) = G\n\
                Left(c,c,q) = G\nRight(d) = G\n1\n}\n1";
    let p = read(text, vec![]);
    let all = p.diagnostics().unwrap();
    let expected = [
        "a", "b", "c", "d", "e", "a", "c", "d", "e", "d", "e", "c", "e",
    ];
    assert_eq!(all.len(), expected.len(), "{all:?}");
    for (report, name) in all.iter().zip(expected) {
        assert_eq!(report.code, UnforwardableParameter);
        assert!(report.message.contains(&format!("'{name}'")), "{report:?}");
    }
    assert!(all[5].message.contains("in that form"));
    for limit in [1, 5, 6, 9, 10, 12, 13, 14] {
        let q = prepare(
            text,
            Inputs {
                resources: vec![],
                limits: Limits::standard(),
            },
            limit,
        );
        let visible = q.diagnostics().unwrap();
        let k = limit.min(all.len());
        assert_eq!(&visible[..k], &all[..k]);
        if k == all.len() {
            assert_eq!(visible.len(), k);
        } else {
            assert_eq!(visible.len(), k + 1);
            assert_eq!(visible[k].code, DiagnosticCountExceeded);
        }
    }
}

// A refusal is about the connected group. One module-dependent
// signature keeps the entire diagnostic until the clause is required.
#[test]
fn a_pending_signature_group_is_reported_as_one_decision() {
    use katlang::DiagnosticCode::SelfDependentInferredParameters;
    for depends in [true, false] {
        let term = if depends { " + Lib" } else { "" };
        let left = "L1 = Cap(Id(H1 + 0)).Algorithm\nH1 = L1.repeat(A0) + B + S\n";
        let right = format!("L2 = Cap(Id(H2 + 0)).Algorithm\nH2 = L2.repeat(A0) + B + S{term}\n");
        for (one, two) in [(left, right.as_str()), (right.as_str(), left)] {
            let source = format!(
                "Cap(meta op) = op\nId(v) = v\nC(a, *p) = a\nA0 = C + 0\nB(p) = p\n\
                F(0) = 42\nF(a) = {{\nLib = load('m')\nS = 1\n{one}{two}a\n}}\nF(0)"
            );
            let p = read(&source, vec![unit("m", "1")]);
            assert!(p.requests().is_empty());
            let refused = if depends {
                assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
                assert!(p.diagnostics().unwrap().is_empty());
                next(p)
            } else {
                p
            };
            assert_eq!(refused.status(), Status::Rejected);
            let reports = refused.diagnostics().unwrap();
            assert_eq!(reports.len(), 4, "{reports:?}");
            for r in reports {
                assert_eq!(r.code, SelfDependentInferredParameters);
            }
        }
    }
}
