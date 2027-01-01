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

// An occurrence is necessary for promotion, but a member that keeps
// its provider cannot introduce the same name as an input of Outer.
#[test]
fn mod10_fixed_members_do_not_postpone_absence_or_ambiguity() {
    use katlang::{DiagnosticCode, Phase};

    for a in ["x", "~x", "x~"] {
        for term in ["foo", "A.foo"] {
            for (opened, code) in [
                ("", DiagnosticCode::UndeclaredIdentifier),
                ("open U, V\n", DiagnosticCode::AmbiguousOpen),
            ] {
                let source = format!(
                    "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
                     H(0) = 42\nH(n) = {{\nA = {a}\nU = {{ public foo = 2 }}\nV = {{ public foo = 3 }}\n\
                     Outer = {{\nY = {{ open 'm'\npublic X = k\n0 }}\n\
                     G() = {{ {opened}{term} }}\nG() + P.k.foo + Y.X\n}}\nn\n}}\nH(0)"
                );
                let p = read(&source, vec![unit("m", "public k = 5")]);
                assert!(p.requests().is_empty());
                let list = p.diagnostics().unwrap();
                assert_eq!(p.status(), Status::Rejected, "{source} {list:?}");
                assert_eq!(list.len(), 1, "{source} {list:?}");
                assert_eq!(list[0].phase, Phase::Detection);
                assert_eq!(list[0].code, code, "{source} {list:?}");
            }
        }
    }
}

#[test]
fn mod10_a_fallback_can_establish_the_receivers_own_input() {
    use katlang::DiagnosticCode::{AmbiguousOpen, UnboundLoadReference, UndeclaredIdentifier};

    for row in ["D.bar", "D.bar.baz", "D.q", "Y.X.foo"] {
        for (reference, code) in [
            ("A.foo", UndeclaredIdentifier),
            ("{ open U, V\nA.foo }", AmbiguousOpen),
            ("A.load", UnboundLoadReference),
        ] {
            let pending = row == "Y.X.foo";
            let body = if pending {
                "Y = { open 'm'\npublic X = k\n0 }"
            } else {
                "Tmp = load('m')\nD = { public q = 1 }"
            };
            let source = format!(
                "open P\nP = {{ public k = {{ public foo = 1 }}\n0 }}\n\
                 H(0) = 42\nH(n) = {{\n{body}\nU = {{ public foo = 2 }}\nV = {{ public foo = 3 }}\n\
                 A = {row}\nG() = {reference}\nn\n}}\nH(0)"
            );
            let p = read(&source, vec![unit("m", "public Other = 5")]);
            assert!(p.requests().is_empty());
            let list = p.diagnostics().unwrap();
            // `D.q` shows before selection that `foo` is missing. The checks of
            // the two other names wait for the signature of `A`, as in C#.
            if pending || (row == "D.q" && code != UndeclaredIdentifier) {
                assert_eq!(p.status(), Status::Admitted, "{source} {list:?}");
                assert!(list.is_empty());
            } else {
                assert_eq!(p.status(), Status::Rejected, "{source} {list:?}");
                assert_eq!(list.len(), 1);
                assert_eq!(list[0].code, code, "{source}");
            }
        }
    }
}

#[test]
fn mod10_an_intrinsic_miss_cannot_give_the_owner_a_parameter() {
    use katlang::DiagnosticCode::{AmbiguousOpen, InvalidGraceMarker, UndeclaredIdentifier};

    for name in ["string", "Algorithm", "Invoke", "Arguments"] {
        for (target, code) in [
            (name.to_owned(), UndeclaredIdentifier),
            (format!("{{ open U, V\n{name} }}"), AmbiguousOpen),
            (format!("~{name}"), InvalidGraceMarker),
        ] {
            let source = format!(
                "open P\nP = {{ public k = {{ public foo = 1 }}\n0 }}\n\
                 H(0) = 42\nH(n) = {{\nU = {{ public {name} = 2 }}\nV = {{ public {name} = 3 }}\n\
                 Outer = {{\nY = {{ open 'm'\npublic X = k\n0 }}\n\
                 G() = {target}\nG() + Y.X.{name}\n}}\nn\n}}\nH(0)"
            );
            let p = read(&source, vec![unit("m", "public Other = 5")]);
            assert!(p.requests().is_empty());
            let list = p.diagnostics().unwrap();
            assert_eq!(p.status(), Status::Rejected, "{source} {list:?}");
            if code == InvalidGraceMarker {
                assert_eq!(list.len(), 2, "{source} {list:?}");
                assert_eq!(list[0].code, UndeclaredIdentifier);
                assert_eq!(list[1].code, InvalidGraceMarker);
            } else {
                assert_eq!(list.len(), 1, "{source} {list:?}");
                assert_eq!(list[0].code, code, "{source}");
            }
        }
    }
}

#[test]
fn mod10_one_certain_miss_can_keep_an_inferred_parameter() {
    use katlang::DiagnosticCode::{AmbiguousOpen, UndeclaredIdentifier};

    for row in ["x", "~x", "x~"] {
        for term in ["foo", "5.foo"] {
            for (head, code) in [
                ("S() = {", UndeclaredIdentifier),
                ("S = { open P, Q", AmbiguousOpen),
            ] {
                for (other, certain) in [(" + A.k", true), ("", false)] {
                    let source = format!(
                        "F(0) = 42\nF(a) = {{\nA = {row}\nP = {{ public foo = 1 }}\nQ = {{ public foo = 2 }}\n\
                         L = {{\nN = {{\n{head}\n{term}\n}}\nk.foo\n}}\n\
                         Lib.k{other}\n}}\nLib = load('m')\n0\n}}\nF(0)"
                    );
                    for module in ["public k = { public foo = 5 }", "public Other = 5"] {
                        let p = read(&source, vec![unit("m", module)]);
                        assert!(p.requests().is_empty());
                        let list = p.diagnostics().unwrap();
                        if certain {
                            assert_eq!(p.status(), Status::Rejected, "{source} {list:?}");
                            assert_eq!(list.len(), 1, "{source} {list:?}");
                            assert_eq!(list[0].code, code, "{source}");
                        } else {
                            assert_eq!(p.status(), Status::Admitted, "{source} {list:?}");
                            assert!(list.is_empty());
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn mod10_another_open_can_keep_the_farther_list_from_gaining_a_name() {
    use katlang::DiagnosticCode::AmbiguousOpen;

    for target in ["Known", "Stable"] {
        for term in ["foo", "A.foo"] {
            let source = format!(
                "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
                 H(0) = 42\nH(n) = {{\nA = x\nU = {{ public foo = 2 }}\nV = {{ public foo = 3 }}\n\
                 Known = {{ public foo = 1 }}\nStable = Known\nOuter = {{\nopen {target}\n\
                 Y = {{ open 'm'\npublic X = k\n0 }}\nG() = {{ open U, V\n{term} }}\n\
                 G() + foo + Y.X.foo\n}}\nn\n}}\nH(0)"
            );
            let p = read(&source, vec![unit("m", "public k = 5")]);
            assert!(p.requests().is_empty());
            let list = p.diagnostics().unwrap();
            assert_eq!(p.status(), Status::Rejected, "{source} {list:?}");
            assert_eq!(list.len(), 1, "{source} {list:?}");
            assert_eq!(list[0].code, AmbiguousOpen);
        }
    }
}

// MOD-10, first certain use. An uncertain fallback cannot reserve
// a place in the report, decide its wording or consume the limit.
#[test]
fn mod10_first_certain_use_sets_the_site_message_and_order() {
    use katlang::DiagnosticCode::{DiagnosticCountExceeded, UndeclaredIdentifier};
    use katlang::Phase;
    for (member, body, hit, miss) in [
        (
            "foo",
            "open 'm'\n        public X = k",
            "public unrelated = 1",
            "public k = 5",
        ),
        (
            "bar",
            "open 'm'\n        public X = k",
            "public k = { public foo = 7 }",
            "public unrelated = 1",
        ),
        (
            "bar",
            "public Z = 1\n        public X = load('m')",
            "public foo = 7",
            "public unrelated = 1",
        ),
    ] {
        for (row, column, fallback, missing) in [
            ("Y.X.foo + foo", 15, false, None),
            ("foo + Y.X.foo", 5, false, None),
            ("Y.X.foo + Y.X.foo + foo", 25, false, None),
            ("Y.X.foo + 5.foo + foo", 17, true, None),
            ("Y.X.foo(foo)", 13, false, None),
            ("Y.X.foo + missing + foo", 25, false, Some(15)),
            ("missing + Y.X.foo + foo", 25, false, Some(5)),
        ] {
            for source in [hit, miss] {
                for call in [0, 1] {
                    let text = format!(
                        "open {{ public k = {{ public {member} = 1 }} }}\nH(0) = 42\nH(n) = {{\n    Y = {{\n        {body}\n    }}\n    {row}\n}}\nH({call})"
                    );
                    let p = read(&text, vec![unit("m", source)]);
                    assert_eq!(p.status(), Status::Rejected, "{text}");
                    assert!(p.requests().is_empty());
                    let reports = p.diagnostics().unwrap();
                    assert_eq!(
                        reports.len(),
                        1 + usize::from(missing.is_some()),
                        "{text} {reports:?}"
                    );
                    for d in &reports {
                        assert_eq!(d.code, UndeclaredIdentifier);
                        assert_eq!(d.phase, Phase::Detection);
                        assert_eq!(d.span.unwrap().start.line, 8);
                    }
                    if let Some(first) = missing {
                        assert_eq!(reports[0].span.unwrap().start.column, first);
                        assert!(reports[0].message.contains("'missing'"));
                        let q = prepare(
                            &text,
                            Inputs {
                                resources: vec![unit("m", source)],
                                limits: Limits::standard(),
                            },
                            1,
                        );
                        let kept = q.diagnostics().unwrap();
                        assert!(q.requests().is_empty());
                        assert_eq!(kept.len(), 2);
                        assert_eq!(kept[0], reports[0]);
                        assert_eq!(kept[1].code, DiagnosticCountExceeded);
                    }
                    let d = reports.last().unwrap();
                    assert_eq!(d.span.unwrap().start.column, column, "{text} {d:?}");
                    assert_eq!(d.span.unwrap().end.column, column + 3);
                    assert!(d.message.contains("'foo'"));
                    assert_eq!(d.message.contains("foo(5)"), fallback, "{d:?}");
                    assert!(!d.message.contains("Y.X"), "{d:?}");
                }
            }
        }
    }
}

#[test]
fn mod10_computed_receivers_and_fixed_paths_keep_the_first_miss() {
    use katlang::DiagnosticCode::UndeclaredIdentifier;
    for (body, row) in [
        ("T = load('m')", "(T + 1).foo"),
        ("T = load('m')\nA(a) = a", "A(T).foo"),
        ("T = load('m')", "[T, 2][0].foo"),
        ("T = load('m')", "T.foo(1).foo"),
        ("T = load('m')\nA = 5", "A.string.foo"),
        ("Y = { open 'm'\npublic X = 5\n0 }", "Y.X.foo"),
        ("T = load('m')\nA = B\nB = A", "A.foo"),
    ] {
        let text = format!("H(0) = 42\nH(n) = {{\n{body}\n{row} + foo\n}}\nH(0)");
        let p = read(&text, vec![unit("m", "public foo(a) = a")]);
        assert_eq!(p.status(), Status::Rejected, "{text}");
        assert!(p.requests().is_empty());
        let reports = p.diagnostics().unwrap();
        assert_eq!(reports.len(), 1, "{text} {reports:?}");
        let d = &reports[0];
        assert_eq!(d.code, UndeclaredIdentifier);
        assert_eq!(d.span.unwrap().start.column, row.len() - 2, "{text} {d:?}");
    }
}

#[test]
fn mod10_a_closed_marker_waits_for_the_reason_its_name_is_bound() {
    use katlang::DiagnosticCode::InvalidGraceMarker;

    let source = "open P\nP = { public k = { public foo = 1\n0 }\n0 }\n\
        H(0) = 42\nH(n) = {\nOuter = {\nY = { open 'm'\npublic X = k\n0 }\n\
        G() = ~foo\nG() + Y.X.foo\n}\nn\n}\nH(0)";
    for contents in ["public k = 5", "public Other = 5"] {
        let p = read(source, vec![unit("m", contents)]);
        assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
        assert!(p.requests().is_empty());
        let p = next(p);
        assert_eq!(p.requests(), [u("m")]);
        assert_eq!(p.status(), Status::Rejected);
        assert!(
            p.diagnostics()
                .unwrap()
                .iter()
                .any(|d| d.code == InvalidGraceMarker)
        );
    }
}

#[test]
fn mod10_grace_waits_when_only_a_module_can_supply_the_name() {
    use katlang::DiagnosticCode::{InvalidGraceMarker, UndeclaredIdentifier};
    for marker in ["~foo", "foo~"] {
        let source = format!(
            "H(0) = 42\nH(n) = {{\nOuter = {{\nopen 'm'\n\
             G() = {{\n{marker}\n}}\nG()\n}}\nn\n}}\nH(0)"
        );
        for (contents, absent) in [("public Other = 5", true), ("public foo = 5", false)] {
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
            assert_eq!(p.status(), Status::Rejected);
            let list = p.diagnostics().unwrap();
            assert_eq!(list.len(), if absent { 2 } else { 1 }, "{source} {list:?}");
            let reason = if absent {
                assert!(list.iter().any(|d| d.code == UndeclaredIdentifier));
                "explicit parameter list"
            } else {
                "already resolves to an opened property"
            };
            let grace = list.iter().find(|d| d.code == InvalidGraceMarker).unwrap();
            assert!(grace.message.contains(reason), "{source} {grace:?}");
        }
    }
}

#[test]
fn mod10_grace_on_a_fallback_still_checks_the_receiver() {
    use katlang::DiagnosticCode::InvalidGraceMarker;
    for (definition, variable) in [
        ("A = x", false),
        ("A = ~x", false),
        ("A = x~", false),
        ("A = Y.X", true),
    ] {
        let source = format!(
            "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\nU = {{ public foo = 2 }}\nOuter = {{\n\
             Y = {{ open 'm'\npublic X = k\n0 }}\n{definition}\n\
             G() = {{ open U\nA.~foo\n}}\nG()\n}}\nn\n}}\nH(0)"
        );
        for module in ["public k = 5", "public Other = 5"] {
            let p = read(&source, vec![unit("m", module)]);
            assert!(p.requests().is_empty());
            let p = if variable {
                assert_eq!(
                    p.status(),
                    Status::Admitted,
                    "{source} {:?}",
                    p.diagnostics()
                );
                let selected = next(p);
                assert_eq!(selected.requests(), [u("m")]);
                selected
            } else {
                p
            };
            assert_eq!(
                p.status(),
                Status::Rejected,
                "{source} {:?}",
                p.diagnostics()
            );
            let list = p.diagnostics().unwrap();
            assert_eq!(list.len(), 1, "{source} {list:?}");
            assert_eq!(list[0].code, InvalidGraceMarker);
            let reason = if variable && module == "public Other = 5" {
                "always resolves structurally"
            } else {
                "already resolves to an opened property"
            };
            assert!(list[0].message.contains(reason), "{source} {:?}", list[0]);
        }
    }
}

#[test]
fn mod10_grace_names_the_binding_only_when_the_reason_is_fixed() {
    use katlang::DiagnosticCode::InvalidGraceMarker;
    let opened = "it already resolves to an opened property";
    let parameter = "it already resolves to a parameter of an enclosing algorithm";
    let y = "Y = { open 'm'\npublic X = k\n0 }\n";
    for marker in ["~foo", "foo~"] {
        for (outer, open, row, variable, k) in [
            (y, "open U", "G() + Y.X.foo", true, true),
            (y, "open U", "G() + P.k.foo", false, true),
            ("open 'm'\n", "open U", "G()", false, false),
            ("open U\n", "open 'm'", "G()", false, false),
            ("", "open U, 'm'", "G()", false, false),
        ] {
            let source = format!(
                "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
                 H(0) = 42\nH(n) = {{\nU = {{ public foo = 2 }}\nOuter = {{\n\
                 {outer}G() = {{ {open}\n{marker}\n}}\n{row}\n}}\nn\n}}\nH(0)"
            );
            let hit = if k { "public k = 5" } else { "public foo = 5" };
            for module in [hit, "public Other = 5"] {
                let p = read(&source, vec![unit("m", module)]);
                assert!(p.requests().is_empty());
                let p = if variable {
                    assert_eq!(
                        p.status(),
                        Status::Admitted,
                        "{source} {:?}",
                        p.diagnostics()
                    );
                    assert!(p.diagnostics().unwrap().is_empty());
                    let selected = next(p);
                    assert_eq!(selected.requests(), [u("m")]);
                    selected
                } else {
                    assert_eq!(
                        p.status(),
                        Status::Rejected,
                        "{source} {:?}",
                        p.diagnostics()
                    );
                    assert_eq!(p.pending().len(), 1);
                    p
                };
                assert_eq!(p.status(), Status::Rejected);
                let list = p.diagnostics().unwrap();
                assert_eq!(list.len(), 1, "{source} {list:?}");
                let d = &list[0];
                assert_eq!(d.code, InvalidGraceMarker);
                let reason = if variable && module == hit {
                    parameter
                } else {
                    opened
                };
                assert!(d.message.contains(reason), "{source} {module} {d:?}");
                let span = d.span.unwrap();
                let line = source.lines().position(|s| s == marker).unwrap() + 1;
                assert_eq!((span.start.line, span.start.column), (line, 1));
                assert_eq!((span.end.line, span.end.column), (line, 5));
                if !variable {
                    let clause = p.pending()[0];
                    assert!(p.require(clause).is_none());
                }
            }
        }
    }
}

#[test]
fn mod10_an_enclosing_input_can_stay_bound_when_its_neighbors_change() {
    use katlang::DiagnosticCode::InvalidGraceMarker;
    for marker in ["~foo", "foo~"] {
        let source = format!(
            "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\nU = {{ public foo = 2 }}\nOuter = {{\n\
             Y = {{ open 'm'\npublic X = k\n0 }}\nG() = {{ open U\n{marker}\n}}\n\
             G() + Y.X.bar + foo\n}}\nn\n}}\nH(0)"
        );
        for contents in ["public k = 5", "public k = { public bar = 3 }"] {
            let p = read(&source, vec![unit("m", contents)]);
            assert_eq!(
                p.status(),
                Status::Rejected,
                "{source} {:?}",
                p.diagnostics()
            );
            assert!(p.requests().is_empty());
            let list = p.diagnostics().unwrap();
            assert_eq!(list.len(), 1, "{source} {list:?}");
            assert_eq!(list[0].code, InvalidGraceMarker);
            assert!(
                list[0]
                    .message
                    .contains("parameter of an enclosing algorithm")
            );
        }
    }
}

// Either provider supplies an opened property. Looking through the
// invalid marker would make G capture F's p through Z.
#[test]
fn mod10_a_fixed_opened_marker_does_not_expose_a_reference() {
    use katlang::DiagnosticCode::{InvalidGraceMarker, LocalOnlyProperty};

    for clause in [
        "open 'm'\nA = ~Z\nA + 1",
        "H = { open { open L, 'm'\nL = { public Z(p) = p * 2 }\npublic A = ~Z }\nA + 1 }\nH",
    ] {
        for call in [0, 1] {
            let source = format!(
                "Lib = {{ public Z(p) = p * 2 }}\nF(p) = {{\nopen Lib\n\
                 public G(0) = 1\npublic G(n) = {{\n{clause}\n}}\n0\n}}\nF.G({call})"
            );
            for marked in [source.clone(), source.replace("~Z", "Z~")] {
                let p = read(&marked, vec![unit("m", "public Q = 1")]);
                assert!(p.requests().is_empty());
                assert_eq!(
                    p.status(),
                    Status::Rejected,
                    "{marked} {:?}",
                    p.diagnostics()
                );
                let list = p.diagnostics().unwrap();
                assert_eq!(list.len(), 1, "{marked} {list:?}");
                assert_eq!(list[0].code, InvalidGraceMarker);
                assert!(list[0].message.contains("an opened property"));
            }
            let other = read(&source.replace('~', " "), vec![unit("m", "public Q = 1")]);
            assert_eq!(other.status(), Status::Rejected);
            assert!(other.requests().is_empty());
            let list = other.diagnostics().unwrap();
            assert_eq!(list.len(), 1, "{source} {list:?}");
            assert_eq!(list[0].code, LocalOnlyProperty);
        }
    }
}

#[test]
fn a_valid_marker_can_end_an_otherwise_circular_reference() {
    use katlang::DiagnosticCode::SelfDependentInferredParameters;

    for row in ["~b", "b~"] {
        let body = format!("R = C1\nC1 = {{\nb = 1\nCb\n}}\nCb = {row}\nR.b");
        for text in [body.clone(), format!("{{\n{body}\n}}")] {
            let p = read(&text, vec![]);
            assert_eq!(p.status(), Status::Admitted, "{text} {:?}", p.diagnostics());
            let other = read(&text.replace('~', " "), vec![]);
            assert_eq!(other.status(), Status::Rejected);
            let list = other.diagnostics().unwrap();
            assert_eq!(list.len(), 2);
            assert!(
                list.iter()
                    .all(|d| d.code == SelfDependentInferredParameters)
            );
        }
        let source = format!("G(0) = 1\nG(n) = {{\nopen 'm'\nH = {{\n{body}\n}}\nH\n}}\nG(1)");
        let p = read(&source, vec![unit("m", "public Q = 1")]);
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
fn mod10_only_the_provisional_use_waits() {
    use katlang::DiagnosticCode::UndeclaredIdentifier;
    for (row, want) in [
        ("Box.R", vec![("Box", 1)]),
        ("Box.R + R", vec![("Box", 1), ("R", 9)]),
        ("R + Box.R", vec![("R", 1), ("Box", 5)]),
        ("T.foo + foo", vec![("foo", 9)]),
        ("T.string.foo + foo", vec![("foo", 16)]),
        ("n.foo + foo", vec![("foo", 9)]),
    ] {
        let source = format!("H(0) = 42\nH(n) = {{\nT = load('m')\n{row}\n}}\nH(0)");
        let p = read(&source, vec![unit("m", "public Other = 1")]);
        assert_eq!(p.status(), Status::Rejected, "{row}");
        assert!(p.requests().is_empty());
        let list = p.diagnostics().unwrap();
        assert_eq!(list.len(), want.len(), "{row} {list:?}");
        for (d, (name, col)) in list.iter().zip(want) {
            assert_eq!(d.code, UndeclaredIdentifier);
            assert!(d.message.contains(&format!("'{name}'")), "{row} {d:?}");
            let span = d.span.unwrap();
            assert_eq!(
                (span.start.line, span.start.column, span.end.column),
                (4, col, col + name.len()),
                "{row} {d:?}"
            );
        }
    }
}

#[test]
fn mod10_a_load_itself_can_still_provide_the_member() {
    for row in [
        "T.foo",
        "T.string.foo",
        "load('m').foo",
        "load('m').string.foo",
    ] {
        let text = format!("H(0) = 42\nH(n) = {{\nT = load('m')\n{row}\n}}\nH(0)");
        for m in [
            "public Other = 1",
            "public foo = 1\npublic string = { public foo = 2 }",
        ] {
            let p = read(&text, vec![unit("m", m)]);
            assert_eq!(p.status(), Status::Admitted, "{text} {:?}", p.diagnostics());
            assert!(p.diagnostics().unwrap().is_empty());
            assert!(p.requests().is_empty());
            let q = next(p);
            assert_eq!(q.requests(), [u("m")]);
            if m.starts_with("public Other") {
                assert_eq!(q.status(), Status::Rejected, "{text}");
                assert_eq!(
                    q.diagnostics().unwrap()[0].code,
                    katlang::DiagnosticCode::UndeclaredIdentifier
                );
            } else {
                assert_eq!(q.status(), Status::Admitted, "{text} {:?}", q.diagnostics());
            }
        }
    }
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
