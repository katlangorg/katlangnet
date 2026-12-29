//! Structural selection and inferred names at the actual source boundary.
//! [Rule](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-resolution-model-in-one-place)

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::budget::{Policy, Stop};
use katlang_kernel::graph::{Instance, Name, Spelling};
use katlang_kernel::reports::{Reason, detection};
use katlang_kernel::structure::{Endpoint, Miss, Namespace, Open, Resolution, Route};
use katlang_kernel::{Analysis, Profile, analyze, with_policy};

fn input(source: &str) -> Analysis {
    let a = analyze(
        &source.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Native,
    );
    assert!(!a.document.diagnostics.blocked(), "{source}");
    assert!(a.meter.failure.is_none() && a.facts.settled, "{source}");
    a
}

fn name(a: &Analysis, text: &str) -> Name {
    Name(
        a.program
            .names
            .words
            .iter()
            .position(
                |w| matches!(w,Spelling::Text(s) if s.iter().copied().eq(text.encode_utf16())),
            )
            .unwrap(),
    )
}

fn property(a: &Analysis, at: Instance, text: &str) -> Instance {
    a.program
        .property(a.scopes.member(at, name(a, text)).unwrap())
        .body
}

fn own(a: &Analysis, id: Instance) -> Vec<String> {
    a.facts
        .summary(id)
        .inputs
        .iter()
        .map(|p| {
            let Spelling::Text(s) = &a.program.names.words[p.name.0] else {
                panic!()
            };
            String::from_utf16(s).unwrap()
        })
        .collect()
}

#[test]
fn receiver_first_and_owner_local_grace() {
    for (formula, expected) in [
        ("a.t(b)", vec!["a", "t", "b"]),
        ("t(a,b)", vec!["t", "a", "b"]),
        ("a~.t", vec!["t", "a"]),
        ("a.~t", vec!["t", "a"]),
        ("~a * 100 + b * 10 + ~~c", vec!["a", "c", "b"]),
        ("a * 100 + b~ * 10 + ~~c", vec!["c", "a", "b"]),
        ("a~ * 100 + b * 10 + ~c", vec!["b", "c", "a"]),
        ("a + ~a + a~ + b", vec!["a", "b"]),
        ("a.string", vec!["a"]),
    ] {
        let a = input(&format!("K = {formula}\n0"));
        let k = property(&a, a.root.unwrap(), "K");
        assert_eq!(own(&a, k), expected, "{formula}");
    }
}

#[test]
fn preexisting_and_inferred_receivers_are_different() {
    let a = input("F(b) = { P = b\nA = P.G\nB = { P }\nX = B.G\nA }\nK = b.G\n0");
    let r = a.root.unwrap();
    let f = property(&a, r, "F");
    let alias = property(&a, f, "A");
    assert!(own(&a, alias).is_empty());
    assert!(matches!(
        a.facts.summary(alias).endpoint,
        Endpoint::Runtime(_)
    ));
    assert_eq!(own(&a, property(&a, f, "X")), ["G"]);
    assert_eq!(own(&a, property(&a, r, "K")), ["b", "G"]);
}

#[test]
fn fallback_and_declared_member() {
    let a = input("S = { Q=1 }\nG(p) = p.X\nH(p) = 5.X\nS.Q");
    let root = a.root.unwrap();
    for (s, must) in [("G", false), ("H", true)] {
        let id = property(&a, root, s);
        let expr = a.program.only(a.program.body(id).output).unwrap();
        let Route::Extension(miss) = a.facts.reference(a.map.source(expr).unwrap()).route else {
            panic!()
        };
        assert_eq!(matches!(miss, Miss::Always), must);
    }
    let expr = a.program.only(a.program.body(root).output).unwrap();
    assert!(matches!(
        a.facts.reference(a.map.source(expr).unwrap()).route,
        Route::Declared(_)
    ));
    assert!(own(&a, root).is_empty());
}

#[test]
fn reference_and_carrier_are_distinct_providers() {
    let a = input("open A, S, B\nS = { public Q = 1 }\nA = S\nB = { S }\nQ");
    let r = a.root.unwrap();
    let s = property(&a, r, "S");
    let b = property(&a, r, "B");
    let providers = &a.facts.summary(r).providers;
    assert_eq!(
        providers.iter().map(|p| p.key.0).collect::<Vec<_>>(),
        [s.0, b.0]
    );
    assert!(matches!(a.facts.summary(b).endpoint,Endpoint::Body(id) if id.0==s.0));
    assert!(matches!(a.facts.summary(b).surface,Namespace::Known(id) if id.0==b.0));
    let row = a.program.only(a.program.body(r).output).unwrap();
    assert!(
        matches!(a.facts.reference(a.map.source(row).unwrap()).resolution,Resolution::Opened(_,m) if a.program.property(m).owner.0==s.0)
    );
}

#[test]
fn an_ineffective_marker_on_a_path_keeps_the_direct_provider() {
    for row in ["Lib.Sub", "Lib~.Sub", "~Lib.Sub"] {
        let text = format!(
            "Lib = {{ public Sub = {{ public X = 5 }} }}\nA = {row}\nUse() = {{ open A\nX }}\nUse()"
        );
        let a = input(&text);
        let root = a.root.unwrap();
        let wanted = property(&a, property(&a, root, "Lib"), "Sub");
        let reader = property(&a, root, "Use");
        let providers = &a.facts.summary(reader).providers;
        assert_eq!(
            providers.iter().map(|p| p.key.0).collect::<Vec<_>>(),
            [wanted.0],
            "{text}"
        );
        assert_eq!(a.reports.errors, row.matches('~').count(), "{text}");
    }
}

#[test]
fn public_open_steps_and_distinct_providers() {
    let a = input(
        "open A.P, B, C\nA = { P = { public X = 1 } }\nB = { public Q = 2 }\nC = { public Q = 2 }\nQ",
    );
    let r = a.root.unwrap();
    let body = a.program.body(r);
    let first = a.program.bundle_items(body.opens)[0];
    assert!(matches!(
        a.facts.reference(a.map.source(first).unwrap()).open,
        Open::Private(_)
    ));
    let use_q = a.program.only(body.output).unwrap();
    assert!(
        matches!(a.facts.reference(a.map.source(use_q).unwrap()).resolution,Resolution::Ambiguous(id) if id.0==r.0)
    );
    assert!(own(&a, r).is_empty());
}

#[test]
fn target_cycle_crosses_braces_and_refuses_its_tail() {
    let a = input("A = B\nB = { public X = 1\nA }\nC = B\nA.X");
    let r = a.root.unwrap();
    for text in ["A", "B", "C"] {
        let id = property(&a, r, text);
        assert!(matches!(a.facts.summary(id).endpoint, Endpoint::Refused));
    }
    assert_eq!(own(&a, r), ["X"]);
}

#[test]
fn limits_and_cancellation_are_terminal() {
    let text = "X(x) = x\nY(y) = y\nA = B + X\nB = A + Y\n0"
        .encode_utf16()
        .collect::<Vec<_>>();
    let a = with_policy(
        &text,
        1000,
        Profile::Native,
        &[],
        Policy {
            envelope: 1024,
            cancel_at: None,
        },
    );
    assert!(matches!(a.meter.failure, Some(Stop::Source)));
    assert!(!a.facts.settled);
    let b = with_policy(
        &text,
        1000,
        Profile::Native,
        &[],
        Policy {
            cancel_at: Some(2),
            ..Policy::standard()
        },
    );
    assert!(matches!(b.meter.failure, Some(Stop::Cancelled)));
    assert!(!b.facts.settled);
}

#[test]
fn carrier_namespace_precedes_its_target() {
    let a = input(
        "Settings = Config\nConfig = {\n    public Rate = 2\n    Default\n}\nDefault = Settings.Rate\n\nSettings",
    );
    let r = a.root.unwrap();
    let config = property(&a, r, "Config");
    let rate = property(&a, config, "Rate");
    for name in ["Config", "Settings", "Default"] {
        let id = property(&a, r, name);
        assert!(matches!(a.facts.summary(id).endpoint, Endpoint::Body(t) if t.0 == rate.0));
    }
    assert!(
        matches!(a.facts.summary(property(&a,r,"Settings")).surface, Namespace::Known(t) if t.0 == config.0)
    );
}

#[test]
fn only_a_marked_extension_receiver_moves_the_lexical_name_first() {
    for (row, names, moved) in [
        ("A(x,y).F(3)", vec!["F", "x", "y"], true),
        ("B(x,y).F(3)", vec!["F", "x", "y"], true),
        ("C(x,y).F(3)", vec!["x", "y", "F"], false),
        ("A(x,y).string", vec!["x", "y"], false),
        ("a.F(3)", vec!["a", "F"], false),
    ] {
        let a = input(&format!("A(x,y)* = x,y\nB=A\nC={{ A }}\nH={row}\n0"));
        let h = property(&a, a.root.unwrap(), "H");
        assert_eq!(own(&a, h), names, "{row}");
        let expr = a.scopes.level(h).written[0].value;
        assert_eq!(a.facts.reference(expr).lowered.is_some(), moved, "{row}");
    }
}

#[test]
fn the_first_effective_occurrence_and_grace_survive_early_membership() {
    for (term, expected) in [
        ("R.f + b + f(1)", ["f", "b"]),
        ("R.f + b + f~(1)", ["b", "f"]),
    ] {
        let row = format!("K = {term}\n");
        for source in [
            format!("{row}R = S\nS = 5\n0"),
            format!("S = 5\nR = S\n{row}0"),
        ] {
            let a = input(&source);
            let k = property(&a, a.root.unwrap(), "K");
            assert_eq!(own(&a, k), expected);
            let first = a
                .facts
                .summary(k)
                .inputs
                .iter()
                .find(|i| i.name.0 == name(&a, "f").0)
                .unwrap();
            assert!(first.fallback.is_some());
        }
    }
}

#[test]
fn a_decided_name_releases_nested_readers_independently() {
    let a = input(
        "open Shapes\nShapes = { public Box = { public width = 3\npublic height = 4 } }\nP = { B = Box\nBox.width * B.height }\nP",
    );
    assert_eq!(a.reports.errors, 0);
    let p = property(&a, a.root.unwrap(), "P");
    let b = property(&a, p, "B");
    let shape = property(&a, a.root.unwrap(), "Shapes");
    let target = property(&a, shape, "Box");
    assert!(matches!(a.facts.summary(b).surface,Namespace::Known(v) if v.0==target.0));
    assert!(own(&a, p).is_empty());
}

#[test]
fn observer_agreement_proves_only_the_common_fact() {
    for (source, who, what) in [
        ("P={open R\nR=h\nh}\nP(5)", "P", "h"),
        ("A=A.F\n0", "A", "F"),
        (
            "X={public h=P.N.A}\nP={open N.A\nN={open X\npublic A=h\n0}\nh}\n0",
            "P",
            "h",
        ),
    ] {
        let a = input(source);
        assert_eq!(
            own(&a, property(&a, a.root.unwrap(), who)),
            [what],
            "{source}"
        );
    }
}

#[test]
fn an_open_cannot_cross_an_ordinary_opened_reference() {
    for target in ["M", "A.B"] {
        let a = input(&format!(
            "open Lib\nLib = {{ public X = {{ public B = {{ public v = 1 }} }} }}\nA = X\nM = A.B\nP = {{ open {target}\nv }}\nP"
        ));
        let p = property(&a, a.root.unwrap(), "P");
        assert_eq!(own(&a, p), ["v"]);
        assert!(a.facts.summary(p).providers.is_empty());
        assert_eq!(a.reports.errors, 1);
    }
}

#[test]
fn a_destructuring_source_is_not_an_output_row() {
    for (assignment, inputs) in [("a, b = ", vec!["h"]), ("", vec![])] {
        let a = input(&format!(
            "F(q) = {{\nP = {{ {assignment}q.h }}\n0\n}}\nF(1)"
        ));
        let f = property(&a, a.root.unwrap(), "F");
        assert_eq!(own(&a, property(&a, f, "P")), inputs);
        assert_eq!(a.reports.errors, usize::from(!assignment.is_empty()));
    }
}

#[test]
fn an_opened_alternative_cannot_exclude_a_pending_parameter() {
    let a = input(
        "X={public h={public K=P.Z\npublic K2=7}}\nP={N={open X\npublic A=h\n0}\nW=N.A.K2\nZ=C\nC={public tv=1\nN.A.K}\nW.h+Z.tv}\n5",
    );
    let p = property(&a, a.root.unwrap(), "P");
    assert_eq!(own(&a, p), ["h"]);
    for key in ["W", "C", "Z"] {
        let id = property(&a, p, key);
        assert!(own(&a, id).is_empty());
        assert!(matches!(a.facts.summary(id).endpoint, Endpoint::Runtime(_)));
    }
}

#[test]
fn the_member_over_a_cyclic_head_keeps_its_runtime_recipe() {
    for head in ["P6 = P6", "P6 = X\nX = P6"] {
        let a = input(&format!(
            "P5 = {{ open P3\n Z }}\n{head}\nP3 = P6.Algorithm\nP5(1)"
        ));
        let root = a.root.unwrap();
        let link = property(&a, root, "P3");
        assert!(matches!(
            a.program.body(link).kind,
            katlang_kernel::graph::Definition::Alias { runtime: true, .. }
        ));
        assert_eq!(a.reports.errors, 0);
        assert_eq!(own(&a, property(&a, root, "P5")), ["Z"]);
    }
}

/// How many of the reports are for an ineffective marker, and all others.
fn markers(a: &Analysis) -> (usize, usize) {
    let grace = a
        .reports
        .prefix
        .iter()
        .filter(|n| matches!(n.reason, Reason::Detection(detection::Issue::Grace(..))))
        .count();
    (grace, a.reports.prefix.len() - grace)
}

// Grace never changes what a name selects, also where it is refused.
#[test]
fn a_marker_on_a_declared_name_changes_only_its_own_report() {
    const LIB: &str = "L = { public X = 1 }";
    for (marker, reports) in [("L", 0), ("~L", 1), ("~L~", 1)] {
        let alias = format!("A = {marker}");
        for rows in [[LIB, &alias], [&alias, LIB]] {
            for (reader, opened) in [("F() = A.X", false), ("F() = { open A\nX }", true)] {
                for source in [
                    format!("{}\n{}\n{reader}\n0", rows[0], rows[1]),
                    format!("{reader}\n{}\n{}\n0", rows[0], rows[1]),
                ] {
                    let a = input(&source);
                    assert_eq!(markers(&a), (reports, 0), "{source}");
                    let r = a.root.unwrap();
                    let f = property(&a, r, "F");
                    let row = a.program.only(a.program.body(f).output).unwrap();
                    let read = a.facts.reference(a.map.source(row).unwrap());
                    let owner = property(&a, r, "L");
                    let member = match (read.route, read.resolution) {
                        (Route::Declared(m), _) if !opened => m,
                        (_, Resolution::Opened(_, m)) if opened => m,
                        _ => panic!("{source}"),
                    };
                    assert_eq!(a.program.property(member).owner.0, owner.0, "{source}");
                }
            }
        }
    }
}

/// The names of every undeclared-identifier report, in order.
fn undeclared(source: &str) -> Vec<String> {
    let a = input(source);
    a.reports
        .prefix
        .iter()
        .map(|n| {
            let Reason::Detection(detection::Issue::Undeclared(_, name, _)) = n.reason else {
                panic!("{source}")
            };
            let Spelling::Text(s) = &a.program.names.words[name.0] else {
                panic!()
            };
            String::from_utf16(s).unwrap()
        })
        .collect()
}

// A closed list reports the ordinary callee first even when only
// one notice fits. A written dot retains its location and spelling for
// the diagnostic even when its callee comes first.
#[test]
fn a_marked_receiver_keeps_the_callee_report_at_capacity_one() {
    for decl in ["Closed()", "Closed(true)"] {
        for call in ["A(u).f(3)", "A(u)*.f(3)", "f(A(u)*, 3)"] {
            let text = format!("A(x)* = x, x\n{decl} = {call}\n0");
            for cap in [1, 4] {
                let a = analyze(
                    &text.encode_utf16().collect::<Vec<_>>(),
                    cap,
                    Profile::Native,
                );
                assert!(!a.document.diagnostics.blocked(), "{text}");
                assert!(a.facts.settled && a.meter.failure.is_none(), "{text}");
                assert_eq!((a.reports.count, a.reports.errors), (2, 2), "{text}");
                assert_eq!(a.reports.dropped.is_some(), cap == 1, "{text}");
                assert_eq!(a.reports.prefix.len(), cap.min(2), "{text}");
                for (report, expected) in a.reports.prefix.iter().zip(["f", "u"]) {
                    let Reason::Detection(detection::Issue::Undeclared(_, n, written)) =
                        report.reason
                    else {
                        panic!("{text}")
                    };
                    assert_eq!(n.0, name(&a, expected).0, "{text}");
                    assert_eq!(
                        written.is_some(),
                        call == "A(u).f(3)" && expected == "f",
                        "{text}"
                    );
                    if let Some(dot) = written {
                        assert!(a.facts.reference(dot).lowered.is_some());
                    }
                }
            }
        }
    }
}

// `A(u).f(3)` is `f(A(u)*, 3)`, exactly what `A(u)*.f(3)` is parsed to.
#[test]
fn a_marked_receiver_has_the_order_of_its_written_spread() {
    for (marked, written, order) in [
        ("A(u).f(3)", "A(u)*.f(3)", vec!["f", "u"]),
        ("A(A(u).g).f(3)", "A(A(u)*.g)*.f(3)", vec!["f", "g", "u"]),
    ] {
        for row in [marked, written] {
            let shared = "A(x)* = x, x\n";
            assert_eq!(
                undeclared(&format!("{shared}Closed() = {row}\n0")),
                order,
                "{row}"
            );
            let a = input(&format!("{shared}Open = {row}\n0"));
            assert_eq!(own(&a, property(&a, a.root.unwrap(), "Open")), order);
        }
    }
    // A call with one result keeps the order in which it is written.
    let plain = "A(x) = x, x\nClosed() = A(u).f(3)\n0";
    assert_eq!(undeclared(plain), ["u", "f"]);
}

// A runtime reference is a namespace of its own declarations. It can be
// opened. The parameter that it names cannot.
#[test]
fn an_open_target_can_be_a_reference_to_a_parameter() {
    for (rows, names, target) in [
        ("R = p\n", "R", true),
        ("R = p\nS = R\n", "S", true),
        ("S = R\nR = p\n", "S", true),
        ("R = p.M\n", "R", true),
        ("", "p", false),
        ("", "p.M", false),
    ] {
        let source = format!("{rows}Use() = {{ open {names}\n0 }}\n1, p");
        let a = input(&source);
        let id = property(&a, a.root.unwrap(), "Use");
        let list = a.program.bundle_items(a.program.body(id).opens);
        let open = a.facts.reference(a.map.source(list[0]).unwrap()).open;
        assert_eq!(matches!(open, Open::Provider(_)), target, "{source}");
        assert_eq!(a.reports.errors, usize::from(!target), "{source}");
    }
}
