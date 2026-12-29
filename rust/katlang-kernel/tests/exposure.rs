//! [Exposure and ordered root inputs][law] through the source entry.
//! conformance: root-input-earlier-failing-row-wins, root-input-stops-at-the-requiring-row.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#missing-root-inputs-follow-output-row-order-q-42-2026-11-28

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::exposure::Gate;
use katlang_kernel::graph::{Instance, Member, Name, Rows, Spelling};
use katlang_kernel::{Analysis, Profile, analyze};

fn input(source: &str) -> Analysis {
    let a = analyze(
        &source.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Native,
    );
    assert!(
        !a.document.diagnostics.blocked() && a.exposure.complete,
        "{source}"
    );
    a
}

fn text(a: &Analysis, name: Name) -> String {
    let Spelling::Text(s) = &a.program.names.words[name.0] else {
        panic!()
    };
    String::from_utf16(s).unwrap()
}

fn find(a: &Analysis, id: Instance, word: &str) -> Member {
    *a.program.body(id).properties.iter().find(|&&m|{
        let p=a.program.property(m);
        matches!(&a.program.names.words[p.name.0],Spelling::Text(s) if s.iter().copied().eq(word.encode_utf16()))
    }).unwrap()
}

fn requirements(a: &Analysis, path: &[&str]) -> Vec<(String, usize)> {
    let mut id = a.root.unwrap();
    let mut member = None;
    for name in path {
        let m = find(a, id, name);
        id = a.program.property(m).body;
        member = Some(m);
    }
    a.exposure
        .requirements(member.unwrap())
        .unwrap()
        .iter()
        .map(|r| (text(a, r.name), r.depth))
        .collect()
}

#[test]
fn crossing_a_repeated_alias_uses_the_recovered_declaration() {
    for (first, last, expected) in [("D1", "D2", "M"), ("D2", "D1", "N")] {
        let text = format!(
            "F(n) = {{\nBox = {{\npublic D1 = {{ public v = 1\nN }}\npublic D2 = {{ public v = 2\nM }}\n0\n}}\nk = Box.{first}\nk = Box.{last}\npublic t(x) = k.v\nt(1)\n}}\nF(1), N, M"
        );
        let a = analyze(
            &text.encode_utf16().collect::<Vec<_>>(),
            1000,
            Profile::Native,
        );
        assert!(a.document.diagnostics.blocked() && a.admission.is_none() && a.exposure.complete);
        for path in [&["F"][..], &["F", "t"], &["F", "k"]] {
            assert_eq!(
                requirements(&a, path),
                [(expected.to_owned(), path.len() - 1)],
                "{text}"
            );
        }
    }
}

#[test]
fn repeated_names_select_the_first_path_and_charge_the_last_equation() {
    // The pair of expected row inputs distinguishes a structural
    // value crossing from an open walk of the same target.
    for (first, last, value, open) in [
        ("{ public v = 1\n0 }", "Box.D2", "", ""),
        ("Box.D0", "{ public v = 1\nM }", "M", ""),
        ("Box.D1", "Box.D2", "M", "N"),
        ("R", "Box.D2", "N", "N"),
        ("Z", "Box.D2", "", ""),
        ("Box.D1", "Q", "M", "N"),
        ("R", "Q", "N", "N"),
    ] {
        for (expr, name) in [
            ("k.v", value),
            ("AA.v", value),
            ("{ open k\nv }", open),
            ("{ open AA\nv }", open),
            ("k", "M"),
        ] {
            let source = format!(
                "F(n) = {{\nBox = {{\npublic D0 = {{ public v = 0\n0 }}\npublic D1 = {{ public v = 1\nN }}\npublic D2 = {{ public v = 2\nM }}\n0\n}}\nR = Box.D1\nQ = Box.D2\nZ = {{ public v = 1\nN }}\nk = {first}\nk = {last}\nAA = k\npublic t(x) = {expr}\nt(1)\n}}\nF(1), N, M"
            );
            let a = analyze(
                &source.encode_utf16().collect::<Vec<_>>(),
                1000,
                Profile::Native,
            );
            assert!(
                a.document.diagnostics.blocked() && a.admission.is_none() && a.exposure.complete
            );
            use katlang_kernel::diagnostics::{Issue, Problem};
            assert_eq!(a.document.diagnostics.errors, 1);
            assert!(matches!(
                a.document.diagnostics.prefix[0].issue,
                Issue::Syntax(Problem::Duplicate(_))
            ));
            assert_eq!(requirements(&a, &["F", "k"]), [("M".to_owned(), 1)]);
            let expected: Vec<_> = if name.is_empty() {
                vec![]
            } else {
                vec![name.to_owned()]
            };
            for path in [&["F"][..], &["F", "t"]] {
                assert_eq!(
                    requirements(&a, path),
                    expected
                        .iter()
                        .map(|n| (n.clone(), path.len() - 1))
                        .collect::<Vec<_>>(),
                    "{source}"
                );
            }
            let rows = &a.exposure.rows.as_ref().unwrap().names;
            assert_eq!(rows.len(), 3);
            assert_eq!(
                rows[0].iter().map(|&n| text(&a, n)).collect::<Vec<_>>(),
                expected,
                "{source}"
            );
            assert_eq!(text(&a, rows[1][0]), "N");
            assert_eq!(text(&a, rows[2][0]), "M");
        }
    }
}

#[test]
fn own_parameter_and_transitive_sibling() {
    let a = input(
        "Quote(amount) = { Fee = 2\n public Net = amount + Fee\n public Gross = Net + Fee\n Gross }\nQuote(5)",
    );
    assert!(requirements(&a, &["Quote"]).is_empty());
    assert!(requirements(&a, &["Quote", "Fee"]).is_empty());
    for name in ["Net", "Gross"] {
        assert_eq!(requirements(&a, &["Quote", name]), [("amount".into(), 0)]);
    }
}

#[test]
fn shadowed_captures_keep_both_owner_positions() {
    let a =
        input("Outer(n) = { A = n + 1\n Mid(n) = { public X = A + n\n X }\n Mid(2) }\nOuter(1)");
    assert_eq!(
        requirements(&a, &["Outer", "Mid", "X"]),
        [("n".into(), 0), ("n".into(), 1)]
    );
    assert_eq!(requirements(&a, &["Outer", "Mid"]), [("n".into(), 0)]);
}

#[test]
fn static_hit_charges_the_member_and_ignores_the_head() {
    let a = input("Outer(x) = { Lib = { public K = 1\n x + 1 }\n Via = Lib.K\n Via }\nOuter(0)");
    assert_eq!(requirements(&a, &["Outer", "Lib"]), [("x".into(), 0)]);
    assert!(requirements(&a, &["Outer", "Via"]).is_empty());
}

#[test]
fn lifted_and_unused_assignment_inputs_have_different_gates() {
    let a = input("A = x + 1\n1 / 0\nA + 0");
    let r = a.root.unwrap();
    assert!(matches!(a.exposure.gate(&a.program, r), Gate::Before(1)));
    let rows = &a.exposure.rows.as_ref().unwrap().names;
    assert!(rows[0].is_empty());
    assert_eq!(text(&a, rows[1][0]), "x");
    let b = input("a, b = x\n1");
    assert!(b.exposure.rows.is_none());
    assert!(matches!(
        b.exposure.gate(&b.program, b.root.unwrap()),
        Gate::Whole(_)
    ));
}

#[test]
fn the_admitted_root_preserves_each_gate_and_the_first_requiring_position() {
    use katlang_kernel::admission::Verdict;

    for (source, expected) in [("true\ntrue\nx\nfalse", 2), ("x\ntrue\ntrue\nfalse", 0)] {
        let a = input(source);
        assert!(matches!(a.admission, Some(Verdict::Admitted)));
        let gate = a.exposure.gate(&a.program, a.root.unwrap());
        assert!(matches!(gate, Gate::Before(i) if i == expected));
        let rows = &a.exposure.rows.as_ref().unwrap().names;
        assert_eq!(rows.len(), 4);
        for (i, names) in rows.iter().enumerate() {
            if i == expected {
                assert_eq!(names.len(), 1);
                assert_eq!(text(&a, names[0]), "x");
            } else {
                assert!(names.is_empty());
            }
        }
    }

    for (source, ready) in [("true\ntrue\n0\nfalse", true), ("a, b = x\ntrue", false)] {
        let a = input(source);
        assert!(matches!(a.admission, Some(Verdict::Admitted)));
        assert!(a.exposure.rows.is_none());
        let root = a.root.unwrap();
        let gate = a.exposure.gate(&a.program, root);
        if ready {
            assert!(matches!(gate, Gate::Ready));
        } else {
            assert!(matches!(gate, Gate::Whole(p) if p.0 == a.program.body(root).parameters.0));
        }
    }
}

#[test]
fn required_inputs_precede_the_execution_cutoff() {
    use katlang_kernel::{admission::Verdict, run, source::Limit};

    for len in [4096, 4097] {
        for (source, row) in [("true\nx", Some(1)), ("a, b = x\ntrue", None)] {
            let mut units: Vec<u16> = source.encode_utf16().collect();
            units.resize(len, 32);
            let d = run(&units);
            let a = d.input;
            assert!(matches!(a.admission, Some(Verdict::Admitted)));
            let id = a.root.unwrap();
            let gate = a.exposure.gate(&a.program, id);
            if let Some(first) = row {
                assert!(matches!(gate, Gate::Before(i) if i == first));
            } else {
                assert!(matches!(gate, Gate::Whole(p) if p.0 == a.program.body(id).parameters.0));
            }
            assert!(matches!(d.execution, Some(Err(Limit::Binding))));
        }

        let mut units: Vec<u16> = "true".encode_utf16().collect();
        units.resize(len, 32);
        let d = run(&units);
        assert!(matches!(d.input.admission, Some(Verdict::Admitted)));
        if len == 4096 {
            assert!(matches!(d.execution, Some(Ok(_))));
        } else {
            assert!(matches!(d.execution, Some(Err(Limit::Length))));
        }
    }
}

#[test]
fn rejected_open_retains_the_binding_in_the_recovered_tree() {
    let a = input("Lib = { public X=7 }\nF(0)=0\nF(Lib)={ Inner={open Lib\nX}\nInner }\nF(1)");
    use katlang_kernel::{
        reports::{Reason, detection::Issue},
        rewrite::Problem,
    };
    assert_eq!(a.reports.errors, 2);
    assert!(matches!(
        a.reports.prefix[0].reason,
        Reason::Detection(Issue::OpenParameter(..))
    ));
    let Reason::Forward(i, _) = a.reports.prefix[1].reason else {
        panic!()
    };
    assert!(matches!(
        a.rewrites.issues[i].problem,
        Problem::Unsupplied(..)
    ));
    let family = a.program.property(find(&a, a.root.unwrap(), "F")).body;
    let branch = a.program.body(family).arms[1].body;
    let m = find(&a, branch, "Inner");
    let r = &a.exposure.requirements(m).unwrap()[0];
    assert_eq!(
        (r.owner.0, r.depth, text(&a, r.name)),
        (branch.0, 1, "Lib".to_owned())
    );
}

#[test]
fn changed_body_does_not_inherit_the_published_gate() {
    let mut a = input("1\nx");
    let root = a.root.unwrap();
    assert!(matches!(a.exposure.gate(&a.program, root), Gate::Before(1)));
    let bundle = a.program.body(root).output;
    let mut values = a.program.bundle_items(bundle).to_vec();
    values.reverse();
    let other = Rows(a.program.rows.len());
    a.program.rows.push(values);
    a.program.bodies[root.0].output = other;
    assert!(matches!(a.exposure.gate(&a.program, root), Gate::Whole(_)));
}

#[test]
fn signature_order_and_lexical_identity_dominate_row_order() {
    let a = input("F(x) = x\nF(1)\ny\nif(false,x,y)");
    let rows = &a.exposure.rows.as_ref().unwrap().names;
    assert!(rows[0].is_empty());
    assert_eq!(
        rows[2].iter().map(|&n| text(&a, n)).collect::<Vec<_>>(),
        ["y", "x"]
    );
}
