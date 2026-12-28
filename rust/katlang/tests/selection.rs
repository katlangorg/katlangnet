//! Public execution and the [selected signature][law] handoff.
//! conformance: hunt-lifting-cycle-settles-as-one-signature,
//! hunt-lifting-cycle-declaration-order-unobservable.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/lean/KatLangArityLaws/SignatureCompletion.lean

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::{DiagnosticCode, Outcome, Phase, eval};
use katlang_kernel::{
    Analysis,
    graph::{Definition, Instance, Spelling, Term},
    run,
    scope::Chain,
};

fn body(a: &Analysis, owner: Instance, word: &str) -> Instance {
    let g = &a.program;
    g.body(owner).properties.iter().map(|&m|g.property(m))
    .find(|p|matches!(&g.names.words[p.name.0],Spelling::Text(s) if String::from_utf16(s).unwrap()==word)).unwrap().body
}

#[test]
fn same_bundle_different_bindings() {
    let source = "C = B + z\nA = {\n  H = B + 0\n  x + 1\n}\nB = y + A\nC(1, 2, 3)";
    let a = run(&source.encode_utf16().collect::<Vec<_>>()).input;
    let root = a.root.unwrap();
    let outer = body(&a, root, "A");
    let inner = body(&a, outer, "H");
    let c = body(&a, root, "C");
    let b = body(&a, root, "B");
    let calls = &a.rewrites.applications;
    assert!(a.rewrites.complete);
    assert_eq!(calls.len(), 3);
    let at = |owner: Instance| calls.iter().find(|call| call.owner.0 == owner.0).unwrap();
    let left = at(c);
    let right = at(inner);
    assert_eq!(left.demand.callee.0, b.0);
    assert_eq!(left.demand.patterns.0, a.program.body(b).parameters.0);
    assert_eq!(left.arguments.0, right.arguments.0);
    let args = a.program.bundle_items(left.arguments);
    assert_eq!(args.len(), 2);
    let Term::Parameter(x) = a.program.expr(args[1]).term else {
        panic!()
    };
    let selected = |owner: Instance| a.rewrites.binding(&a.scopes, owner, x).unwrap().owner.0;
    assert_eq!(selected(c), c.0);
    assert_eq!(selected(inner), outer.0);
    assert!(matches!(eval(source).outcome, Outcome::Unsupported { .. }));
}

#[test]
fn transport_preserves_braces() {
    for (row, reference) in [("P", true), ("{ P }", false)] {
        let source = format!("P(n) = {{ public N = 1\n n }}\nA = {row}\nA(true)");
        let a = run(&source.encode_utf16().collect::<Vec<_>>()).input;
        let alias = body(&a, a.root.unwrap(), "A");
        let p = body(&a, a.root.unwrap(), "P");
        let Definition::Alias {
            reference: actual,
            target,
            runtime,
        } = a.program.body(alias).kind
        else {
            panic!()
        };
        assert_eq!(actual, reference);
        assert!(!runtime);
        let source = a.map.source(target).unwrap();
        let m = a.facts.reference(source).resolution.member().unwrap();
        assert_eq!(a.program.property(m).body.0, p.0);
        assert_ne!(
            a.program.body(alias).identity.0,
            a.program.body(p).identity.0
        );
    }
}

#[test]
fn runtime_target_follows_the_completed_signature_through_two_references() {
    for (supply, dynamic) in [("F", false), ("1", true)] {
        let source = format!(
            "Cap(meta op) = op\nId(v) = v\nF(p) = p\nL = Cap(Id({supply} + 0)).Algorithm\n\
             D = L\nE = D\nE(3)"
        );
        let a = run(&source.encode_utf16().collect::<Vec<_>>()).input;
        assert_eq!(a.reports.errors, 0);
        let root = a.root.unwrap();
        let link = body(&a, root, "L");
        assert_eq!(
            a.program.items(a.program.body(link).parameters).len(),
            usize::from(!dynamic)
        );
        for (alias, target_name) in [("D", "L"), ("E", "D")] {
            let id = body(&a, root, alias);
            let Definition::Alias {
                target,
                reference: true,
                runtime,
            } = a.program.body(id).kind
            else {
                panic!("{alias} should be transparent");
            };
            assert_eq!(runtime, dynamic);
            let source = a.map.source(target).unwrap();
            let member = a.facts.reference(source).resolution.member().unwrap();
            assert_eq!(
                a.program.property(member).body.0,
                body(&a, root, target_name).0
            );
        }
    }
}

#[test]
fn a_written_spread_keeps_the_spread_from_the_declaration() {
    use katlang_kernel::overlay::Origin;

    for (source, arity) in [
        ("G* = [[1, 2]]\n[G()*]", Some(0)),
        ("A(x, y)* = x, y\n[A(1, 2)*]", Some(2)),
        ("Dup(x)* = x, x\n[3.Dup]", None),
    ] {
        let a = run(&source.encode_utf16().collect::<Vec<_>>()).input;
        assert_eq!(a.reports.errors, 0);
        let g = &a.program;
        let root = g.body(a.root.unwrap());
        let Term::List(rows) = g.expr(g.only(root.output).unwrap()).term else {
            panic!("{source}");
        };
        let row = g.only(rows).unwrap();
        let inserted = if arity.is_some() {
            let Term::Spread(inner, Some(_)) = g.expr(row).term else {
                panic!("lost written spread in {source}");
            };
            assert!(!matches!(a.map.at(row).origin, Origin::Spread(_)));
            inner
        } else {
            row
        };
        let Origin::Spread(owner) = a.map.at(inserted).origin else {
            panic!("lost spread origin in {source}");
        };
        assert_eq!(owner.0, root.properties[0].0);
        assert!(g.property(owner).marker.is_some());
        let Term::Spread(call, None) = g.expr(inserted).term else {
            panic!("lost generated spread in {source}");
        };
        match (arity, g.expr(call).term) {
            (Some(n), Term::Call(_, args)) => assert_eq!(g.bundle_items(args).len(), n),
            (
                None,
                Term::Dot {
                    arguments: None,
                    member,
                    ..
                },
            ) => {
                assert_eq!(member.0, g.property(owner).name.0);
            }
            _ => panic!("changed the call under the spread in {source}"),
        }
    }
}

#[test]
fn a_refusal_cannot_rewrite_or_run() {
    let source = "X(x) = x\nY(y) = y\nA = B + X\nB = A + Y\n0";
    let r = run(&source.encode_utf16().collect::<Vec<_>>());
    assert!(r.execution.is_none());
    assert!(r.input.selected().unwrap().plans.is_empty());
    assert!(!r.input.rewrites.complete);
    assert!(r.input.rewrites.applications.is_empty());
    let observed = eval(source);
    assert!(observed.publication.is_none());
    let Outcome::SyntaxErrors(list) = observed.outcome else {
        panic!()
    };
    assert_eq!(list.len(), 2);
    assert_eq!(list[0].phase, Phase::Selection);
    assert_eq!(
        list[0].code,
        DiagnosticCode::SelfDependentInferredParameters
    );
    assert_eq!(list[0].span.unwrap().start.line, 3);
    assert_eq!(list[1].span.unwrap().start.line, 4);
    assert_eq!(
        list[0].message,
        "Cannot infer parameters for 'A' because they depend on themselves and recursive inference does not settle: 'A' and 'B' use one another by name in formulas, and completing their parameters keeps returning to an earlier signature. Declare the parameters explicitly, or write the calls with their arguments."
    );
}

#[test]
fn forwarding_requires_the_whole_written_contract() {
    for (signature, callee, code) in [
        ("x", "[x]", Some(DiagnosticCode::UnforwardableParameter)),
        ("[x]", "x", Some(DiagnosticCode::UnforwardableParameter)),
        ("x", "y", Some(DiagnosticCode::UnforwardableParameter)),
        ("[x]", "[x]", None),
        ("x", "x", None),
        ("*x", "*x", None),
    ] {
        let text = format!("P({callee}) = x\nF({signature}) = P\n0");
        let text = if callee == "y" {
            text.replace(" = x", " = y")
        } else {
            text
        };
        let r = run(&text.encode_utf16().collect::<Vec<_>>());
        let a = &r.input;
        let f = body(a, a.root.unwrap(), "F");
        let n = a.program.only(a.program.body(f).output).unwrap();
        if let Some(expected) = code {
            assert!(r.execution.is_none());
            assert!(a.rewrites.applications.is_empty());
            assert!(matches!(a.program.expr(n).term, Term::Read(_)));
            let Outcome::SyntaxErrors(list) = eval(&text).outcome else {
                panic!("{text}")
            };
            assert_eq!(list.len(), 1);
            assert_eq!(list[0].code, expected);
            assert_eq!(list[0].phase, Phase::Rewrite);
            assert_eq!(list[0].message.contains("in that form"), callee != "y");
        } else {
            assert_eq!(a.rewrites.applications.len(), 1);
            let app = a.rewrites.applications[0];
            assert_eq!(app.call.0, n.0);
            assert!(app.forwarding);
            let first = a.program.bundle_items(app.arguments)[0];
            let t = a.program.expr(first).term;
            match callee {
                "*x" => assert!(matches!(t, Term::Spread(..))),
                "[x]" => assert!(matches!(t, Term::List(_))),
                _ => assert!(matches!(t, Term::Parameter(_))),
            }
        }
    }
}

#[test]
fn empty_optional_supply_and_value_gaps_are_bare_reads() {
    let text = "P(*r) = r\nF(x) = P\nG(q) = q\nH(y) = G + 1\n0";
    let r = run(&text.encode_utf16().collect::<Vec<_>>());
    let a = &r.input;
    assert_eq!(a.reports.errors, 0);
    assert!(a.rewrites.applications.is_empty());
    let root = a.root.unwrap();
    let f = body(a, root, "F");
    let uses = &a.selected().unwrap().system;
    let row = a.program.only(a.program.body(f).output).unwrap();
    assert!(matches!(a.program.expr(row).term, Term::Read(_)));
    assert!(!uses.usage(row).blocked);
    let g = body(a, root, "G");
    let h = body(a, root, "H");
    let n = a.program.only(a.program.body(h).output).unwrap();
    let Term::Binary(_, left, _) = a.program.expr(n).term else {
        panic!()
    };
    assert!(uses.usage(left).blocked);
    let demand = uses.usage(left).demand.unwrap();
    assert_eq!(demand.callee.0, g.0);
    let katlang_kernel::graph::PatternKind::Bind(q) = a.program.items(demand.patterns)[0].kind
    else {
        panic!()
    };
    assert!(a.scopes.select(h, q.name, Chain::Lexical).is_none());
}

#[test]
fn branch_and_enclosing_parameter_sources_are_distinct() {
    let source = "G(x) = x\nOuter(x) = {\nF(0) = G\nF(x) = G\nF(1)\n}\nOuter(2)";
    let a = run(&source.encode_utf16().collect::<Vec<_>>()).input;
    let outer = body(&a, a.root.unwrap(), "Outer");
    let family = body(&a, outer, "F");
    let arms = &a.program.body(family).arms;
    for (arm, expected) in [(0, outer), (1, arms[1].body)] {
        let call = a
            .rewrites
            .applications
            .iter()
            .find(|call| call.owner.0 == arms[arm].body.0)
            .unwrap();
        assert!(call.forwarding);
        let first = a.program.bundle_items(call.arguments)[0];
        let Term::Parameter(x) = a.program.expr(first).term else {
            panic!()
        };
        let source = a.rewrites.binding(&a.scopes, call.owner, x).unwrap();
        assert_eq!(source.owner.0, expected.0);
    }
}
