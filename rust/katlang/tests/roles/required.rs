//! Inspect the production observations required by the [completion
//! goals](../../../proofs/Relations/M4/Completion.lean). These examples
//! check the premises at the kernel boundary, including the retained tree.

use super::analysis;
use katlang_kernel::admission::Verdict;
use katlang_kernel::exposure::Gate;
use katlang_kernel::graph::{
    Graph, Instance, Member, Mode, Name, Node, PatternKind, Spelling, Term,
};
use katlang_kernel::lexer::Kind;
use katlang_kernel::reports::Reason;
use katlang_kernel::signature::{Role, Signature, Target};
use katlang_kernel::structure::{Resolution, Route};

fn text(g: &Graph, n: Name) -> String {
    let Spelling::Text(s) = &g.names.words[n.0] else {
        panic!()
    };
    String::from_utf16(s).unwrap()
}

fn member(g: &Graph, owner: Instance, name: &str) -> Member {
    let mut keys = g.body(owner).properties.iter().copied().filter(|&key| {
        let p = g.property(key);
        p.owner.0 == owner.0 && text(g, p.name) == name
    });
    let key = keys.next().unwrap();
    assert!(keys.next().is_none());
    key
}

fn input(g: &Graph, owner: Instance) -> Name {
    let [p] = g.items(g.body(owner).parameters) else {
        panic!()
    };
    let PatternKind::Bind(b) = p.kind else {
        panic!()
    };
    assert!(matches!(b.mode, Mode::Normal));
    b.name
}

fn sum(g: &Graph, owner: Instance) -> (Node, Node) {
    let row = g.only(g.body(owner).output).unwrap();
    let Term::Binary(Kind::Plus, left, right) = g.expr(row).term else {
        panic!()
    };
    (left, right)
}

#[test]
fn the_answer_and_inserted_call_consume_the_same_read() {
    let a = analysis("Inc(x) = x + 1\nK = Inc + 0\n0");
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
    let g = &a.program;
    let root = a.root.unwrap();
    let inc = g.property(member(g, root, "Inc"));
    let k = g.property(member(g, root, "K"));
    let x = input(g, inc.body);
    assert_eq!(text(g, x), "x");
    assert_eq!(input(g, k.body).0, x.0);
    let s = a.selected().unwrap();
    let Signature::Known(Target::Equation(key)) = s.system.signatures[k.body.0] else {
        panic!()
    };
    let eq = s.system.equation(key);
    assert_eq!(eq.owner.0, k.body.0);
    let [edge] = eq.reads.as_slice() else {
        panic!()
    };
    let Target::External(patterns) = edge.target else {
        panic!()
    };
    assert_eq!(edge.identity.0, inc.body.0);
    assert!(edge.guard.is_none());
    assert_eq!(patterns.0, g.body(inc.body).parameters.0);
    let use_at = s.system.usage(edge.reference);
    assert!(matches!(use_at.role, Role::Value));
    assert_eq!(use_at.callee.unwrap().0, inc.body.0);
    let demand = use_at.demand.unwrap();
    assert_eq!(demand.reference.0, edge.reference.0);
    assert_eq!(demand.callee.0, inc.body.0);
    assert_eq!(demand.patterns.0, patterns.0);
    assert_eq!(
        s.answer(key).unwrap().patterns.0,
        g.body(k.body).parameters.0
    );
    let (call, _) = sum(g, k.body);
    let Term::Call(name, args) = g.expr(call).term else {
        panic!()
    };
    assert_eq!(name.0, edge.reference.0);
    assert!(matches!(g.expr(name).term,Term::Read(n) if n.0==inc.name.0));
    assert!(matches!(g.expr(g.only(args).unwrap()).term,Term::Parameter(n) if n.0==x.0));
}

#[test]
fn only_the_miss_becomes_an_input() {
    let a = analysis("open Lib\nLib = { public X = 1 }\nA = X + y");
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
    let g = &a.program;
    let root = a.root.unwrap();
    let lib = g.property(member(g, root, "Lib")).body;
    let x = member(g, lib, "X");
    let owner = g.property(member(g, root, "A")).body;
    let y = input(g, owner);
    assert_eq!(text(g, y), "y");
    let (left, right) = sum(g, owner);
    assert!(matches!(g.expr(left).term,Term::Read(n) if n.0==g.property(x).name.0));
    assert!(matches!(g.expr(right).term,Term::Parameter(n) if n.0==y.0));
    assert!(
        matches!(a.facts.reference(left).resolution,Resolution::Opened(level,m) if level.0==root.0 && m.0==x.0)
    );
}

fn stored(g: &Graph, dot: Node, expected: &str) -> Node {
    let Term::Dot {
        receiver,
        member,
        site,
        fallback,
        arguments: None,
    } = g.expr(dot).term
    else {
        panic!()
    };
    assert_eq!(text(g, member), expected);
    let edge = g.expr(fallback);
    assert!(matches!(edge.term, Term::Read(n) if n.0==member.0));
    let before = site.unwrap().span;
    let after = edge.site.unwrap().span;
    assert_eq!((before.start.0, before.end.0), (after.start.0, after.end.0));
    receiver
}

#[test]
fn failed_dots_keep_their_bindings_but_do_not_charge_them() {
    for (inner, path, blame, charged) in [
        ("Q", "Fam.Q", "Q", false),
        ("Hidden", "Fam.Hidden.Q", "Hidden", false),
        ("Hidden", "1.Q", "P", true),
    ] {
        let source = format!(
            "G(x) = {{\n    Fam(1) = {{\n        {inner} = 1\n        0\n    }}\n    Q = x + 1\n    public P = {path} + 0\n    0\n}}\nG.P"
        );
        let a = analysis(&source);
        assert_eq!(a.document.diagnostics.errors, 0);
        assert!(a.admission.is_none());
        let g = &a.program;
        let owner = g.property(member(g, a.root.unwrap(), "G")).body;
        let p = member(g, owner, "P");
        let (dot, _) = sum(g, g.property(p).body);
        let receiver = stored(g, dot, "Q");
        let route = a.map.at(dot).route;
        if charged {
            assert!(matches!(route, Route::Extension(_)));
        } else if inner == "Q" {
            assert!(matches!(route, Route::BranchOnly(_)));
        } else {
            assert!(matches!(route, Route::Failure));
            stored(g, receiver, "Hidden");
            assert!(matches!(a.map.at(receiver).route, Route::BranchOnly(_)));
        }
        let requirements = &a.exposure.members[p.0];
        assert_eq!(requirements.len(), usize::from(charged));
        if charged {
            assert_eq!(requirements[0].owner.0, owner.0);
            assert_eq!(requirements[0].depth, 0);
            assert_eq!(text(g, requirements[0].name), "x");
        }
        assert_eq!(a.reports.count, 1);
        let Reason::Denied(d) = a.reports.prefix[0].reason else {
            panic!()
        };
        assert_eq!(text(g, d.name), blame);
        let refused = if charged {
            assert_eq!(d.declaration.unwrap().0, p.0);
            g.only(g.body(a.root.unwrap()).output).unwrap()
        } else {
            assert!(d.declaration.is_none() && d.requirement.is_none());
            if inner == "Q" { dot } else { receiver }
        };
        assert_eq!(d.read.0, refused.0);
        let span = a.reports.prefix[0].site.unwrap().span;
        let part = match blame {
            "Q" => "Fam.Q",
            "Hidden" => "Fam.Hidden",
            _ => "G.P",
        };
        // These worksheets are ASCII, so byte and UTF-16 offsets agree.
        let start = source.find(part).unwrap();
        assert_eq!((span.start.0, span.end.0), (start, start + part.len()));
    }
}

#[test]
fn a_requiring_row_and_a_captured_member_use_their_own_owner() {
    let a = analysis("1\nx\n0");
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
    let rows = a.exposure.rows.as_ref().unwrap();
    assert_eq!(rows.first, 1);
    assert_eq!(rows.names.len(), 3);
    assert!(rows.names[0].is_empty() && rows.names[2].is_empty());
    let [name] = rows.names[1].as_slice() else {
        panic!()
    };
    assert_eq!(text(&a.program, *name), "x");
    assert!(matches!(
        a.exposure.gate(&a.program, a.root.unwrap()),
        Gate::Before(1)
    ));
    let b = analysis("G(x) = { public P = x + 1\n0 }\nG.P");
    assert_eq!(b.reports.count, 1);
    let Reason::Denied(d) = b.reports.prefix[0].reason else {
        panic!()
    };
    let g = &b.program;
    let owner = g.property(member(g, b.root.unwrap(), "G")).body;
    let key = member(g, owner, "P");
    assert_eq!(d.declaration.unwrap().0, key.0);
    let [r] = b.exposure.members[key.0].as_slice() else {
        panic!()
    };
    assert_eq!(r.owner.0, owner.0);
    assert_eq!(r.depth, 0);
    assert_eq!(text(g, r.name), "x");
}
