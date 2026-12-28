//! Decision evidence on the actual [signature completion][law] path.
//! No runtime demand is needed to tell these readings apart.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/lean/KatLangArityLaws/SignatureCompletion.lean

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::graph::{Instance, Mode, Name, PatternKind, Patterns, Spelling, Term};
use katlang_kernel::scope::Ingress;
use katlang_kernel::signature::{Answer, Key, Outcome, Signature, Target, Violation};
use katlang_kernel::{Analysis, Profile, analyze};

fn observe(text: &str) -> Analysis {
    let result = analyze(
        &text.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Reference,
    );
    assert!(!result.document.diagnostics.blocked(), "{text}");
    assert!(result.selection.finished, "{text}");
    result
}

fn text(a: &Analysis, name: Name) -> String {
    let Spelling::Text(b) = &a.program.names.words[name.0] else {
        panic!()
    };
    String::from_utf16(b).unwrap()
}

fn find(a: &Analysis, id: Instance, prop: &str) -> Instance {
    let arena = &a.program;
    arena
        .body(id)
        .properties
        .iter()
        .map(|&m| arena.property(m))
        .find(|p| text(a, p.name) == prop)
        .unwrap()
        .body
}

fn selected(a: &Analysis, id: Instance) -> Answer {
    let q = a.selected().unwrap();
    let Signature::Known(Target::Equation(k)) = q.system.signature(id) else {
        panic!()
    };
    q.answer(k).unwrap()
}

fn signature(a: &Analysis, ps: Patterns) -> String {
    a.program
        .items(ps)
        .iter()
        .map(|p| match p.kind {
            PatternKind::Bind(b) => format!(
                "{}{}",
                match b.mode {
                    Mode::Normal => "",
                    Mode::Meta => "meta ",
                    Mode::Collecting => "*",
                },
                text(a, b.name)
            ),
            PatternKind::List(g) => format!("[{}]", signature(a, g)),
            PatternKind::Sequence(g) => format!("({})", signature(a, g)),
            PatternKind::Unpack(_)
            | PatternKind::Number(_)
            | PatternKind::Text(_)
            | PatternKind::Boolean(_) => panic!(),
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn names(a: &Analysis, key: &str) -> String {
    signature(a, selected(a, find(a, a.root.unwrap(), key)).patterns)
}

#[test]
fn same_solution_in_both_declaration_orders() {
    for source in [
        "C = B + z\nA = { H = B + 0\nx + 1 }\nB = y + A\nC(1,2,3)",
        "B = y + A\nC = B + z\nA = { H = B + 0\nx + 1 }\nC(1,2,3)",
    ] {
        let a = observe(source);
        assert_eq!(names(&a, "C"), "z,y,x");
        assert_eq!(names(&a, "B"), "y,x");
        let p = find(&a, a.root.unwrap(), "A");
        assert_eq!(signature(&a, selected(&a, find(&a, p, "H")).patterns), "y");
    }
}

#[test]
fn root_exception_and_recursive_roles() {
    let a = observe(
        "P(p) = p\nPass(x)=x\nApply=P\nA=Pass(P)\nB=Pass(P+1)\nC=if(true,0,Apply)\nD=map([],P)\nP",
    );
    assert_eq!(names(&a, "A"), "");
    assert_eq!(names(&a, "B"), "p");
    assert_eq!(names(&a, "C"), "p");
    assert_eq!(names(&a, "D"), "");
    let r = a.root.unwrap();
    assert!(!selected(&a, r).requires);
    let s = a.selected().unwrap();
    assert!(s.system.equation(Key(0)).reads.is_empty());
    assert!(matches!(
        a.scopes.level(s.system.equation(Key(0)).owner).ingress,
        Some(Ingress::Root)
    ));
}

#[test]
fn first_occurrence_per_name_and_kind() {
    let a = observe(
        "P(x, (x, y), [y,z])=x\nH=[P][0]\nQ((*xs))=xs\nF=Q+0\nOnly(*xs)=xs\nK=Only+0\nG=repeat+0\n0",
    );
    assert_eq!(names(&a, "H"), "x,y,[z]");
    assert_eq!(names(&a, "F"), "(*xs)");
    assert_eq!(names(&a, "K"), "");
    assert_eq!(names(&a, "G"), "step,count");
}

#[test]
fn genuine_recursive_rounds_and_recovery() {
    let a = observe("C1(a,*p)=a\nC2(b,*q)=b\nA=if(tick()>2,0,B+C1+C2)\nB=A+0\nG=C1+C2\n0");
    let r = a.root.unwrap();
    assert_eq!(names(&a, "A"), "a,*p,b,q");
    assert!(selected(&a, find(&a, r, "A")).violation.is_none());
    assert!(matches!(
        selected(&a, find(&a, r, "G")).violation,
        Some(Violation::Multiple(..))
    ));
    // Gate, B receives the recovered list, A clears its flag, both
    // stabilize. Two additional singleton evaluations cover root and G.
    assert_eq!(a.selected().unwrap().rounds, 6);
}

#[test]
fn nonsettling_does_not_accuse_its_reader() {
    let a = observe("X(x)=x\nY(y)=y\nA=B+X\nB=A+Y\nC=A+0\n0");
    let q = a.selected().unwrap();
    assert_eq!(q.refusals.len(), 1);
    assert!(matches!(q.refusals[0].outcome, Outcome::NonSettling));
    assert_eq!(
        q.refusals[0]
            .equations
            .iter()
            .map(|k| k.0)
            .collect::<Vec<_>>(),
        [1, 2]
    );
    assert!(q.answer(Key(3)).is_none());
    let id = find(&a, a.root.unwrap(), "A");
    let e = a.program.only(a.program.body(id).output).unwrap();
    let Term::Binary(_, n, _) = a.program.expr(e).term else {
        panic!()
    };
    assert!(matches!(a.program.expr(n).term, Term::Read(_)));
}

#[test]
fn counterfactuals_distinguish_unsupported_and_unknown() {
    for (trigger, unknown) in [("K", false), ("K+A", true)] {
        let text = format!(
            "Cap(meta op)=op\nId(v)=v\nC(a,*p)=a\nW(x,y)=x\nX1(x)=x\nY1(y)=y\nD(z)=z\nOuter(a)={{\nL=Cap(Id({trigger}+0)).Algorithm\nK=L.repeat(D)+0\nA=L.repeat(W)+B+X1\nB=A+Y1\n0\n}}\n0"
        );
        let a = observe(&text);
        let q = a.selected().unwrap();
        assert_eq!(q.refusals.len(), 1);
        assert!(q.system.equation(Key(1)).link);
        assert!(matches!(
            q.system.equation(Key(2)).reads[0].guard,
            Some(Key(1))
        ));
        if unknown {
            assert!(matches!(q.refusals[0].outcome, Outcome::Undetermined));
        } else {
            assert!(matches!(q.refusals[0].outcome, Outcome::UngroundedOnly));
        }
    }
}

#[test]
fn a_reader_can_resolve_a_lower_ambiguity() {
    // W14u. Both declaration orders have the same closed gate and the
    // same classification. Dropping the reader leaves two answers.
    let prelude = "Cap(meta op) = op\nId(v) = v\nC(a, *p) = a\nA0 = C + 0\nB(p) = p\nDc(*w) = count(w)\nOuter(a) = {\n";
    let lower = "Lx1 = Cap(Id(Hx1 + 0)).Algorithm\nHx1 = Ln1.repeat(A0) + B\nLn1 = Cap(Id(Hn1 + 0)).Algorithm\nHn1 = Lx1.repeat(A0) + B\n";
    let reader = "Lf1 = Cap(Id(Hf1 + 0)).Algorithm\nHf1 = Lf1.repeat(A0) + Lx1.repeat(A0) + B\n";
    let alone = observe(&format!("{prelude}{lower}0\n}}\n0"));
    assert!(matches!(
        alone.selected().unwrap().refusals[0].outcome,
        Outcome::Ambiguous
    ));
    for contents in [format!("{lower}{reader}"), format!("{reader}{lower}")] {
        let a = observe(&format!("{prelude}{contents}0\n}}\n0"));
        let outer = find(&a, a.root.unwrap(), "Outer");
        assert!(a.selected().unwrap().refusals.is_empty());
        for (name, expected) in [
            ("Lx1", "p"),
            ("Hx1", "p"),
            ("Hn1", "*p"),
            ("Hf1", "*p"),
            ("Lf1", ""),
            ("Ln1", ""),
        ] {
            assert_eq!(
                signature(&a, selected(&a, find(&a, outer, name)).patterns),
                expected,
                "{name}"
            );
        }
    }
}

#[test]
fn seal_origins_from_the_selected_providers() {
    use katlang_kernel::graph::Record;
    for order in ["A=B+P\nB=A+Q", "B=A+Q\nA=B+P"] {
        let a = observe(&format!("P(meta p)=p\nQ(p)=p\n{order}\nC=A+0\n0"));
        let q = a.selected().unwrap();
        assert_eq!(q.cycles.len(), 1);
        assert_eq!(q.cycles[0].equations.len(), 2);
        let mut providers = q.cycles[0]
            .roots
            .iter()
            .map(|r| r.provider.0)
            .collect::<Vec<_>>();
        let root = a.root.unwrap();
        providers.sort_unstable();
        let mut wanted = [find(&a, root, "P").0, find(&a, root, "Q").0];
        wanted.sort_unstable();
        assert_eq!(providers, wanted);
        for name in ["A", "B", "C"] {
            let ps = selected(&a, find(&a, root, name)).patterns;
            let p = a.program.items(ps)[0];
            assert!(p.origin.is_none());
            let PatternKind::Bind(b) = p.kind else {
                panic!()
            };
            assert!(matches!(b.record, Record::Cycle(0)));
        }
    }
    let a = observe("P(p)=p\nA=p+B+0\nB=A+P\n0");
    assert!(a.selected().unwrap().cycles.is_empty());
    let origin = |name: &str| {
        let ps = selected(&a, find(&a, a.root.unwrap(), name)).patterns;
        let PatternKind::Bind(b) = a.program.items(ps)[0].kind else {
            panic!()
        };
        let Record::Detected(n) = b.record else {
            panic!()
        };
        n.0
    };
    assert_eq!(origin("A"), origin("B"));
}
