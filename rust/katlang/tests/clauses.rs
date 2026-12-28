//! What a [clause that loads a module][law] reports before it is selected,
//! and after. A read is judged early only if no module of the clause can
//! change a step of its path.
//! conformance: never-passing-read-static-receiver, never-passing-read-through-reference.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::DiagnosticCode as Code;
use katlang::modules::{Inputs, Limits, Prepared, Resource, Response, Status, prepare};

const URL: &str = "https://modules.example/m.kat";
const HELD: &str = "https://modules.example/held.kat";
const OWNER: &str = "G(x) = {\n    public F(z) = z + x\n    0\n}\n";

fn units(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

fn unit(url: &str, source: &str) -> Resource {
    Resource {
        canonical: units(url),
        aliases: vec![],
        response: Response::Source(units(source)),
    }
}

fn read(program: &str, module: &str) -> Prepared {
    let text = program
        .replace("$OPEN", &format!("open '{URL}'"))
        .replace("$MODULE", &format!("'{URL}'"))
        .replace("$LOAD", &format!("load('{URL}')"))
        .replace("$HELD", &format!("load('{HELD}')"));
    prepare(
        &text,
        Inputs {
            resources: vec![unit(URL, module), unit(HELD, &format!("public {OWNER}"))],
            limits: Limits::standard(),
        },
        100,
    )
}

type Place = [usize; 4];

fn denied(p: &Prepared) -> Vec<(Place, String)> {
    assert_eq!(p.status(), Status::Rejected, "{:?}", p.diagnostics());
    p.diagnostics()
        .unwrap()
        .into_iter()
        .map(|d| {
            assert_eq!(d.code, Code::LocalOnlyProperty, "{d:?}");
            let s = d.span.unwrap();
            (
                [s.start.line, s.start.column, s.end.line, s.end.column],
                d.message,
            )
        })
        .collect()
}

fn needs(member: &str, receiver: &str, owner: &str, parameter: &str) -> String {
    format!(
        "Property '{member}' on `{receiver}` is local-only because it depends on parameter \
         '{parameter}' of `{owner}`, and no call of `{owner}` can be active where this read is written."
    )
}

fn hidden(member: &str, receiver: &str) -> String {
    format!(
        "Property '{member}' on `{receiver}` is local-only because properties defined inside \
         conditional algorithms are not publicly visible."
    )
}

#[test]
fn a_read_that_no_module_can_change_is_reported_early() {
    let rows: [(String, Place, String); 8] = [
        (
            format!("{OWNER}H(0) = 42\nH(n) = {{\n    $OPEN\n    G.F(n)\n}}\nH(0)"),
            [8, 5, 8, 11],
            needs("F", "G", "G", "x"),
        ),
        // The block heads a target of the clause's own list, beside the module.
        (
            "H(0) = 42\nH(n) = {\n    open { public S(x) = {\n        public Sub = {\n            public V = 1\n            x\n        }\n        0\n    }\n    0 }.S.Sub, $MODULE\n    n\n}\nH(0)".into(),
            [3, 10, 10, 14],
            needs("Sub", "{ … }.S", "S", "x"),
        ),
        // Every step of the path is a declaration that the clause writes.
        (
            "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    P = {\n        public B(x) = {\n            public C = x\n            2\n        }\n        if(false, P.B.C, 1)\n    }\n    P\n}\nH(0)".into(),
            [9, 19, 9, 24],
            needs("C", "P.B", "B", "x"),
        ),
        // The nearest level that provides a name decides it.
        (
            "L = { public A = 1 }\nH(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = { open L\n        public W = x + A\n        0\n    }\n    S.W\n}\nH(0)".into(),
            [9, 5, 9, 8],
            needs("W", "S", "S", "x"),
        ),
        // A load value supplies no bare name, so the list of T is known.
        (
            "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    T = x * 2\n    S(x) = {\n        public W = T + 1\n        0\n    }\n    S.W\n}\nH(0)".into(),
            [9, 5, 9, 8],
            needs("W", "S", "S", "x"),
        ),
        (
            "H(0) = 42\nH(n) = {\n    $OPEN\n    B(0) = 0\n    B(m) = {\n        public Box = m\n        0\n    }\n    if(false, B.Box, n)\n}\nH(0)".into(),
            [9, 15, 9, 20],
            hidden("Box", "B"),
        ),
        (
            format!("{OWNER}H(0) = 42\nH(n) = {{\n    $OPEN\n    D(0) = 7\n    D(j) = {{\n        Tmp = $LOAD\n        G.F(j)\n    }}\n    D(n)\n}}\nH(0)"),
            [11, 9, 11, 15],
            needs("F", "G", "G", "x"),
        ),
        // A module that the program itself loads is part of its text.
        (
            "E = $HELD\nR = E.G\nH(0) = 42\nH(n) = {\n    $OPEN\n    R.F(n)\n}\nH(0)".into(),
            [6, 5, 6, 11],
            needs("F", "R", "G", "x"),
        ),
    ];
    for (program, place, message) in rows {
        let p = read(&program, "public A = 1");
        assert_eq!(denied(&p), [(place, message)], "{program}");
        let held = program.contains("$HELD");
        assert_eq!(p.requests().len(), usize::from(held), "{program}");
    }
}

#[test]
fn every_fixed_read_of_one_clause_is_reported_once() {
    let program = format!(
        "{OWNER}H(0) = 42\nH(n) = {{\n    $OPEN\n    S(x) = {{\n        public W = x\n        0\n    }}\n    G.F(n) + S.W + M.F(n) + S.W + G.F(1)\n}}\nH(0)"
    );
    let (f, w) = (needs("F", "G", "G", "x"), needs("W", "S", "S", "x"));
    assert_eq!(
        denied(&read(&program, "public A = 1")),
        [
            ([12, 5, 12, 11], f.clone()),
            ([12, 14, 12, 17], w.clone()),
            ([12, 29, 12, 32], w),
            ([12, 35, 12, 41], f),
        ]
    );
}

/// The text of a clause that reads `S.W`, where `S` has the members given.
fn supplier(callee: &str, members: &str) -> String {
    format!(
        "H(0) = 42\nH(n) = {{\n    {callee}\n    S(x) = {{\n        {members}\n        0\n    }}\n    S.W\n}}\nH(0)"
    )
}

#[test]
fn a_read_that_a_module_can_change_waits() {
    const T: &str = "$OPEN\n    T = x * 2";
    let rows: [String; 12] = [
        // The head comes from an open, and a nearer one can supply it.
        "open L\nL = { public G(x) = {\n    public P(z) = z + x\n    0\n  } }\nH(0) = 42\nH(n) = {\n  $OPEN\n  G.P(1)\n}\nH(0)".into(),
        "open L\nL = {\n    public F(0) = 0\n    public F(n) = { public Box = n\n        0 }\n}\nP = { public R = F }\nH(0) = 42\nH(n) = {\n    $OPEN\n    P.R.Box\n}\nH(0)".into(),
        "H(0) = 42\nH(n) = {\n    $OPEN\n    M.F(n)\n}\nH(0)".into(),
        "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Tmp.G.F(n)\n}\nH(0)".into(),
        // A module that supplies x takes it out of the list of T.
        supplier(T, "public W = T + 1"),
        supplier(T, "Q = { public Sub = { public P = 4\n            T + 1 } }\n        public W = { open Q.Sub\n            5 }"),
        supplier(T, "open Q.Sub, O\n        O = { public V = 5 }\n        Q = { public Sub = { public P = 4\n            T + 1 } }\n        public W = V"),
        supplier(T, "Q(0) = 1\n        Q(m) = T + m\n        public W = Q(1)"),
        supplier(T, "a, b = T + 1, 2\n        public W = a"),
        supplier("$OPEN", "public W = x.A"),
        // The member decides whether P comes to infer c.
        "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    M(v) = v\n    P = {\n        T = c * 2\n        public S = { public W = T + 1 }\n        Q = Tmp.M\n        Q.c\n    }\n    if(false, P.S.W, n)\n}\nH(0)".into(),
        "O = { public c = 7 }\nL = { public X = { public c = 5 } }\nH(0) = 42\nH(n) = {\n    open L\n    P = {\n        B = { $OPEN\n            public Q = X }\n        S(x) = {\n            public K = { open O\n                c + x }\n            0\n        }\n        B.Q.c\n    }\n    if(false, P.S.K, n)\n}\nH(0)".into(),
    ];
    for program in rows {
        let p = read(&program, "public x = 3");
        assert_eq!(p.status(), Status::Admitted, "{program}");
        assert!(p.diagnostics().unwrap().is_empty(), "{program}");
        assert!(p.requests().is_empty(), "{program}");
        assert_eq!(p.pending().len(), 1, "{program}");
    }
}

fn select(p: Prepared) -> Prepared {
    let pending = p.pending();
    assert_eq!(pending.len(), 1);
    p.require(pending[0]).unwrap()
}

#[test]
fn the_module_decides_a_read_that_waited() {
    let opened = "open L\nL = { public G(x) = {\n    public P(z) = z + x\n    0\n  } }\nH(0) = 42\nH(n) = {\n  $OPEN\n  G.P(1)\n}\nH(0)";
    let member = supplier("$OPEN\n    T = x * 2", "public W = T + 1");
    for (program, passes, refused, place, message) in [
        (
            opened,
            "public G = { public P(z) = z * 2 }",
            "public A = 1",
            [9, 3, 9, 9],
            needs("P", "G", "G", "x"),
        ),
        (
            member.as_str(),
            "public x = 3",
            "public y = 3",
            [9, 5, 9, 8],
            needs("W", "S", "S", "x"),
        ),
    ] {
        let p = select(read(program, passes));
        assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
        assert_eq!(p.requests(), [units(URL)]);
        let q = select(read(program, refused));
        assert_eq!(denied(&q), [(place, message)]);
    }
}

#[test]
fn a_refused_selection_belongs_to_its_clause() {
    // The cycle of A and B lies only in the clause, and its module can break it.
    let program = "L = {\n    public X(x) = x\n    public Y(y) = y\n}\nW = q + 1\nG(q) = {\n    open L\n    F(0) = 0\n    F(n) = {\n        $OPEN\n        A = B + X\n        B = A + Y\n        7\n    }\n    R = F(1)\n    R\n}\nG(1), G(2)";
    let p = read(program, "public X = 1\npublic Y = 2");
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    assert!(p.diagnostics().unwrap().is_empty());
    let p = select(p);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    let p = select(read(program, "public Z = 1"));
    assert_eq!(p.status(), Status::Rejected);
    let lines: Vec<_> = p
        .diagnostics()
        .unwrap()
        .iter()
        .map(|d| (d.code, d.span.unwrap().start.line))
        .collect();
    let code = Code::SelfDependentInferredParameters;
    assert_eq!(lines, [(code, 11), (code, 12)]);
}

#[test]
fn an_eager_refusal_leaves_the_clauses_unjudged() {
    let program = "X(x) = x\nY(y) = y\nA = B + X\nB = A + Y\nF(0) = 0\nF(n) = {\n    M = $LOAD\n    C = E + X\n    E = C + Y\n    0\n}\n0";
    let p = read(program, "public Z = 1");
    assert_eq!(p.status(), Status::Rejected);
    let lines: Vec<_> = p
        .diagnostics()
        .unwrap()
        .iter()
        .map(|d| (d.code, d.span.unwrap().start.line))
        .collect();
    let code = Code::SelfDependentInferredParameters;
    assert_eq!(lines, [(code, 3), (code, 4)]);
}
