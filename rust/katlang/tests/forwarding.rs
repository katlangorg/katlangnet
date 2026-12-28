//! A clause can load a module that takes a parameter of the declaration
//! around the clause. The family was classified without that module, so
//! [the selection is refused][law] and asks for a written argument.
//! The programs are those of `DeferredBranchForwardingRefusalTests`.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::DiagnosticCode::DeferredBranchForwardsEnclosingParameter as Forwards;
use katlang::modules::{Inputs, Limits, Prepared, Resource, Response, Status, prepare};
use katlang::{Notice, Severity};

const LIBRARY: [(&str, &str); 6] = [
    ("xy", "public X = 1\npublic Y = 2"),
    ("m", "public X = y * 10"),
    ("a", "public A0 = 1"),
    ("s", "public Z = 5"),
    ("m2", "public X2 = y * 10 + z"),
    (
        "outer",
        "public Outer(y) = {\nF(0) = 0\nF(n) = { open 'm'\nX }\nF(1)\n}",
    ),
];

const EXPLICIT: &str = "A branch that loads its module on demand passes enclosing parameters to what its module provides only explicitly: ";

fn units(text: &str) -> Vec<u16> {
    text.encode_utf16().collect()
}

fn read(source: &str) -> Prepared {
    let resources = LIBRARY
        .iter()
        .map(|(url, text)| Resource {
            canonical: units(url),
            aliases: Vec::new(),
            response: Response::Source(units(text)),
        })
        .collect();
    let limits = Limits::standard();
    let p = prepare(source, Inputs { resources, limits }, 100);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    p
}

/// Ask for every clause that waits, until one is refused.
fn select(mut p: Prepared) -> Prepared {
    while let Some(&clause) = p.pending().first() {
        if p.status() != Status::Admitted {
            break;
        }
        p = p.require(clause).unwrap();
    }
    p
}

fn only(p: &Prepared, source: &str) -> Notice {
    let mut list = p.diagnostics().unwrap();
    assert_eq!(list.len(), 1, "{source}\n{list:?}");
    assert_eq!(p.status(), Status::Rejected);
    assert!(p.root_inputs().is_none());
    assert_eq!(
        (list[0].severity, list[0].code),
        (Severity::Error, Forwards)
    );
    list.remove(0)
}

/// Where a text stands on the one line that has exactly this content.
fn place(source: &str, line: &str, text: &str) -> [usize; 4] {
    let found: Vec<_> = source.lines().enumerate().filter(|l| l.1 == line).collect();
    assert_eq!(found.len(), 1, "{line}");
    let row = found[0].0 + 1;
    let start = line.find(text).unwrap() + 1;
    [row, start, row, start + text.len()]
}

fn span(d: &Notice) -> [usize; 4] {
    let s = d.span.unwrap();
    [s.start.line, s.start.column, s.end.line, s.end.column]
}

/// `G(y)` with a family whose second clause loads a module.
fn family(first: &str, open: &str, body: &str) -> String {
    format!(
        "G(y) = {{\nF(0) = {first}\nF(n) = {{ {open}\n{body} }}\nR = F(1)\nR\n}}\nG(1), G(2)\nW = y + 1\nL = {{ public X = y * 100 }}"
    )
}

#[test]
fn an_implicit_argument_through_a_module_is_refused_at_its_reference() {
    let nested = "G(y) = {\nF(0) = 0\nF(n) = { open 'a'\nH(0) = 0\nH(k) = { open 'm'\nX }\nQ = H(A0)\nQ }\nF(1)\n}\nG(1), G(2)";
    let binder = "H(0) = 0\nH(y) = {\nF(0) = 0\nF(n) = { open 'm'\nX }\nR = F(1)\nR\n}\nH(1), H(2)";
    let member = family("0", "M = load('m')", "M.X");
    for (source, line, callee, requests) in [
        (family("0", "open 'm'", "X"), "X }", "X", vec!["m"]),
        (member, "M.X }", "M.X", vec!["m"]),
        (binder.to_owned(), "X }", "X", vec!["m"]),
        (nested.to_owned(), "X }", "X", vec!["a", "m"]),
        (family("0", "open 'm'", "P = X\nP"), "P }", "P", vec!["m"]),
        (family("0", "open 'm'", "X + n"), "X + n }", "X", vec!["m"]),
        (
            family("0", "open M", "M = load('m')\nX + n"),
            "X + n }",
            "X",
            vec!["m"],
        ),
        (
            family("0", "open P", "M = load('m')\nP = M\nX"),
            "X }",
            "X",
            vec!["m"],
        ),
        (
            family("0", "open 'm'", "P = X\nQ = P\nQ + n"),
            "Q + n }",
            "Q",
            vec!["m"],
        ),
        (
            family("0", "open 'm'", "P = X + 1\nP"),
            "P = X + 1",
            "X",
            vec!["m"],
        ),
        (
            family("0", "open 'm'", "B = { T = X + 1\nT }\nB"),
            "B = { T = X + 1",
            "X",
            vec!["m"],
        ),
    ] {
        let p = select(read(&source));
        let d = only(&p, &source);
        assert_eq!(
            d.message,
            format!(
                "'{callee}' would receive the enclosing parameter 'y' implicitly through a module this branch loads on demand. {EXPLICIT}write {callee}(y)."
            ),
            "{source}"
        );
        assert_eq!(span(&d), place(&source, line, callee), "{source}");
        assert!(d.module.is_none());
        let asked: Vec<_> = requests.into_iter().map(units).collect();
        assert_eq!(p.requests(), asked, "{source}");
    }
}

#[test]
fn a_parameter_that_the_family_already_needs_can_be_passed_on() {
    let own = "G(y) = {\nF(0) = 0\nF(n) = { open 'm'\nK(y) = X + 0\nK(n) }\nR = F(1)\nR\n}\nG(1), G(2), G.R";
    let binder = "G(y) = {\nF(0) = 0\nF(y) = { open 'm'\nX }\nR = F(7)\nR\n}\nG(1), G(2), G.R";
    let around =
        "G(y) = {\nW = y * 3\nF(0) = 0\nF(n) = { open 's'\nW + Z }\nR = F(1)\nR\n}\nG(1), G(2)";
    let inner = "W = y + 1\nG(y) = {\nF(0) = 0\nF(n) = { open 'a'\nH(0) = 0\nH(k) = { open 's'\nW + Z }\nQ = H(A0)\nQ }\nR = F(1)\nR\n}\nG(1), G(2)";
    let mut sources = vec![
        own.to_owned(),
        binder.to_owned(),
        around.to_owned(),
        inner.to_owned(),
    ];
    for (first, open, body) in [
        // The argument is written, or the family reads the parameter.
        ("0", "open 'm'", "X(y)"),
        ("0", "open 'm'", "X + y * 0"),
        ("y * 0", "open 'm'", "X"),
        ("0", "open 's'", "Z"),
        // The program itself declares what takes the parameter.
        ("0", "open 's'", "W + Z"),
        ("0", "open 's'", "W"),
        ("0", "open 's'", "K(y) = y * 2\nK + Z"),
        ("0", "open 's'", "P = W\nP + Z"),
        ("0", "open 'm'", "W + X"),
        ("0", "open 'm'", "B = { open L\nX + 0 }\nB"),
        ("0", "open 'm'", "B = { open L\nX }\nB"),
        ("0", "M = load('s')", "W + M.Z"),
        ("0", "open 's'", "H(0) = W\nH(k) = W + k + Z\nH(n)"),
        ("0", "open 's'", "{ K = W + Z\nK }.K + 0"),
        (
            "0",
            "open 's'",
            "K = { open { public V = 40 }\nV + W }\nK + Z",
        ),
    ] {
        sources.push(family(first, open, body));
    }
    for source in sources {
        let p = select(read(&source));
        let seen = p.diagnostics().unwrap();
        assert_eq!(p.status(), Status::Admitted, "{source}\n{seen:?}");
        assert!(p.pending().is_empty() && seen.is_empty(), "{source}");
    }
}

#[test]
fn each_missing_parameter_is_reported_once_with_the_whole_call() {
    let source = "G(y, z) = {\nF(0) = 0\nF(n) = { open 'm2'\nX2 + X2 }\nF(1)\n}\nG(1, 2)";
    let p = select(read(source));
    let list = p.diagnostics().unwrap();
    assert_eq!(list.len(), 2, "{list:?}");
    for (d, parameter) in list.iter().zip(["y", "z"]) {
        assert_eq!(d.code, Forwards);
        assert_eq!(span(d), [4, 1, 4, 3]);
        assert_eq!(
            d.message,
            format!(
                "'X2' would receive the enclosing parameter '{parameter}' implicitly through a module this branch loads on demand. {EXPLICIT}write X2(y, z)."
            )
        );
    }
    let repaired = source.replace("X2 + X2", "X2(y, z) + X2(y, z)");
    assert_eq!(select(read(&repaired)).status(), Status::Admitted);
}

#[test]
fn a_callee_without_a_written_name_is_described() {
    let read_member = "{ public K = X }.K";
    for body in [read_member.to_owned(), format!("{read_member} + 0")] {
        let source = family("0", "open 'm'", &body);
        let p = select(read(&source));
        let d = only(&p, &source);
        assert_eq!(
            d.message,
            format!(
                "This branch would depend on the enclosing parameter 'y' implicitly through a module it loads on demand. {EXPLICIT}pass 'y' as a written argument where the branch uses what its module provides."
            )
        );
        let line = format!("{body} }}");
        assert_eq!(span(&d), place(&source, &line, read_member), "{source}");
    }
}

// Two bodies wait for each other until the module is known. The clause
// then forwards nothing in advance, not even to the program's own `W`,
// and no module is to blame for the refusal.
#[test]
fn an_undecided_group_is_named_as_the_reason() {
    let source = "L = { public X(x) = x\npublic Y(y) = y }\nW = q + 1\nG(q) = {\nopen L\nF(0) = 0\nF(n) = { open 'xy'\nA = B + X\nB = A + Y\nW }\nR = F(1)\nR\n}\nG(1), G(2)";
    let p = select(read(source));
    let d = only(&p, source);
    assert_eq!(
        d.message,
        "'W' would receive the enclosing parameter 'q' implicitly. This branch's implicit arguments could not be resolved before its module was loaded (the parameters of 'A' and 'B' cannot be decided without it), so it passes enclosing parameters only explicitly: write W(q)."
    );
    assert_eq!(span(&d), place(source, "W }", "W"));
    let literal = source.replace("\nW }", "\n7 }");
    assert_eq!(select(read(&literal)).status(), Status::Admitted);
}

#[test]
fn a_family_inside_a_module_is_refused_at_the_load_of_that_module() {
    let source = "open 'outer'\nOuter(1), Outer(2)";
    let p = select(read(source));
    let d = only(&p, source);
    assert_eq!(span(&d), [1, 6, 1, 13]);
    assert_eq!(d.module.unwrap().url, "outer");
    assert!(
        d.message.starts_with(
            "[while loading outer] 'X' would receive the enclosing parameter 'y' implicitly"
        ),
        "{}",
        d.message
    );
    assert!(d.message.ends_with("write X(y)."), "{}", d.message);
}

// `W` needs the `y` of `G`. The module would take the `y` of `K`.
#[test]
fn a_parameter_with_the_same_name_charges_nothing() {
    let source = "G(y) = {\nW = y + 1\nK(y) = {\nF(0) = 0\nF(n) = { open 'm'\nW + X }\nF(1)\n}\nK(5)\n}\nG(1)";
    let p = select(read(source));
    let d = only(&p, source);
    assert_eq!(span(&d), place(source, "W + X }", "X"));
    assert!(d.message.ends_with("write X(y)."), "{}", d.message);
    let near = source.replace("K(y) = {\n", "K(y) = {\nW = y + 2\n");
    assert_eq!(select(read(&near)).status(), Status::Admitted);
}

// The rule names the first call that the front end completed. The clause
// also writes one with its argument, in a declaration that no row reads.
#[test]
fn a_written_call_is_not_the_one_to_repair() {
    for (body, line, callee) in [
        ("N = X(y)\nX", "X }", "X"),
        ("N = X(y)\nK = X\nN2 = X([y])\nK", "K }", "K"),
        ("N = X(y) + 1\nX + n", "X + n }", "X"),
    ] {
        let source = family("0", "open 'm'", body);
        let p = select(read(&source));
        let d = only(&p, &source);
        assert_eq!(span(&d), place(&source, line, callee), "{source}");
        assert!(
            d.message.ends_with(&format!("write {callee}(y).")),
            "{}",
            d.message
        );
    }
}

// The first refusal is no answer for the call. The clause is asked for
// again and gives the same verdict without another request.
#[test]
fn a_refused_clause_can_be_asked_for_again() {
    let source = family("0", "open 'm'", "X");
    let first = select(read(&source));
    let seen = only(&first, &source);
    let clause = first.pending()[0];
    let second = first.require(clause).unwrap();
    assert_eq!(only(&second, &source), seen);
    assert_eq!(second.requests(), [units("m")]);
}
