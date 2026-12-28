//! A clause that loads a module is completed when the program selects it.
//! [Each selection is an operation of its own][law]. It judges the clause
//! and what the clause loads, has its own reports, and leaves the program
//! as it was if it fails.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::DiagnosticCode as Code;
use katlang::host::Reason;
use katlang::modules::{Inputs, Limits, Prepared, Resource, Response, Status, prepare};
use katlang::{Notice, Span};

fn units(text: &str) -> Vec<u16> {
    text.encode_utf16().collect()
}

fn read(source: &str, modules: &[(&str, &str)], capacity: usize) -> Prepared {
    let resources = modules
        .iter()
        .map(|&(url, text)| Resource {
            canonical: units(url),
            aliases: Vec::new(),
            response: Response::Source(units(text)),
        })
        .collect();
    let limits = Limits::standard();
    prepare(source, Inputs { resources, limits }, capacity)
}

fn admitted(source: &str, modules: &[(&str, &str)]) -> Prepared {
    let p = read(source, modules, 100);
    assert_eq!(
        p.status(),
        Status::Admitted,
        "{source}\n{:?}",
        p.diagnostics()
    );
    p
}

/// Ask for one of the clauses that wait, in the order of the text.
fn ask(p: Prepared, index: usize) -> Prepared {
    let clause = p.pending()[index];
    p.require(clause).unwrap()
}

type Place = [usize; 4];

fn extent(s: Span) -> Place {
    [s.start.line, s.start.column, s.end.line, s.end.column]
}

fn place(d: &Notice) -> Place {
    extent(d.span.unwrap())
}

/// The code, the place and the message of each report of this selection.
fn refused(p: &Prepared) -> Vec<(Code, Place, String)> {
    let list = p.diagnostics().unwrap();
    assert_eq!(p.status(), Status::Rejected, "{list:?}");
    assert!(p.root_inputs().is_none());
    list.into_iter()
        .map(|d| (d.code, place(&d), d.message))
        .collect()
}

/// The only report of a selection that found an undeclared name.
fn unknown(p: &Prepared, name: &str) -> Place {
    let list = refused(p);
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(list[0].0, Code::UndeclaredIdentifier);
    assert!(list[0].2.contains(&format!("'{name}'")), "{}", list[0].2);
    list[0].1
}

fn requested(p: &Prepared) -> Vec<String> {
    p.requests()
        .into_iter()
        .map(|s| String::from_utf16(s).unwrap())
        .collect()
}

#[test]
fn every_selection_has_reports_and_a_capacity_of_its_own() {
    let family = "H(0) = 42\nH(n) = {\nopen 'm'\nn + Missing\n}\nH(1)";
    let warned = "F(x) = 1\nF(0) = 2\n";
    let truncated = "F(x) = 1\nF(0) = 2\nF(1) = 3\n";
    for (before, kept) in [("", 0), (warned, 1), (truncated, 2)] {
        // One report is kept. A marker stands for the others.
        let source = format!("{before}{family}");
        let mut p = read(&source, &[("m", "public A = 1")], 1);
        assert_eq!(p.status(), Status::Admitted);
        assert_eq!(p.diagnostics().unwrap().len(), kept);
        let line = before.lines().count() + 4;
        for _ in 0..2 {
            p = ask(p, 0);
            assert_eq!(unknown(&p, "Missing"), [line, 5, line, 12]);
            assert_eq!(requested(&p), ["m"]);
        }
    }
    let two = "H(0) = 42\nH(n) = {\nopen 'm'\nn + Missing + Other\n}\nH(1)";
    let mut p = read(two, &[("m", "public A = 1")], 1);
    for _ in 0..2 {
        p = ask(p, 0);
        let codes: Vec<_> = p.diagnostics().unwrap().iter().map(|d| d.code).collect();
        assert_eq!(
            codes,
            [Code::UndeclaredIdentifier, Code::DiagnosticCountExceeded]
        );
    }
}

// Nothing can open a module that has a parameter. This is found after the
// names of the clause, and only if all of them are known.
#[test]
fn a_selection_ends_with_the_stage_that_refuses_it() {
    let modules = [("m", "x")];
    let p = ask(
        admitted(
            "H(0) = 42\nH(n) = {\nopen 'm'\nn + Missing\n}\nH(1)",
            &modules,
        ),
        0,
    );
    assert_eq!(unknown(&p, "Missing"), [4, 5, 4, 12]);
    let p = ask(
        admitted("H(0) = 42\nH(n) = {\nopen 'm'\nn\n}\nH(1)", &modules),
        0,
    );
    let list = refused(&p);
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!((list[0].0, list[0].1), (Code::IllegalInOpen, [3, 6, 3, 9]));
}

#[test]
fn a_failed_selection_leaves_its_modules_for_the_next_one() {
    // The first clause has an error of its own, so the second still joins.
    let source = "F(0) = {\nopen 'm'\nMissing\n}\nF(1) = {\nopen 'm'\nValue\n}\nF(n) = n\nF(2)";
    let p = ask(admitted(source, &[("m", "public Value = 7")]), 0);
    assert_eq!(unknown(&p, "Missing"), [3, 1, 3, 8]);
    let p = ask(p, 1);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    assert_eq!(p.pending().len(), 1);
    assert_eq!(requested(&p), ["m"]);
    // The module has the error. Each selection reports it at its own load.
    let mut p = admitted(source, &[("m", "public Value = 7\nG() = typo")]);
    for (clause, line) in [(1, 6), (0, 2), (1, 6)] {
        p = ask(p, clause);
        let list = refused(&p);
        assert_eq!(list[0].0, Code::UndeclaredIdentifier);
        assert_eq!(list[0].1, [line, 6, line, 9]);
        assert!(list[0].2.starts_with("[while loading m] "));
        assert_eq!(requested(&p), ["m"]);
    }
}

// The second module holds the first one. A selection of the first alone
// must not take it away from the second.
#[test]
fn a_module_that_waits_keeps_what_it_imports() {
    let source = "E(0) = {\nopen 'b'\nW\n}\nE(1) = {\nopen 'a'\nW\n}\nE(2) = {\nopen 'b'\nT\n}\nE(n) = n\nE(3)";
    for (inner, faulty) in [("G(0) = 5\nG(k) = k\n4", false), ("G(0) = k\n4", true)] {
        let mut p = admitted(source, &[("a", inner), ("b", "public T = load('a')\n1")]);
        for (clause, line) in [(0, 2), (1, 6), (2, 10)] {
            p = ask(p, clause);
            if faulty {
                // The error of the inner module stands at the load of the
                // outer one, or at its own load in the second clause.
                let list = refused(&p);
                assert!(list[0].2.starts_with("[while loading a] "), "{list:?}");
                assert_eq!(list[0].1[0], line);
            } else if clause == 2 {
                assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
            } else {
                unknown(&p, "W");
            }
        }
        assert_eq!(requested(&p), ["b", "a"]);
    }
}

// A provisional clause belongs to the same resolution as the enclosing
// declarations. A value load cannot change which marked declaration P is.
// This is the fixed verdict in FixedVerdictTests, with a shorter URL.
#[test]
fn a_provisional_read_is_in_the_same_operation_as_the_enclosing_marker() {
    let source = "Q(x) = [x]\nP* = Q + 0\nAdd(a, b) = a + b\nInc(x) = x + 1\n\
        H(0) = 42\nH(n) = {\n    Tmp = load('m')\n    G = reduce(P, Add, Inc)\n    n\n}\nH(0)";
    let pending = read(source, &[("m", "public A = 1")], 100);
    assert!(requested(&pending).is_empty());
    let list = refused(&pending);
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(
        (list[0].0, list[0].1),
        (Code::OutputSpreadReferenceNeedsCall, [8, 16, 8, 17])
    );

    // A written call already determines the role of the later arguments.
    let called = source.replace("reduce(P,", "reduce(P(n),");
    let ready = admitted(&called, &[("m", "public A = 1")]);
    assert!(requested(&ready).is_empty());
    assert_eq!(ready.pending().len(), 1);
}

// An unresolved signature is not a written call. The role of Inc still
// depends on whether P lifts, even across a marked, pending declaration.
#[test]
fn an_undecided_marked_reference_preserves_the_later_argument_positions() {
    let source = "O = { public c = { public c = 7 } }
Q(x) = [x]
P* = Q + 0
Inc(x) = x + 1
H(0) = 42
H(n) = {
    Tmp = load('m')
    Add* = {
        B = {
            open O
            T = Tmp
            public K = c
        }
        B.K.c
    }
    G(x) = reduce(P, Add, Inc)
    n
}
H(0)";
    let modules = [("m", "public A = 1")];
    let dotted = source
        .replace("Add* = {", "Lib = { public Add* = {")
        .replace("    }\n    G(x)", "    } }\n    G(x)")
        .replace("P, Add, Inc", "P, Lib.Add, Inc");
    let value = source.replace("reduce(P, Add, Inc)", "repeat(Inc, 1, Add, P, Inc)");
    for (program, column) in [
        (source.to_owned(), 19),
        (source.replace("Add* =", "Add ="), 19),
        (dotted, 19),
        (value, 32),
    ] {
        let p = read(&program, &modules, 100);
        assert!(requested(&p).is_empty());
        let list = refused(&p);
        assert_eq!(list.len(), 1, "{program}\n{list:?}");
        assert_eq!(list[0].0, Code::OutputSpreadReferenceNeedsCall);
        assert_eq!(list[0].1, [16, column, 16, column + 1]);
    }

    // An extension without parentheses really calls its fallback. Its
    // output spreads and hides the position of Inc in either case.
    let extension = source
        .replace("Q(x) =", "Dup(y)* = [y]\nQ(x) =")
        .replace("P, Add, Inc", "P, 4.Dup, Inc");
    for program in [extension, source.replace("P, Add, Inc", "P(x), Add, Inc")] {
        let p = admitted(&program, &modules);
        assert!(requested(&p).is_empty());
        assert_eq!(p.pending().len(), 1);
    }
}

// What `P` receives is final if an earlier operation finished `P`. In its
// own operation it still depends on the inference around the call.
#[test]
fn a_marked_declaration_needs_a_call_until_it_is_finished() {
    let modules = [("m", "public Inc(x) = x + 1")];
    let first = "Q(y) = [[y]]\nAdd(a, b) = a + b\n";
    let clause = "H(y, x) = reduce(P, Add, Inc)\n0\n}\nF(n) = n\nF(0)";
    let around = format!("{first}P* = Q[0]\nF(0) = {{\nopen 'm'\n{clause}");
    let p = ask(admitted(&around, &modules), 0);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    let inside = format!("{first}F(0) = {{\nopen 'm'\nP* = Q[0]\n{clause}");
    let list = refused(&ask(admitted(&inside, &modules), 0));
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(
        (list[0].0, list[0].1),
        (Code::OutputSpreadReferenceNeedsCall, [6, 18, 6, 19])
    );
}

// The outer selection reads the text of the inner clause again, and does
// not judge it a second time. New text is judged when it arrives.
#[test]
fn a_nested_clause_is_judged_with_the_clause_that_writes_it() {
    let source =
        "S(0) = 0\nS(1) = {\nopen 'm'\nM(0) = 0\nM(k) = {\nT = load('s')\nacc\n}\nM(0)\n}\nS(1)";
    let p = ask(admitted(source, &[("m", "public A = 1"), ("s", "1")]), 0);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    assert!(p.diagnostics().unwrap().is_empty());
    let p = ask(p, 0);
    assert_eq!(unknown(&p, "acc"), [7, 1, 7, 4]);
    assert_eq!(requested(&p), ["m", "s"]);

    let source = "H(0) = 0\nH(n) = {\nopen 'm'\nA\n}\nH(1)";
    let module = "public A = K(0)\nK(0) = 0\nK(k) = {\nT = load('s')\nTypo\n}";
    let p = ask(admitted(source, &[("m", module), ("s", "1")]), 0);
    assert_eq!(unknown(&p, "Typo"), [3, 6, 3, 9]);
    assert_eq!(requested(&p), ["m"]);
}

// A root that only names a declaration is still no provider of the names
// inside that declaration.
#[test]
fn a_selected_module_provides_its_own_declarations() {
    for open in ["open 'm'", "open M\nM = load('m')"] {
        let source = format!("F(0) = 0\nF(n) = {{\n{open}\nX + n\n}}\nF(0)");
        let lines = open.lines().count() + 3;
        let p = ask(admitted(&source, &[("m", "L = { public X = 1 }\nL")]), 0);
        assert_eq!(unknown(&p, "X"), [lines, 1, lines, 2]);
        let p = ask(
            admitted(&source, &[("m", "public X = 2\nL = { public X = 1 }\nL")]),
            0,
        );
        assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    }
}

#[test]
fn the_right_side_of_a_deconstruction_belongs_to_its_clause() {
    // `E` may come from the module. Until then `B` seems to need it.
    let source = "Z(1) = 1\nZ(a) = {\nopen 'm'\nB = {\nD = E\nE\n}\nP, Q = B.D, 1\nQ\n}\nZ(2)";
    let p = ask(admitted(source, &[("m", "public E = 7")]), 0);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
    let p = ask(admitted(source, &[("m", "public Other = 7")]), 0);
    let list = refused(&p);
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(
        (list[0].0, list[0].1),
        (Code::LocalOnlyProperty, [8, 8, 8, 11])
    );
    // No module can change this one, so the program itself is refused.
    let fixed = source.replace("B = {\nD = E\nE\n}", "B(E) = {\nD = E\nE\n}");
    let p = read(&fixed, &[("m", "public E = 7")], 100);
    let list = refused(&p);
    assert_eq!(list.len(), 1, "{list:?}");
    assert_eq!(
        (list[0].0, list[0].1),
        (Code::LocalOnlyProperty, [8, 8, 8, 11])
    );
    assert!(requested(&p).is_empty());

    let source = "F(0) = 0\nF(n) = {\nopen 'm'\na, b = Pair\nSum + a + b + n\n}\nF(0)";
    let module = "public Pair = 1, 2\nc, d = Pair\npublic Sum = c + d";
    let p = ask(admitted(source, &[("m", module)]), 0);
    assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
}

fn too_deep(p: &Prepared) -> Place {
    let Status::AdmissionError(found) = p.status() else {
        panic!("{:?} {:?}", p.status(), p.diagnostics())
    };
    assert_eq!(found.refusal.reason, Reason::AstDepthLimitExceeded(300));
    assert!(p.diagnostics().unwrap().is_empty());
    assert!(p.root_inputs().is_none());
    extent(found.span.unwrap())
}

// A run counts four levels for a call through a dot. Both bodies are
// within the limit of the front end.
#[test]
fn a_body_that_is_too_deep_for_a_run_is_refused_when_it_joins() {
    let source = "H(0) = 42\nH(n) = {\nopen 'm'\nA\n}\nH(1)";
    for (calls, joins) in [(70, true), (90, false)] {
        let text = format!(
            "public A = {}1{}",
            "Math.Abs(".repeat(calls),
            ")".repeat(calls)
        );
        let mut p = ask(admitted(source, &[("m", &text)]), 0);
        if joins {
            assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
            continue;
        }
        // The text of a module has no place in the document. Its import
        // has. The loaded body is kept, so nothing is loaded again.
        for _ in 0..2 {
            assert_eq!(too_deep(&p), [3, 6, 3, 9]);
            assert_eq!(requested(&p), ["m"]);
            p = ask(p, 0);
        }
    }
}

// Nothing selects the clause. The run still counts the text that waits.
#[test]
fn a_run_measures_a_clause_before_it_is_selected() {
    for (minuses, runs) in [(284, true), (285, false)] {
        let source = format!(
            "G = 1 + {{\nF(0) = 0\nF(n) = {{\nopen 'm'\nT = A + n\n{}T\n}}\nF(0)\n}}\nG",
            "-".repeat(minuses)
        );
        let p = read(&source, &[("m", "public A = 1")], 100);
        if runs {
            assert_eq!(p.status(), Status::Admitted, "{:?}", p.diagnostics());
        } else {
            assert_eq!(too_deep(&p)[0], 6);
        }
        assert!(requested(&p).is_empty());
    }
}
