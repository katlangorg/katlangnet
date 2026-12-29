//! How a [reference to a marked declaration][law] settles, and what it
//! decides for the arguments after it.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#declaration-level-output-spreading

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::{DiagnosticCode as Code, Outcome, eval};
use katlang_kernel::graph::{Instance, Spelling};
use katlang_kernel::scope::Ingress;
use katlang_kernel::{Analysis, run};
use std::fmt::Write;

#[path = "roles/required.rs"]
mod required;

fn analysis(source: &str) -> Analysis {
    run(&source.encode_utf16().collect::<Vec<_>>()).input
}

fn word(a: &Analysis, body: Instance) -> String {
    let Some(Ingress::Member(m)) = a.scopes.level(body).ingress else {
        panic!()
    };
    let g = &a.program;
    let Spelling::Text(s) = &g.names.words[g.property(m).name.0] else {
        panic!()
    };
    String::from_utf16(s).unwrap()
}

/// Every inserted call, as its writer and its callee.
fn lifted(source: &str) -> Vec<(String, String)> {
    let a = analysis(source);
    assert!(a.rewrites.complete, "{source}");
    let mut found: Vec<_> = a
        .rewrites
        .applications
        .iter()
        .map(|x| (word(&a, x.owner), word(&a, x.demand.callee)))
        .collect();
    found.sort();
    found
}

fn pair(a: &str, b: &str) -> (String, String) {
    (a.into(), b.into())
}

#[test]
fn a_closed_list_that_lacks_a_name_keeps_its_reference_a_read() {
    // P needs x and y. In F it cannot be called, so it is one argument, and
    // Inc is the initial value. With both names P is called and spread.
    let shared = "Q(y) = y\nP* = [x, Q]\nAdd(a, b) = a + b\nInc(x) = x + 1\n";
    let body = |list: &str, row: &str| format!("{shared}F({list}) = {row}\n0");
    for row in ["reduce(P, Add, Inc)", "P.reduce(Add, Inc)"] {
        assert_eq!(
            lifted(&body("x", row)),
            [pair("F", "Inc"), pair("P", "Q")],
            "{row}"
        );
        assert_eq!(
            lifted(&body("x, y", row)),
            [pair("F", "P"), pair("P", "Q")],
            "{row}"
        );
    }
    // The missing name can come from a level around the closed list.
    let nested = format!("{shared}G(y) = {{\n    F(x) = reduce(P, Add, Inc)\n    0\n}}\n0");
    assert_eq!(lifted(&nested), [pair("F", "P"), pair("P", "Q")]);
}

/// Where a marked reference needs a written call.
fn undecided(source: &str) -> Vec<(usize, usize)> {
    let outcome = eval(source).outcome;
    if matches!(outcome, Outcome::Unsupported { .. }) {
        return Vec::new();
    }
    let Outcome::SyntaxErrors(list) = outcome else {
        panic!("{source}: {outcome:?}")
    };
    list.iter()
        .map(|d| {
            assert_eq!(d.code, Code::OutputSpreadReferenceNeedsCall, "{d:?}");
            let at = d.span.unwrap().start;
            (at.line, at.column)
        })
        .collect()
}

#[test]
fn a_repeated_name_checks_both_graphs_for_possible_lifting() {
    for (declarations, use_site, needs_call) in [
        ("S = 1\nS = Q + 0", "S", true),
        ("S = Q + 0\nS = 1", "S", true),
        ("S = 1\nS = Q + 0", "S(1)", false),
        ("S = Q + 0\nS = 1", "S(1)", false),
        // Only one reading treats the argument as a value.
        ("S = 1\nS = sum", "S(Q)", true),
        ("S = sum\nS = 1", "S(Q)", true),
        ("S = reduce\nS = repeat", "S(1, Q)", true),
        ("S = repeat\nS = reduce", "S(1, Q)", true),
    ] {
        let text = format!(
            "Q(x) = [x]\n{declarations}\nP* = {use_site} + 0\nAdd(a, b) = a + b\nInc(x) = x + 1\nH = reduce(P, Add, Inc)\n0"
        );
        let Outcome::SyntaxErrors(list) = eval(&text).outcome else {
            panic!("{text}")
        };
        let mut expected = vec![Code::DuplicateProperty];
        if needs_call {
            expected.push(Code::OutputSpreadReferenceNeedsCall);
        }
        assert_eq!(
            list.iter().map(|d| d.code).collect::<Vec<_>>(),
            expected,
            "{text}"
        );
    }
}

#[test]
fn inference_must_not_decide_where_a_later_argument_goes() {
    let shared = "Q(y) = y\nAdd(a, b) = a + b\nInc(x) = x + 1\n";
    for (tail, places) in [
        ("P* = Q + 0\nH = reduce(P, Add, Inc)", vec![(5, 12)]),
        ("P* = Q + 0\nH = P.reduce(Add, Inc)", vec![(5, 5)]),
        ("P* = Q + 0\nH = reduce(P, P, P)", vec![(5, 12)]),
        // Without the name a closed list cannot call P, whatever is inferred.
        ("P* = Q + 0\nH() = reduce(P, Add, Inc)", vec![]),
        // A written call has its result spread. Nothing is open.
        ("P* = Q(1) + 0\nH = reduce(P, Add, Inc)", vec![]),
        ("P* = [1].map(Q)\nH = reduce(P, Add, Inc)", vec![]),
        // The rows of a block have a list of their own.
        ("P* = { Q + 0 } + 0\nH = reduce(P, Add, Inc)", vec![]),
    ] {
        let source = format!("{shared}{tail}\n0");
        assert_eq!(undecided(&source), places, "{source}");
    }
}

#[test]
fn an_undecided_route_or_link_can_still_lift() {
    let shared = "Q(y) = y\nAdd(a, b) = a + b\nInc(x) = x + 1\nOuter(r) = {\n";
    for (row, waits) in [
        ("r.repeat(Q)", true),
        // Nothing in the row can be called with a name.
        ("r.repeat(1)", false),
        // The fallback names a parameter-free callee position.
        ("r.other(Q)", false),
        ("r + 0", false),
    ] {
        let source = format!("{shared}    P* = {row}\n    H = reduce(P, Add, Inc)\n    0\n}}\n0");
        let expected = if waits { vec![(6, 16)] } else { vec![] };
        let found = undecided(&source);
        assert_eq!(found, expected, "{source}");
    }
    // A link behind a lifted receiver is classified by selection. The callee
    // of a link behind a constant is known.
    let link = |supply: &str| {
        format!(
            "Cap(meta op) = op\nId(v) = v\nF(p) = p\nL = Cap(Id({supply} + 0)).Algorithm\nQ(y) = [[y]]\nP* = Q[0]\nInc(x) = x + 1\nH = L.repeat(P, Inc)\n0"
        )
    };
    assert_eq!(undecided(&link("F")), [(8, 14)]);
    assert_eq!(undecided(&link("1")), []);
}

/// `n` links, each classified by the row of the next one around the ring.
fn ring(n: usize) -> String {
    let mut s = "Cap(meta op) = op\nId(v) = v\nD(z) = z\n".to_owned();
    for i in 0..n {
        writeln!(s, "L{i} = Cap(Id(K{i} + 0)).Algorithm").unwrap();
        writeln!(s, "K{i} = L{}.repeat(D) + 0", (i + 1) % n).unwrap();
    }
    s + "0"
}

/// `n` links that are settled one after another, below a small ring.
fn ladder(n: usize) -> String {
    let mut s =
        "Cap(meta op) = op\nId(v) = v\nD(z) = z\nC(a, *p) = a\nA0 = C + 0\nB(p) = p\nK0 = D + 0\n"
            .to_owned();
    for i in 1..=n {
        writeln!(s, "L{i} = Cap(Id(K{} + 0)).Algorithm", i - 1).unwrap();
        writeln!(s, "K{i} = L{i}.repeat(D) + 0").unwrap();
    }
    s.push_str(
        "Outer(a) = {\n\
         Lx = Cap(Id(Hx + 0)).Algorithm\nHx = Ln.repeat(A0) + B\n\
         Ln = Cap(Id(Hn + 0)).Algorithm\nHn = Lx.repeat(A0) + B\n\
         Lf = Cap(Id(Hf + 0)).Algorithm\nHf = Lf.repeat(A0) + Lx.repeat(A0) + B\n",
    );
    writeln!(s, "R = Hx + K{n}\n0\n}}\n0").unwrap();
    s
}

#[test]
fn only_links_classified_together_count_toward_their_limit() {
    // A settled link has one classification, however many there are.
    let outcome = eval(&ladder(70)).outcome;
    assert!(
        matches!(outcome, Outcome::Unsupported { .. }),
        "{outcome:?}"
    );
    let outcome = eval(&ring(61)).outcome;
    assert!(
        matches!(outcome, Outcome::Unsupported { .. }),
        "{outcome:?}"
    );
    let Outcome::SyntaxErrors(list) = eval(&ring(62)).outcome else {
        panic!()
    };
    assert_eq!(list.len(), 1);
    assert_eq!(list[0].code, Code::StaticStructureLimitExceeded);
    assert_eq!(list[0].span, None);
    assert_eq!(
        list[0].message,
        "Static structure analysis exceeded its resource bound. Signature selection would \
         enumerate 2^62 classifications of .Algorithm links. This limit is fixed: the count \
         doubles with each .Algorithm link classified together, and 2^62 or more is refused \
         whatever the size of the program or the host's static-structure envelope, so no host \
         setting raises or lowers it."
    );
}

#[test]
fn guarded_reads_of_fixed_zero_argument_callees_need_no_split() {
    // An external callee (written list), a lower equation and a collector
    // all accept zero arguments. The link still counts toward the limit.
    for declaration in ["C() = 5", "C = 5", "C(*xs) = xs"] {
        let mut source = format!("Cap(meta op) = op\nId(v) = v\n{declaration}\n");
        for i in 0..61 {
            writeln!(source, "L{i} = Cap(Id(S + 0)).Algorithm").unwrap();
        }
        let mut sum = String::new();
        for i in 0..61 {
            write!(sum, "L{i}.repeat(C) + ").unwrap();
        }
        let a = analysis(&format!("{source}S = {sum}0\n0"));
        assert!(a.rewrites.complete, "{declaration}");
        assert!(a.selection.refusals.is_empty());
        assert!(a.rewrites.applications.is_empty());
        assert!(a.selection.classifications > 0 && a.selection.classifications < 61);

        let over = format!("{source}L61 = Cap(Id(S + 0)).Algorithm\nS = {sum}L61.repeat(C) + 0\n0");
        let Outcome::SyntaxErrors(list) = eval(&over).outcome else {
            panic!()
        };
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].code, Code::StaticStructureLimitExceeded);
        assert!(list[0].message.contains("2^62"));
    }
}

fn supplied(module: Option<&str>) -> katlang::modules::Inputs {
    use katlang::modules::{Inputs, Limits, Resource, Response};

    let resources = module
        .into_iter()
        .map(|s| Resource {
            canonical: "m".encode_utf16().collect(),
            aliases: Vec::new(),
            response: Response::Source(s.encode_utf16().collect()),
        })
        .collect();
    Inputs {
        resources,
        limits: Limits::standard(),
    }
}

#[test]
fn the_static_limit_belongs_to_the_operation_even_when_reports_are_withheld() {
    use katlang::modules::{Status, prepare};
    use katlang_kernel::{Profile, budget, reports::Reason, with_policy};

    let source = format!("Lib = load('m')\nF() = typo\n{}", ring(62));
    let Outcome::SyntaxErrors(list) = eval(&source).outcome else {
        panic!("no downloader")
    };
    assert_eq!(
        list.iter().map(|d| d.code).collect::<Vec<_>>(),
        [
            Code::LoadElaborationUnavailable,
            Code::StaticStructureLimitExceeded
        ]
    );
    for (cap, last) in [
        (2, Code::StaticStructureLimitExceeded),
        (1, Code::DiagnosticCountExceeded),
    ] {
        let p = prepare(&source, supplied(None), cap);
        assert_eq!(p.status(), Status::StaticLimit);
        let reports = p.diagnostics().unwrap();
        assert_eq!(reports.len(), 2);
        assert_eq!(reports[0].code, Code::InvalidLoadUrl);
        assert_eq!(reports[1].code, last);
    }
    let input = with_policy(
        &source.encode_utf16().collect::<Vec<_>>(),
        1,
        Profile::Native,
        &[],
        budget::Policy {
            cancel_at: Some(1),
            ..budget::Policy::standard()
        },
    );
    assert!(matches!(input.meter.failure, Some(budget::Stop::Cancelled)));
    assert_eq!(input.reports.count, 1);
    assert!(!matches!(
        input.reports.prefix[0].reason,
        Reason::StaticLimit
    ));
    assert!(!input.modules.published);
}

#[test]
fn a_link_limit_keeps_earlier_reports_and_stops_at_the_failing_clause() {
    use Code::{StaticStructureLimitExceeded, UndeclaredIdentifier, UnforwardableParameter};
    use katlang::modules::{Status, prepare};

    let full = ring(62);
    let links = full.strip_suffix('0').unwrap();
    let before = "F(k) = k\nUse() = F\n";
    let tail = "Z(k) = k\nLater() = Z\n";
    let family = format!("H(0) = 42\nH(n) = {{\nLib = load('m')\n{links}n\n}}\n");
    for (source, expected) in [
        (
            format!("{links}F() = typo\n0"),
            vec![UndeclaredIdentifier, StaticStructureLimitExceeded],
        ),
        (
            format!("{before}{full}"),
            vec![StaticStructureLimitExceeded],
        ),
        (
            format!("{family}{tail}H(0)"),
            vec![StaticStructureLimitExceeded],
        ),
        (
            format!("{before}{family}{tail}H(0)"),
            vec![UnforwardableParameter, StaticStructureLimitExceeded],
        ),
        (
            format!("{before}Other() = undeclared\n{family}{tail}H(0)"),
            vec![
                UndeclaredIdentifier,
                UnforwardableParameter,
                StaticStructureLimitExceeded,
            ],
        ),
    ] {
        for cap in [10, 1] {
            let p = prepare(&source, supplied(Some("0")), cap);
            assert_eq!(p.status(), Status::StaticLimit);
            assert!(p.requests().is_empty());
            let actual: Vec<_> = p.diagnostics().unwrap().iter().map(|d| d.code).collect();
            if cap == 1 && expected.len() > 1 {
                assert_eq!(actual, [expected[0], Code::DiagnosticCountExceeded]);
            } else {
                assert_eq!(actual, expected);
            }
        }
    }

    let program = "H(0) = 42\nH(n) = {\nLib = load('m')\nn\n}\nH(0)";
    let module = format!("{links}Anon() = typo\n0");
    for (cap, last) in [
        (1, Code::DiagnosticCountExceeded),
        (2, StaticStructureLimitExceeded),
    ] {
        let p = prepare(program, supplied(Some(&module)), cap);
        assert_eq!(p.status(), Status::Admitted);
        let next = p.pending()[0];
        let selection = p.require(next).unwrap();
        assert_eq!(selection.status(), Status::StaticLimit);
        let seen: Vec<_> = selection
            .diagnostics()
            .unwrap()
            .iter()
            .map(|d| d.code)
            .collect();
        assert_eq!(seen, [UndeclaredIdentifier, last]);
    }
}

fn expensive(n: usize) -> String {
    let mut s = "Cap(meta op) = op\nId(v) = v\nD(z) = z\n".to_owned();
    let mut h = "H = 0".to_owned();
    for i in 0..n {
        writeln!(s, "L{i} = Cap(Id(K{i} + 0)).Algorithm").unwrap();
        writeln!(s, "K{i} = L{i}.repeat(D) + L{i}.repeat(H) + 0").unwrap();
        write!(h, " + K{i}").unwrap();
    }
    format!("{s}{h}\n")
}

fn pending_block(f: &str, body: &str) -> String {
    format!("{{\n{f}(0) = 42\n{f}(n) = {{\nTmp = load('m')\n{body}n\n}}\n{f}(0)\n}}")
}

#[test]
fn the_first_stopped_clause_follows_rewrite_order() {
    use Code::{
        DiagnosticCountExceeded, OutputSpreadReferenceNeedsCall, StaticStructureLimitExceeded,
    };
    use katlang::modules::{Status, prepare};

    let prelude = "Q(x) = [x]\nP* = Q + 0\nAdd(a, b) = a + b\nInc(x) = x + 1\n";
    let last = pending_block("H", ring(62).strip_suffix('0').unwrap());
    for (first, count, spread) in [
        (pending_block("G", "J = reduce(P, Add, Inc)\n"), 62, true),
        (
            pending_block("G", ring(63).strip_suffix('0').unwrap()),
            63,
            false,
        ),
    ] {
        for program in [
            format!("{prelude}a, b = {last}, 1\n{first}"),
            format!("{prelude}R(a, b) = a\n{last}.R({first})"),
        ] {
            for cap in [1000, 1] {
                let p = prepare(&program, supplied(Some("0")), cap);
                assert_eq!(p.status(), Status::StaticLimit);
                assert!(p.requests().is_empty());
                let reports = p.diagnostics().unwrap();
                let codes: Vec<_> = reports.iter().map(|d| d.code).collect();
                if spread {
                    let end = if cap == 1 {
                        DiagnosticCountExceeded
                    } else {
                        StaticStructureLimitExceeded
                    };
                    assert_eq!(codes, [OutputSpreadReferenceNeedsCall, end]);
                } else {
                    assert_eq!(codes, [StaticStructureLimitExceeded]);
                }
                if !spread || cap > 1 {
                    assert!(
                        reports
                            .last()
                            .unwrap()
                            .message
                            .contains(&format!("2^{count} "))
                    );
                }
            }
        }
    }
}

#[test]
fn limits_keep_the_committed_prefix_and_withhold_waiting_reports() {
    use Code::{
        DiagnosticCountExceeded, StaticStructureLimitExceeded, UndeclaredIdentifier,
        UnforwardableParameter,
    };
    use katlang::modules::{Status, prepare};

    let work = expensive(30);
    let links = ring(62);
    let limit = links.strip_suffix('0').unwrap();
    for cap in [1000, 1] {
        let end = if cap == 1 {
            DiagnosticCountExceeded
        } else {
            StaticStructureLimitExceeded
        };
        let main = format!("{work}F() = typo\n0");
        for (program, expected) in [
            (main.clone(), vec![UndeclaredIdentifier, end]),
            (
                format!("F(k) = k\nUse() = F\n{}", pending_block("Outer", &work)),
                vec![UnforwardableParameter, end],
            ),
            (
                format!("Get(obj) = obj.size + typo\n{}", pending_block("H", limit)),
                vec![StaticStructureLimitExceeded],
            ),
            (
                format!(
                    "Get(obj) = obj.size + typo\n{}",
                    pending_block("Outer", &work)
                ),
                vec![StaticStructureLimitExceeded],
            ),
        ] {
            let p = prepare(&program, supplied(Some("0")), cap);
            assert_eq!(p.status(), Status::StaticLimit);
            assert!(p.requests().is_empty());
            let actual: Vec<_> = p.diagnostics().unwrap().iter().map(|d| d.code).collect();
            assert_eq!(actual, expected);
        }
        let p = prepare(&pending_block("Outer", ""), supplied(Some(&main)), cap);
        assert_eq!(p.status(), Status::Admitted);
        let next = p.pending()[0];
        let selection = p.require(next).unwrap();
        assert_eq!(selection.status(), Status::StaticLimit);
        let actual: Vec<_> = selection
            .diagnostics()
            .unwrap()
            .iter()
            .map(|d| d.code)
            .collect();
        assert_eq!(actual, [UndeclaredIdentifier, end]);
    }
}

#[test]
fn circular_inference_refuses_detection_before_any_link_limit() {
    use katlang::modules::{Status, prepare};

    let earlier = "G(0) = 0\nG(n) = {\n    M = load('m')\nT(v) = 0\nQ = 1 + {\n    L = { public x = R }\n    R = C\n    C = {\n        open L\n        public T = { public x = 1 }\n        x\n    }\n    R.T.x + 0\n}\n    Q\n}";
    let full = ring(62);
    let links = full.strip_suffix('0').unwrap();
    let later = format!("H(0) = 42\nH(n) = {{\nLib = load('m')\n{links}n\n}}\nH(0)");
    for rest in [later, full] {
        let p = prepare(&format!("{earlier}\n{rest}"), supplied(Some("0")), 10);
        assert_eq!(p.status(), Status::Rejected);
        assert!(p.requests().is_empty());
        let visible = p.diagnostics().unwrap();
        assert_eq!(visible.len(), 1);
        assert_eq!(visible[0].code, Code::SelfDependentInferredParameters);
    }
}

#[test]
fn earlier_rewrite_errors_can_still_explain_their_selected_bindings() {
    use katlang::modules::{Status, prepare};

    let full = ring(62);
    let links = full.strip_suffix('0').unwrap();
    let later = format!("H(0) = 42\nH(n) = {{\nLib = load('m')\n{links}n\n}}\nH(0)");
    for (before, code, detail) in [
        (
            "A(x, y)* = x, y\nB* = A",
            Code::OutputSpreadMarkerOnAlias,
            "B(x, y)* = A(x, y)",
        ),
        (
            "F(0, x) = 1\nF(n, y) = 2\nA = F + 1",
            Code::UnliftableClauseFamily,
            "'x' and 'y'",
        ),
    ] {
        let p = prepare(&format!("{before}\n{later}"), supplied(Some("0")), 10);
        assert_eq!(p.status(), Status::StaticLimit);
        let visible = p.diagnostics().unwrap();
        assert_eq!(visible.len(), 2);
        assert_eq!(visible[0].code, code);
        assert!(visible[0].message.contains(detail));
        assert_eq!(visible[1].code, Code::StaticStructureLimitExceeded);
    }
}

#[test]
fn aggregate_refusal_precedes_root_syntax_and_all_module_requests() {
    use katlang::modules::{Status, prepare};

    for source in ["open 'm'\nF() = X\n0", "open 'm'\n1 +", "1 +", "1 + 2"] {
        let mut table = supplied(Some("public X = 1"));
        table.limits.aggregate = 1;
        let raw = katlang_kernel::with_modules(
            &source.encode_utf16().collect::<Vec<_>>(),
            1,
            katlang_kernel::Profile::Native,
            &[],
            katlang_kernel::budget::Policy::standard(),
            Some(&table),
        );
        assert!(raw.document.root.is_none());
        assert!(raw.document.tokens.is_empty());
        assert_eq!(raw.document.diagnostics.count, 0);
        assert!(raw.root.is_none() && raw.admission.is_none());
        assert!(raw.selected().is_none() && !raw.rewrites.complete && !raw.exposure.complete);
        assert!(!raw.modules.published && raw.modules.sources.is_empty());
        assert_eq!(raw.modules.aggregate, 0);
        assert_eq!(raw.meter.work, 0);
        let p = prepare(source, table, 1);
        assert_eq!(p.status(), Status::Rejected);
        assert!(p.requests().is_empty());
        assert!(p.pending().is_empty());
        let visible = p.diagnostics().unwrap();
        assert_eq!(visible.len(), 1);
        assert_eq!(visible[0].code, Code::AggregateSourceLengthExceeded);
        assert_eq!(visible[0].span, None);
    }
    let mut table = supplied(None);
    table.limits.aggregate = 1;
    assert_eq!(prepare("0", table, 1).status(), Status::Admitted);

    let mut table = supplied(None);
    table.limits.aggregate = 1;
    let large = " ".repeat(katlang_kernel::lexer::MAX_SOURCE.saturating_add(1));
    let refused = prepare(&large, table, 1);
    let list = refused.diagnostics().unwrap();
    assert_eq!(list.len(), 1);
    assert_eq!(list[0].code, Code::SourceLengthExceeded);
}

// Many classifications are open. Exactly one read needs a guard.
// A nonempty K also exercises the search for unsupported calculations.
#[test]
fn the_consulted_guard_precedes_links_waiting_for_its_result() {
    for n in [20, 40, 60, 61] {
        for extra in ["0", "a"] {
            let mut rows = String::new();
            let mut sum = String::new();
            for i in 0..n {
                writeln!(rows, "L{i} = Cap(Id(K + 0)).Algorithm").unwrap();
                write!(sum, "L{i}.repeat(C) + ").unwrap();
            }
            let g = "G = Cap(Id(S + 0)).Algorithm\n";
            for (first, last) in [(g, rows.as_str()), (rows.as_str(), g)] {
                let text = format!(
                    "Cap(meta op) = op\nId(v) = v\nD(z) = z\nC() = 5\n\
                    {first}{last}K = G.repeat(D) + {extra}\nS = {sum}K + 0\n0"
                );
                let a = analysis(&text);
                if n == 61 {
                    assert!(matches!(
                        a.meter.failure,
                        Some(katlang_kernel::budget::Stop::Alternatives(62))
                    ));
                } else {
                    assert!(
                        a.rewrites.complete && a.modules.published,
                        "{n} {extra} {}",
                        a.selection.classifications
                    );
                    assert!(a.selection.refusals.is_empty());
                    // Includes all independent components and the support
                    // search. Doubling the number of readers is linear.
                    assert!(
                        a.selection.classifications <= 2 * n + 12,
                        "{}",
                        a.selection.classifications
                    );
                }
            }
        }
    }
}
