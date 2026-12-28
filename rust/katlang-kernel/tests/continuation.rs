//! What a [selected clause][law] takes from the program around it, and
//! what it decides itself. The program was finished by an operation of
//! its own. Its lists and its markers hold for every later one.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::budget::Policy;
use katlang_kernel::graph::{Instance, Name, Node, Rows, Spelling, Term};
use katlang_kernel::modules::{Inputs, Limits, Resource, Response};
use katlang_kernel::scope::Ingress;
use katlang_kernel::{Analysis, Profile, select_clause, with_modules};

fn units(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

/// The program with every module `m` that it asks for.
fn read(program: &str, module: &str) -> (Analysis, Inputs) {
    let table = Inputs {
        resources: vec![Resource {
            canonical: units("m"),
            aliases: Vec::new(),
            response: Response::Source(units(module)),
        }],
        limits: Limits::standard(),
    };
    let text = units(program);
    let limits = Policy::standard();
    let a = with_modules(&text, 1000, Profile::Native, &[], limits, Some(&table));
    assert!(a.modules.published && a.reports.errors == 0, "{program}");
    (a, table)
}

/// Select the only clause that waits, and return its loaded body.
fn select((a, table): (Analysis, Inputs)) -> (Analysis, Instance) {
    let view = a.modules.deferred[0].body;
    let Some(Ingress::Arm(family, index)) = a.scopes.level(view).ingress else {
        panic!("no clause")
    };
    let b = select_clause(a, view, &table).unwrap();
    assert!(b.modules.published && b.reports.errors == 0);
    let body = b.program.body(family).arms[index].body;
    assert_ne!(body.0, view.0);
    (b, body)
}

fn text(a: &Analysis, name: Name) -> String {
    let Spelling::Text(s) = &a.program.names.words[name.0] else {
        panic!("a name of the program")
    };
    String::from_utf16(s).unwrap()
}

/// The only output row of a property.
fn row(a: &Analysis, body: Instance, name: &str) -> Node {
    for &m in &a.program.body(body).properties {
        let p = a.program.property(m);
        if text(a, p.name) == name {
            return a.program.bundle_items(a.program.body(p.body).output)[0];
        }
    }
    panic!("no property {name}")
}

/// An expression as a program would write it.
fn show(a: &Analysis, n: Node) -> String {
    let term = a.program.expr(n).term;
    if let Term::Read(name) | Term::Parameter(name) = term {
        return text(a, name);
    }
    if let Term::Spread(operand, _) = term {
        return format!("{}*", show(a, operand));
    }
    let Term::Call(callee, rows) = term else {
        panic!("another form")
    };
    let items = a.program.bundle_items(rows).iter();
    let list: Vec<_> = items.map(|&n| show(a, n)).collect();
    format!("{}({})", show(a, callee), list.join(", "))
}

// The signature and the marker of `P` are final before the clause is
// selected. Its call is spread, and nothing is known about the positions
// behind it, so `Inc` stays a name.
#[test]
fn a_marked_declaration_is_spread_in_a_later_selection() {
    let program = "Q(y) = [[y]]\nAdd(a, b) = a + b\nP* = Q[0]\nF(0) = {\nopen 'm'\nH(y, x) = reduce(P, Add, Inc)\n0\n}\nF(n) = n\nF(0)";
    let (b, body) = select(read(program, "public Inc(x) = x + 1"));
    assert_eq!(show(&b, row(&b, body, "H")), "reduce(P(y)*, Add, Inc)");
}

fn arguments(a: &Analysis, n: Node) -> Rows {
    let (Term::Call(_, rows)
    | Term::Dot {
        arguments: Some(rows),
        ..
    }) = a.program.expr(n).term
    else {
        panic!("no call")
    };
    rows
}

/// Whether both operands of a comparison received one argument list.
fn one_list(a: &Analysis, comparison: Node) -> bool {
    let Term::Comparison(first, chain) = a.program.expr(comparison).term else {
        panic!("no comparison")
    };
    let second = a.program.links[chain.0][0].operand;
    arguments(a, first).0 == arguments(a, second).0
}

// References to one callee share the arguments that they receive. While
// the callee is being finished, every name of it reads one list. Later a
// list of its own is read anew under each name.
#[test]
fn a_finished_callee_is_read_under_each_of_its_names() {
    let module = "public E = true - x\npublic K = E";
    for (comparison, finished) in [
        ("E == E", true),
        ("E == V.E", false),
        ("E == V.K", true),
        ("V.E == V.E", true),
        ("V.E == V.K", false),
    ] {
        let body = format!("V = load('m')\nW = {comparison}\n");
        let (a, _) = read(&format!("open 'm'\n{body}0"), module);
        assert!(one_list(&a, row(&a, a.root.unwrap(), "W")), "{comparison}");
        let clause = format!("open 'm'\nF(0) = 0\nF(n) = {{\n{body}W(n)\n}}\nF(0)");
        let (b, loaded) = select(read(&clause, module));
        assert_eq!(one_list(&b, row(&b, loaded, "W")), finished, "{comparison}");
    }
}
