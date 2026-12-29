//! A scan ends where the [reads of its operation][law] end. A policy does
//! not set that bound alone, so these tests lower it between two passes.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/static-structure-resolver-2026-10.md#3-the-engine-stage-b3-0

use super::solve::Changes;
use super::{Facts, Graph, Instance, Layers, Meter, Name, Resolution, Scopes, settle};
use crate::budget::{Policy, Stop};
use crate::graph::{Node, Spelling, Term};
use crate::{Profile, lexer, modules};
use std::fmt::Write;

struct Settled {
    program: Graph,
    root: Instance,
    scopes: Scopes,
    facts: Facts,
    meter: Meter,
}

fn settled(source: &str, reads: usize) -> Settled {
    let text = source.encode_utf16().collect::<Vec<_>>();
    let document = crate::parse(&text, lexer::MAX_NOTICES, Profile::Native);
    let input = crate::acquire(
        &text,
        document,
        Profile::Native,
        &[],
        Policy::standard(),
        None,
    );
    let Some(root) = input.root else {
        panic!("no root")
    };
    let mut scopes = crate::scope::build(&input.program, input.prelude, input.root);
    let mut meter = Meter::new(&input.program, Policy::standard());
    meter.max_reads = reads;
    let mut facts = Facts::empty(input.prelude);
    let mut layers = Layers::new(input.prelude);
    settle(
        &input.program,
        &mut scopes,
        &mut facts,
        &mut layers,
        &mut meter,
    );
    Settled {
        program: input.program,
        root,
        scopes,
        facts,
        meter,
    }
}

/// `targets` opened bodies without a member, and as many other bodies
/// that declare `x`. A lookup of `x` has to read one of the two lists.
fn wide(targets: usize, row: &str) -> String {
    let mut s = format!("open {}\n", vec!["{0}"; targets].join(","));
    for i in 0..targets {
        writeln!(s, "V{i} = {{ public x = 1\n0 }}").expect("text");
    }
    s + row
}

#[test]
fn the_read_limit_ends_a_lookup_and_settles_nothing() {
    let source = wide(100, "x");
    let whole = settled(&source, usize::MAX);
    assert!(whole.facts.settled && whole.meter.failure.is_none());
    let needed = whole.meter.reads;
    assert!(settled(&source, needed).facts.settled);
    for bound in [0, 1, 50, needed - 1] {
        let part = settled(&source, bound);
        assert!(matches!(part.meter.failure, Some(Stop::Reads(n)) if n == bound));
        assert!(part.meter.reads <= bound);
        assert!(!part.facts.settled);
    }
}

#[test]
fn a_scan_stops_at_its_allowance() {
    // No row reads `x`, so no answer for it is on record.
    let a = settled(&wide(100, "0"), usize::MAX);
    let x =
        a.program.names.words.iter().position(
            |w| matches!(w, Spelling::Text(s) if s.iter().copied().eq("x".encode_utf16())),
        );
    let Some(x) = x else { panic!("no name") };
    let look = |log: &mut Changes| a.facts.opened(&a.program, &a.scopes, a.root, Name(x), log);
    // One read for each entry and for each of the two levels.
    let mut whole = Changes::new(102);
    assert!(matches!(look(&mut whole), Resolution::Missing));
    assert_eq!(whole.reads, 102);
    // The first refused read ends the scan, and the next one the lookup.
    let mut part = Changes::new(10);
    assert!(matches!(look(&mut part), Resolution::Pending));
    assert_eq!(part.reads, 12);
}

#[test]
fn a_refused_operation_has_nothing_left() {
    let mut a = settled("0", usize::MAX);
    assert!(a.meter.unspent() > 0 && a.meter.unread() > 0);
    a.meter.stop(Stop::Cancelled);
    assert_eq!((a.meter.unspent(), a.meter.unread()), (0, 0));
}

#[test]
fn pending_open_marks_only_the_dependent_receiver_chain() {
    let inputs = modules::Inputs {
        limits: modules::Limits::standard(),
        resources: Vec::new(),
    };
    for (path, marked) in [("Y.X.foo", true), ("P.k.foo", false)] {
        let source = format!(
            "open P\nP = {{ public k = {{ public foo = 1\n0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\n\
             U = {{ public foo = 2 }}\nV = {{ public foo = 3 }}\n\
             Outer = {{\nY = {{ open 'https://katlang.org/fixed-verdicts/a.kat'\n\
             public X = k\n0 }}\nG() = {{ open U, V\nfoo }}\nG() + {path}\n}}\nn\n}}\nH(0)"
        );
        let text = source.encode_utf16().collect::<Vec<_>>();
        let document = crate::parse(&text, lexer::MAX_NOTICES, Profile::Native);
        let input = crate::acquire(
            &text,
            document,
            Profile::Native,
            &[],
            Policy::standard(),
            Some(&inputs),
        );
        let graph = &input.program;
        let scopes = crate::scope::build(graph, input.prelude, input.root);
        assert_eq!(scopes.regions.len(), 1);
        let mut opens = 0;
        let mut sums = 0;
        for (i, expr) in graph.nodes.iter().enumerate() {
            let Some(site) = scopes.site(Node(i)) else {
                continue;
            };
            if site.in_open && scopes.reads_module(Node(i)) {
                opens += 1;
            }
            if let Term::Binary(_, left, outer) = expr.term {
                sums += 1;
                let Term::Dot { receiver: mid, .. } = graph.expr(outer).term else {
                    panic!("outer dot")
                };
                let Term::Dot { receiver: base, .. } = graph.expr(mid).term else {
                    panic!("inner dot")
                };
                assert!(!scopes.reads_module(left));
                for node in [base, mid, outer, Node(i)] {
                    assert_eq!(scopes.reads_module(node), marked, "{path}");
                }
            }
        }
        assert_eq!((opens, sums), (1, 1));
        assert!(!scopes.reads_module(Node(graph.nodes.len())));
    }
}
