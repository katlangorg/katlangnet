//! The evidence about waiting clauses has a budget of its own. Wherever
//! this budget ends, the reports are the first ones of the complete list.

use super::detection::{Ineffective, Issue};
use super::{Reason, Reports};
use crate::budget::{Meter, Policy, Stop};
use crate::modules::{Inputs, Limits};
use crate::structure::Miss;
use crate::{Analysis, Profile, with_modules};
use std::mem::{Discriminant, discriminant};

/// Each marked name asks about every spelling of its provider. Only the
/// spelling that the open list names first is certain.
fn marked(names: usize, spellings: usize) -> String {
    let list = |item: &dyn Fn(usize) -> String| (0..names).map(item).collect::<Vec<_>>().join("\n");
    format!(
        "H(0) = 42\nH(n) = {{\nopen Q{}\nQ = {{ open 'm'\n{}\nw }}\nP = Q\nG() = {{ open 'm'\n{} }}\nn\n}}\nH(0)",
        ", P".repeat(spellings),
        list(&|i| format!("public a{i} = 1")),
        list(&|i| format!("~a{i}")),
    )
}

fn sources() -> [String; 4] {
    let closed = |rows: &str| {
        format!(
            "H(0) = 42\nH(n) = {{\nTmp = load('m')\nA = ~x\nB = A\nG() = {{ {rows} }}\nTmp + n\n}}\nH(0)"
        )
    };
    [
        marked(5, 7),
        // The first use of a name decides where it is reported.
        closed("B.foo\nfoo\nA.foo"),
        closed("A.one + B.two\ntwo\none\nB.three"),
        closed("foo\nB.foo\nB.bar\nbar\nA.last"),
    ]
}

fn read(source: &str) -> Analysis {
    let inputs = Inputs {
        resources: Vec::new(),
        limits: Limits::standard(),
    };
    let units: Vec<u16> = source.encode_utf16().collect();
    let policy = Policy::standard();
    with_modules(&units, 1000, Profile::Native, &[], policy, Some(&inputs))
}

// Compare the actual issues. They all have the same outer Reason.
#[derive(PartialEq)]
enum Report {
    Circular(usize),
    OpenParameter(usize, usize),
    Undeclared(usize, usize, Option<usize>),
    Grace(usize, Discriminant<Ineffective>, Option<Discriminant<Miss>>),
    UnboundLoad,
    Ambiguous(usize, usize),
}

fn reports(a: &Analysis, meter: &mut Meter) -> Vec<(usize, usize, usize, Report)> {
    let mut made = Reports::with_capacity(1000);
    let start = (a.root, a.rewrites.complete);
    made.detection(&a.program, &a.scopes, &a.facts, &a.map, start, meter);
    made.prefix
        .iter()
        .map(|n| {
            let site = n.site.unwrap();
            let Reason::Detection(issue) = n.reason else {
                panic!("unexpected report outside detection")
            };
            let report = match issue {
                Issue::Circular(i) => Report::Circular(i.0),
                Issue::OpenParameter(n, name) => Report::OpenParameter(n.0, name.0),
                Issue::Undeclared(i, name, fallback) => {
                    Report::Undeclared(i.0, name.0, fallback.map(|n| n.0))
                }
                Issue::Grace(name, reason) => {
                    let miss = if let Ineffective::Intrinsic(m) = reason {
                        Some(discriminant(&m))
                    } else {
                        None
                    };
                    Report::Grace(name.0, discriminant(&reason), miss)
                }
                Issue::UnboundLoad => Report::UnboundLoad,
                Issue::Ambiguous(name, i) => Report::Ambiguous(name.0, i.0),
            };
            (site.unit.0, site.span.start.0, site.span.end.0, report)
        })
        .collect()
}

#[test]
fn reports_end_where_their_evidence_ends() {
    for source in sources() {
        let a = read(&source);
        assert!(a.meter.failure.is_none() && a.modules.deferred.len() == 1);
        let fresh = || Meter::new(&a.program, Policy::standard());
        let mut whole = fresh();
        let all = reports(&a, &mut whole);
        assert!(
            whole.failure.is_none() && all.len() == a.reports.count,
            "{source}"
        );
        for storage in [true, false] {
            let mut room = 0;
            loop {
                let mut meter = fresh();
                if storage {
                    meter.max_storage = room;
                } else {
                    meter.max_work = room;
                }
                let found = reports(&a, &mut meter);
                assert!(all.starts_with(&found), "{room} for {source}");
                match meter.failure {
                    Some(Stop::Storage(n)) => assert!(storage && n == room),
                    Some(Stop::Work(n)) => assert!(!storage && n == room),
                    Some(_) => panic!("another limit"),
                    None => {
                        assert!(found == all, "{source}");
                        assert!(room > 0 || !storage, "{source}");
                        break;
                    }
                }
                room += 1;
            }
        }
    }
}

/// The reports that follow a stop of the operation have the whole budget,
/// and the operation keeps the failure that it met first.
#[test]
fn a_stopped_operation_still_gets_its_reports_and_keeps_its_failure() {
    for source in sources() {
        let a = read(&source);
        let all = reports(&a, &mut Meter::new(&a.program, Policy::standard()));
        let mut stopped = Meter::new(&a.program, Policy::standard());
        stopped.stop(Stop::Reads(7));
        assert!(reports(&a, &mut stopped) == all);
        stopped.max_storage = 0;
        assert!(reports(&a, &mut stopped).len() < all.len());
        assert!(matches!(stopped.failure, Some(Stop::Reads(7))));
        let mut cancelled = Meter::new(&a.program, Policy::standard());
        cancelled.stop(Stop::Cancelled);
        cancelled.max_storage = 0;
        assert!(reports(&a, &mut cancelled).len() < all.len());
        assert!(matches!(cancelled.failure, Some(Stop::Cancelled)));
    }
}

#[test]
fn the_first_evidence_charge_to_fail_decides_the_stop() {
    let a = read(&marked(5, 7));
    let fresh = || Meter::new(&a.program, Policy::standard());
    let mut both = fresh();
    both.max_storage = 0;
    both.max_work = 0;
    let prefix = reports(&a, &mut both);
    // The dependency roots are stored before searching for a provider.
    assert!(matches!(both.failure, Some(Stop::Storage(0))));
    let mut search = fresh();
    search.max_work = 0;
    assert!(reports(&a, &mut search) == prefix);
    assert!(matches!(search.failure, Some(Stop::Work(0))));
    assert!(prefix.len() < reports(&a, &mut fresh()).len());
}
