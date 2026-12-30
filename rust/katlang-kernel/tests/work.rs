//! The analysis does work in proportion to the text, not to the product of
//! two of its dimensions. Its [counters][law] include every walk, so a
//! program with one shape at two sizes shows how the work grows.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee

#![allow(clippy::unwrap_used, clippy::panic, reason = "test code")]

use katlang_kernel::budget::{MAX_BYTES, Policy, Stop};
use katlang_kernel::modules::{Inputs, Limits, Resource, Response};
use katlang_kernel::{Analysis, Profile, select_clause, with_modules, with_policy};
use std::fmt::Write;

fn units(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

/// A table with the one module `m`.
fn table(module: &str) -> Inputs {
    Inputs {
        resources: vec![Resource {
            canonical: units("m"),
            aliases: Vec::new(),
            response: Response::Source(units(module)),
        }],
        limits: Limits::standard(),
    }
}

fn read(source: &str) -> Analysis {
    let a = with_modules(
        &units(source),
        1000,
        Profile::Native,
        &[],
        Policy::standard(),
        Some(&table("public Z = 1")),
    );
    assert!(a.meter.failure.is_none(), "{source}");
    a
}

/// Spent work and reads for the same shape at two sizes.
fn growth(shape: fn(usize, usize) -> String, small: (usize, usize), large: (usize, usize)) {
    let cost = |(k, l): (usize, usize)| {
        let source = shape(k, l);
        let a = read(&source);
        (source.len(), a.meter.work + a.meter.reads)
    };
    let (short, few) = cost(small);
    let (long, many) = cost(large);
    // Doubling a product would give four times the work.
    assert!(
        many * short * 2 <= few * long * 3,
        "{few} for {short} units, {many} for {long} units"
    );
}

fn list(n: usize, item: impl Fn(usize) -> String) -> String {
    (0..n).map(item).collect::<Vec<_>>().join(",")
}

/// `users` lists that open the end of a chain of `links` references.
fn opens(users: usize, links: usize) -> String {
    let mut s = "Lib = { public x = 1 }\nA0 = Lib\n".to_owned();
    for i in 1..links {
        writeln!(s, "A{i} = A{}", i - 1).unwrap();
    }
    for i in 0..users {
        writeln!(s, "V{i} = {{ open A{}\n0 }}", links - 1).unwrap();
    }
    s + "true"
}

/// The same inside a clause that loads a module, where each step is judged.
fn waiting(users: usize, links: usize) -> String {
    let mut s = "H(0) = 42\nH(n) = {\nopen 'm'\nLib = { public x = 1 }\nA0 = Lib\n".to_owned();
    for i in 1..links {
        writeln!(s, "A{i} = A{}", i - 1).unwrap();
    }
    for i in 0..users {
        writeln!(s, "V{i} = {{ open A{}\n0 }}", links - 1).unwrap();
    }
    s + "0\n}\nH(0)"
}

#[test]
fn many_opens_walk_a_shared_chain_of_references_once() {
    for shape in [opens, waiting] {
        growth(shape, (200, 200), (400, 400));
        growth(shape, (400, 20), (800, 20));
        growth(shape, (20, 400), (20, 800));
    }
}

/// `rows` bare references to a callee with `width` parameters, in a body
/// that is closed. None of them can be called there.
fn unsupplied(rows: usize, width: usize) -> String {
    let names = list(width, |i| format!("a{i}"));
    format!("P({names}) = 1\nF() = [{}]\n0", list(rows, |_| "P".into()))
}

/// The same references where every name is bound around them.
fn supplied(rows: usize, width: usize) -> String {
    let names = list(width, |i| format!("a{i}"));
    format!(
        "P({names}) = 1\nF({names}) = [{}]\n0",
        list(rows, |_| "P".into())
    )
}

#[test]
fn a_closed_list_is_compared_with_a_callee_once() {
    for shape in [unsupplied, supplied] {
        growth(shape, (200, 200), (400, 400));
        growth(shape, (800, 10), (1600, 10));
        growth(shape, (10, 800), (10, 1600));
    }
}

/// A level with `targets` opened bodies and `rows` reads of one name.
/// None of the bodies declares it.
fn absent(targets: usize, rows: usize) -> String {
    let opened = list(targets, |_| "{0}".into());
    format!("open {opened}\n{}", list(rows, |_| "x".into()))
}

/// The same with a name of its own in every row.
fn absent_names(targets: usize, rows: usize) -> String {
    let opened = list(targets, |_| "{0}".into());
    format!("open {opened}\n{}", list(rows, |i| format!("x{i}")))
}

/// Each opened body offers one of the names.
fn offered_once(targets: usize, rows: usize) -> String {
    let opened = list(targets, |i| format!("{{public y{i} = 0\n0}}"));
    format!(
        "open {opened}\n{}",
        list(rows, |i| format!("y{}", i % targets))
    )
}

/// Every opened body offers the same name, so every row is ambiguous.
fn offered_by_all(targets: usize, rows: usize) -> String {
    let opened = list(targets, |_| "{public x = 0\n0}".into());
    format!("open {opened}\n{}", list(rows, |_| "x".into()))
}

/// The name is declared only in as many bodies that nothing opens.
fn declared_elsewhere(targets: usize, rows: usize) -> String {
    let mut s = format!("open {}\n", list(targets, |_| "{0}".into()));
    for i in 0..targets {
        writeln!(s, "V{i} = {{ public x = 1\n0 }}").unwrap();
    }
    s + &list(rows, |_| "x".into())
}

/// One target waits for its own level, so the level stays open and only
/// a certificate can rule a name out.
fn undecided_target(targets: usize, rows: usize) -> String {
    format!(
        "F = {{\nopen {},T\nT,{}\n}}\n0",
        list(targets, |_| "{0}".into()),
        list(rows, |i| format!("x{i}"))
    )
}

/// The same with a member for every row.
fn undecided_members(targets: usize, rows: usize) -> String {
    format!(
        "F = {{\nopen {},T\nT,{}\n}}\n0",
        list(targets, |i| format!("{{public y{i} = 1\n0}}")),
        list(rows, |i| format!("y{}", i % targets))
    )
}

/// `links` references wait for one name, beside `rows` waiting names.
fn undecided_chain(links: usize, rows: usize) -> String {
    let mut s = format!("F = {{\nopen T\nT,{}\n", list(rows, |i| format!("x{i}")));
    for i in 0..links {
        writeln!(s, "A{i} = A{}", i + 1).unwrap();
    }
    s + &format!("A{links} = y\n}}\n0")
}

#[test]
fn open_targets_and_the_names_they_may_offer_do_not_multiply() {
    for shape in [
        absent,
        absent_names,
        offered_once,
        offered_by_all,
        declared_elsewhere,
        undecided_target,
        undecided_members,
        undecided_chain,
    ] {
        growth(shape, (200, 200), (400, 400));
        growth(shape, (400, 20), (800, 20));
        growth(shape, (20, 400), (20, 800));
    }
}

#[test]
fn a_wide_level_costs_a_few_steps_for_each_unit_of_text() {
    let source = absent(4096, 8192);
    let a = read(&source);
    assert!(a.facts.settled && a.reports.errors == 0);
    assert!(a.meter.reads <= 4 * source.len(), "{}", a.meter.reads);
    assert!(a.meter.work <= 10 * source.len(), "{}", a.meter.work);
}

/// `n` finished declarations around one clause that waits.
fn around(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        writeln!(s, "A{i}(x) = [x, L{i}]\nL{i} = x + {i}").unwrap();
    }
    s + "H(0) = 42\nH(n) = {\nopen 'm'\nn + Missing\n}\nH(0)"
}

// The program around the clause is read and never analysed again. A
// clause that is refused costs the same each time, and so do its limits.
#[test]
fn a_selection_costs_the_same_in_a_program_of_any_size() {
    for (module, joins) in [("public Missing = 42", true), ("public Other = 42", false)] {
        let mut costs = Vec::new();
        for n in [0, 1, 500] {
            let mut a = read(&around(n));
            while let Some(item) = a.modules.deferred.first() {
                let view = item.body;
                a = select_clause(a, view, &table(module)).unwrap();
                assert!(a.meter.failure.is_none());
                assert_eq!(a.modules.published, joins);
                assert_eq!(a.modules.requests.len(), 1);
                // The clause, the module and what the module declares.
                assert_eq!(a.scopes.order.len(), 3);
                let m = &a.meter;
                costs.push([
                    [m.work, m.reads, m.entries, m.storage],
                    [m.max_work, m.max_reads, m.max_entries, m.max_storage],
                ]);
                if costs.len().is_multiple_of(3) {
                    break;
                }
            }
        }
        for cost in &costs {
            assert_eq!(cost, &costs[0]);
        }
        assert_eq!(costs.len(), if joins { 3 } else { 9 });
    }
}

fn limited(source: &str, policy: Policy) -> Analysis {
    with_policy(&units(source), 1000, Profile::Native, &[], policy)
}

#[test]
fn a_wide_level_can_be_cancelled_between_its_steps() {
    let source = absent(1024, 2048);
    let whole = read(&source).meter.work;
    for part in 0..16 {
        let at = whole * part / 16;
        let a = limited(
            &source,
            Policy {
                cancel_at: Some(at),
                ..Policy::standard()
            },
        );
        assert!(matches!(a.meter.failure, Some(Stop::Cancelled)));
        // The longest step visits each row in three strata.
        assert!(a.meter.work <= at + 3 * source.len());
        assert!(a.admission.is_none() && !a.modules.published);
        assert_eq!(a.reports.errors, 0);
    }
}

// What a stage has finished stays visible when a later one is stopped.
// The program itself is replaced by an empty one and never published.
#[test]
fn a_cancelled_program_is_not_published_at_any_stage() {
    let source = "Inc(x) = x + 1\nP(y) = {\nQ = Inc(y)\nQ\n}\nG = Inc\nG(1) + P(2)";
    let whole = limited(source, Policy::standard());
    assert!(whole.modules.published);
    let mut stages = Vec::new();
    for at in 0..=whole.meter.work {
        let a = limited(
            source,
            Policy {
                cancel_at: Some(at),
                ..Policy::standard()
            },
        );
        assert!(matches!(a.meter.failure, Some(Stop::Cancelled)));
        assert!(!a.modules.published && a.admission.is_none());
        assert!(a.program.body(a.root.unwrap()).properties.is_empty());
        stages.push([
            a.facts.settled,
            a.selection.finished,
            a.rewrites.complete,
            a.exposure.complete,
        ]);
    }
    stages.dedup();
    assert_eq!(
        stages,
        [
            [false, false, false, false],
            [true, false, false, false],
            [true, true, false, false],
            [true, true, true, false],
            [true, true, true, true],
        ]
    );
}

#[test]
fn the_first_refusal_of_a_wide_level_stays() {
    let source = absent(1024, 2048);
    let small = Policy {
        envelope: 2 << 20,
        cancel_at: None,
    };
    let refused = limited(&source, small);
    let Some(Stop::Storage(limit)) = refused.meter.failure else {
        panic!("the envelope holds {} units", refused.meter.storage)
    };
    assert_eq!(limit, (2 << 20) / 64);
    assert!(refused.meter.storage <= limit && refused.meter.work > 0);
    assert_eq!(refused.reports.errors, 1);
    // A cancellation wins only if its checkpoint comes first.
    for (at, cancelled) in [(1, true), (MAX_BYTES, false)] {
        let a = limited(
            &source,
            Policy {
                cancel_at: Some(at),
                ..small
            },
        );
        assert_eq!(matches!(a.meter.failure, Some(Stop::Cancelled)), cancelled);
        assert!(a.admission.is_none());
    }
}

fn closed_rows(width: usize, count: usize) -> String {
    let names = list(width, |i| format!("p{i}"));
    let mut source = format!("G({names}) = 0\n");
    for i in 0..count {
        writeln!(source, "F{i}(a) = G").unwrap();
    }
    source + "0"
}

#[test]
fn refused_forwarding_shares_the_failed_contract_but_counts_every_report() {
    use katlang_kernel::reports::Phase;
    let (width, count) = (320, 256);
    let source = units(&closed_rows(width, count));
    let a = with_policy(&source, 1, Profile::Native, &[], Policy::standard());
    assert!(a.meter.failure.is_none());
    assert_eq!(a.reports.count, width * count);
    assert_eq!(a.reports.errors, width * count);
    assert_eq!(a.reports.prefix.len(), 1);
    assert!(matches!(
        a.reports.prefix.first().unwrap().phase,
        Phase::Rewrite
    ));
    assert!(a.reports.dropped.is_some());
    assert!(
        a.rewrites.issues.len() <= width + count,
        "{}",
        a.rewrites.issues.len()
    );
}

#[test]
fn settlement_exhaustion_cannot_publish_a_partial_detection() {
    use katlang_kernel::reports::Reason;
    let mut source = "F() = typo\n".to_owned();
    for i in 0..299 {
        writeln!(source, "A{i} = A{}", i + 1).unwrap();
    }
    source.push_str("A299 = 1\n0");
    let a = limited(
        &source,
        Policy {
            envelope: 64 << 10,
            cancel_at: None,
        },
    );
    // Settlement reserves an entry for each scope before reading any name.
    assert!(matches!(a.meter.failure, Some(Stop::Entries(64))));
    assert_eq!((a.meter.work, a.meter.reads, a.meter.storage), (0, 0, 0));
    assert!(!a.facts.settled);
    assert_eq!(a.reports.count, 1);
    assert!(matches!(
        a.reports.prefix.first().unwrap().reason,
        Reason::StaticLimit
    ));
    assert!(a.admission.is_none());
}

#[test]
fn narrow_callers_subtract_their_own_names_from_one_ordered_set() {
    use katlang_kernel::reports::Phase;
    let (width, count) = (40, 16);
    let mut source = format!("G({},p2) = 0\n", list(width, |i| format!("p{i}")));
    for i in 0..count {
        writeln!(source, "A{i}(p{}, q) = G", i + 1).unwrap();
    }
    source.push('1');
    for cap in [1, width - 1, width, count * (width - 1), 1000] {
        let a = with_policy(
            &units(&source),
            cap,
            Profile::Native,
            &[],
            Policy::standard(),
        );
        assert!(a.meter.failure.is_none());
        let total = count * (width - 1);
        assert_eq!((a.reports.count, a.reports.errors), (total, total));
        assert_eq!(a.reports.prefix.len(), cap.min(total));
        assert_eq!(a.reports.dropped.is_some(), cap < total);
        assert!(
            a.reports
                .prefix
                .iter()
                .all(|n| matches!(n.phase, Phase::Rewrite))
        );
        assert_eq!(a.rewrites.issues.len(), count);
    }
}

#[test]
fn ninety_million_dropped_pairs_leave_a_bounded_prefix() {
    let source = closed_rows(30000, 3000);
    let a = limited(&source, Policy::standard());
    assert!(a.meter.failure.is_none());
    assert_eq!(a.reports.count, 90_000_000);
    assert_eq!(a.reports.errors, 90_000_000);
    assert_eq!(a.reports.prefix.len(), 1000);
    assert_eq!(a.rewrites.issues.len(), 3000);
    assert!(a.reports.dropped.is_some());
    assert!(a.meter.storage < 50 * source.len());
    assert!(a.meter.work < 100 * source.len());
    growth(closed_rows, (96, 128), (192, 256));
}

#[test]
fn a_rewrite_stop_keeps_committed_reports_and_suppresses_later_rows() {
    use katlang_kernel::reports::Reason;
    let source = closed_rows(240, 90).replacen("G(", "G([x],", 1);
    let a = limited(
        &source,
        Policy {
            envelope: 512 << 10,
            cancel_at: None,
        },
    );
    assert!(matches!(a.meter.failure, Some(Stop::Storage(8192))));
    assert!(a.selection.finished && !a.rewrites.complete);
    assert!(a.admission.is_none() && !a.modules.published);
    let issued: usize = a
        .rewrites
        .issues
        .iter()
        .map(|f| match f.problem {
            katlang_kernel::rewrite::Problem::Unsupplied(_, group) => group.count,
            katlang_kernel::rewrite::Problem::Family(..) => panic!("unexpected failure kind"),
        })
        .sum();
    assert!(issued > 241 && issued < 90 * 241, "{issued}");
    assert_eq!(a.reports.count, issued + 1);
    assert_eq!(a.reports.errors, issued + 1);
    assert!(matches!(a.reports.prefix[0].reason, Reason::Forward(..)));
    assert!(a.reports.dropped.is_some());
    let one = with_policy(
        &units(&source),
        1,
        Profile::Native,
        &[],
        Policy {
            envelope: 512 << 10,
            cancel_at: None,
        },
    );
    assert_eq!(one.reports.count, issued + 1);
    assert!(matches!(one.reports.prefix[0].reason, Reason::Forward(..)));
    assert!(one.reports.dropped.is_some());
}

/// Each declaring level looks for all the bottom alias heads. A waiting
/// clause elsewhere must neither mask this work nor enter the validation.
fn region_walk(layers: usize, pairs: usize, waiting: bool, repeat_x: bool) -> Analysis {
    let mut source = String::new();
    if waiting {
        source.push_str("H(0)=0\nH(n)={L=load('m')\nn}\n");
    }
    source.push_str("T=X\nZ=1\n");
    for i in 0..pairs {
        writeln!(source, "N{i}=Z").unwrap();
    }
    for i in 0..layers {
        source.push_str(if repeat_x || i == 0 { "X={\n" } else { "Y={\n" });
    }
    for i in 0..pairs {
        writeln!(source, "A{i}=N{i}").unwrap();
    }
    for _ in 0..layers {
        source.push_str("}\n");
    }
    source.push_str("0\n");
    let inputs = Inputs {
        resources: Vec::new(),
        limits: Limits::standard(),
    };
    let a = with_modules(
        &units(&source),
        1000,
        Profile::Native,
        &[],
        Policy::standard(),
        Some(&inputs),
    );
    assert!(a.meter.failure.is_none() && a.structural.is_none());
    assert_eq!(a.reports.errors, 0);
    assert!(a.modules.published);
    assert_eq!(
        a.program.bodies.iter().filter(|b| b.pending).count(),
        usize::from(waiting)
    );
    a
}

#[test]
fn validation_work_can_run_out_with_a_pending_clause() {
    use katlang_kernel::admission::Verdict;
    use katlang_kernel::budget::Meter;

    let a = region_walk(296, 67, true, true);
    let work = Meter::new(&a.program, Policy::standard()).max_work;
    assert_eq!(work, 3_008_512);
    assert!(matches!(a.admission, Some(Verdict::Limit(Stop::Work(n))) if n == work));

    for (depth, pairs, repeat_x) in [(295, 67, true), (296, 66, true), (296, 67, false)] {
        let smaller = region_walk(depth, pairs, true, repeat_x);
        assert!(matches!(smaller.admission, Some(Verdict::Admitted)));
    }
    let direct = region_walk(296, 67, false, true);
    assert!(matches!(
        direct.admission,
        Some(Verdict::Limit(Stop::Work(2_966_528)))
    ));
}
