//! A graph keeps what earlier operations made and every list that no
//! expression uses. Neither a source nor a selected clause starts on a
//! graph that has grown too large. The submission of a host can.

use super::select_clause;
use crate::admission::{Failure, Verdict, Violation};
use crate::budget::{Meter, Policy, Size, Stop, overgrown};
use crate::graph::{Definition, Graph, Instance};
use crate::host::{self, Entry, Expr};
use crate::modules::{Inputs, Issue, Limits, Resource, Response};
use crate::reports::Reason;
use crate::{Analysis, Profile, lexer, with_modules};

/// A quarter of this envelope is 262,144 entries.
fn small() -> Policy {
    Policy {
        envelope: 1 << 20,
        cancel_at: None,
    }
}

fn units(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

fn fill(g: &mut Graph, lists: usize) {
    for _ in 0..lists {
        g.bundle(Vec::new());
    }
}

/// The operation has no result and names the limit as its last report.
fn limited(a: &Analysis) -> bool {
    matches!(a.meter.failure, Some(Stop::Source))
        && matches!(a.reports.prefix.last(), Some(n) if matches!(n.reason, Reason::StaticLimit))
        && a.admission.is_none()
        && !a.modules.published
}

#[test]
fn only_source_work_uses_the_sixteenth_word_limit() {
    let size = Size {
        nodes: 1 << 20,
        edges: 0,
    };
    let host = Meter::sized(size, Policy::standard());
    assert!(host.failure.is_none());
    assert_eq!(host.max_work, (1 << 30) + 16384);
    let source = host.for_source();
    assert_eq!(
        source.max_work,
        usize::min((1 << 30) + 16384, usize::MAX / 16)
    );
    let mut maximum = Meter::sized(Size::none(), small());
    maximum.max_work = usize::MAX;
    assert_eq!(maximum.for_source().max_work, usize::MAX / 16);
}

#[test]
fn unused_lists_count_for_a_source_but_not_for_a_host() {
    let mut input = host::submission();
    // A new graph has one list of each kind already.
    for _ in 0..131_070 {
        input.rows(Vec::new());
    }
    let boolean = input.expression(Expr::Boolean(true), None);
    let result = host::submit(input, Entry::Expression(boolean));
    assert!(matches!(result.result, Verdict::Admitted));
    assert_eq!(cells(&result.program), small().envelope / 4 + 1);
    assert!(overgrown(&result.program, small()));
    assert!(!overgrown(
        &result.program,
        Policy {
            envelope: small().envelope + 4,
            ..small()
        }
    ));
    assert!(Meter::new(&result.program, small()).failure.is_none());
}

#[test]
fn a_source_does_not_start_on_an_overgrown_graph() {
    let text = units("1 + 1");
    let analyze = |lists: usize, policy: Policy| {
        let document = crate::parse(&text, lexer::MAX_NOTICES, Profile::Native);
        let mut input = crate::acquire(&text, document, Profile::Native, &[], policy, None);
        fill(&mut input.program, lists);
        crate::complete(input)
    };
    let a = analyze(0, small());
    assert!(a.modules.published && a.meter.failure.is_none());
    assert!(limited(&analyze(140_000, small())));
    let cancelled = Policy {
        cancel_at: Some(0),
        ..small()
    };
    let a = analyze(140_000, cancelled);
    assert!(matches!(a.meter.failure, Some(Stop::Cancelled)));
    assert!(a.reports.count == 0 && !a.modules.published);
}

fn waiting_with(
    response: Response,
    other: Resource,
    policy: Policy,
) -> (Analysis, Instance, Inputs) {
    let table = Inputs {
        resources: vec![
            Resource {
                canonical: units("m"),
                aliases: Vec::new(),
                response,
            },
            other,
        ],
        limits: Limits::standard(),
    };
    let source = units("H(0) = 42\nH(n) = { open 'm'\nn + X }\nH(0)");
    let a = with_modules(&source, 1000, Profile::Native, &[], policy, Some(&table));
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
    assert!(a.modules.published && a.modules.requests.is_empty());
    let body = a.waiting()[0];
    (a, body, table)
}

fn waiting(response: Response) -> (Analysis, Instance, Inputs) {
    waiting_with(
        response,
        Resource {
            canonical: units("other"),
            aliases: Vec::new(),
            response: Response::Failed(units("offline")),
        },
        small(),
    )
}

fn available() -> Response {
    Response::Source(units("public X = 1"))
}

fn cells(g: &Graph) -> usize {
    let rows = g.rows.len();
    let patterns = g.patterns.len();
    [
        g.nodes.len(),
        g.bodies.len(),
        g.levels.len(),
        rows,
        rows,
        patterns,
        patterns,
    ]
    .into_iter()
    .sum()
}

// Take the graph up to the last whole bundle that fits. Even the copy
// of the waiting body alone will cross the boundary.
fn at_boundary(a: &mut Analysis) {
    let g = &mut a.program;
    let used = cells(g);
    fill(g, (small().envelope / 4).checked_sub(used).unwrap() / 2);
    assert!(!overgrown(g, small()));
}

fn lengths(a: &Analysis) -> [usize; 13] {
    let g = &a.program;
    let m = &a.modules;
    [
        g.nodes.len(),
        g.bodies.len(),
        g.levels.len(),
        g.members.len(),
        g.rows.len(),
        g.patterns.len(),
        g.links.len(),
        g.names.words.len(),
        m.requests.len(),
        m.sources.len(),
        m.splices.len(),
        m.deferred.len(),
        m.aggregate,
    ]
}

fn refuses_repeatedly(mut a: Analysis, body: Instance, table: &Inputs) {
    assert!(overgrown(&a.program, a.deferred.policy));
    let before = lengths(&a);
    let item = a.modules.deferred[0];
    let original = a.current(item.directive);
    for _ in 0..3 {
        a = select_clause(a, body, table).unwrap();
        assert_eq!(lengths(&a), before);
        assert!(limited(&a));
        assert!(!a.modules.missing && !a.modules.cancelled && !a.provisional);
        assert_eq!(a.reports.count, 1);
        assert_eq!(a.reports.errors, 1);
        assert_eq!(a.meter.work, 0);
        assert!(!a.exposure.complete && !a.selection.finished && !a.rewrites.complete);
        assert!(matches!(a.waiting().as_slice(), [id] if id.0 == body.0));
        assert!(a.program.body(body).pending);
        assert!(a.modules.deferred[0].refused.is_none());
        assert_eq!(a.modules.deferred[0].directive.0, item.directive.0);
        assert_eq!(a.current(item.directive).0, original.0);
    }
}

const COUNT: usize = 128;

fn shared_module(policy: Policy) -> (Analysis, Instance, Inputs) {
    // The properties all hold the same module. None supplies X. Every
    // selection fails after loading, then renews both completed modules.
    let mut module = String::new();
    for i in 0..COUNT {
        module.push_str(&format!("P{i} = load('shared')\n"));
    }
    waiting_with(
        Response::Source(units(&module)),
        Resource {
            canonical: units("shared"),
            aliases: Vec::new(),
            response: Response::Source(units("1")),
        },
        policy,
    )
}

#[test]
fn renewing_shared_declarations_grows_members_independently() {
    let (mut a, body, table) = shared_module(small());
    for attempt in 1..=24 {
        let before = lengths(&a);
        let old_cells = cells(&a.program);
        a = select_clause(a, body, &table).unwrap();
        let g = &a.program;
        println!(
            "attempt {attempt}, cells {}, members {}, lengths {:?}",
            cells(g),
            g.members.len(),
            lengths(&a)
        );
        assert!(a.admission.is_none() && !a.modules.published);
        assert!(a.meter.failure.is_none());
        assert!(matches!(
            a.reports.prefix[0].reason,
            Reason::Detection(crate::reports::detection::Issue::Undeclared(..))
        ));
        assert_eq!(a.modules.requests.len(), 2);
        assert_eq!(a.modules.sources.len(), 2);
        assert!(a.modules.sources.iter().all(|s| s.completed));
        let root = a.modules.sources[0].root.unwrap();
        let shared = a.modules.sources[1].root.unwrap();
        assert_eq!(g.body(root).properties.len(), COUNT);
        for &member in &g.body(root).properties {
            assert_eq!(g.property(member).body.0, shared.0);
        }
        assert!(matches!(a.waiting().as_slice(), [id] if id.0 == body.0));
        if attempt > 1 {
            assert_eq!(g.members.len() - before[3], COUNT);
            assert!(cells(g) - old_cells < COUNT);
            assert_eq!(g.names.words.len(), before[7]);
            assert_eq!(a.modules.aggregate, before[12]);
        }
    }
    assert!(a.program.members.len() > cells(&a.program));
    let exact = Policy {
        envelope: 4 * a.program.members.len(),
        ..small()
    };
    assert!(!overgrown(&a.program, exact));
    let short = Policy {
        envelope: exact.envelope - 1,
        ..exact
    };
    assert!(cells(&a.program) <= short.envelope / 4);
    assert!(overgrown(&a.program, short));
}

#[test]
fn retries_stop_after_renewal_crosses_the_member_limit() {
    let policy = Policy {
        envelope: 1 << 16,
        ..small()
    };
    let (mut a, body, table) = shared_module(policy);
    for _ in 0..=policy.envelope / 4 / COUNT {
        let before = a.program.members.len();
        a = select_clause(a, body, &table).unwrap();
        assert!(a.admission.is_none() && !a.modules.published);
        assert_eq!(a.modules.requests.len(), 2);
        assert!(a.program.members.len() >= before + COUNT);
        assert!(cells(&a.program) < policy.envelope / 4);
        if a.program.members.len() > policy.envelope / 4 {
            println!(
                "renewal crossed {} members at {} with {} cells",
                policy.envelope / 4,
                a.program.members.len(),
                cells(&a.program)
            );
            assert!(a.meter.failure.is_none());
            assert!(matches!(
                a.reports.prefix[0].reason,
                Reason::Detection(crate::reports::detection::Issue::Undeclared(..))
            ));
            refuses_repeatedly(a, body, &table);
            return;
        }
    }
    panic!("renewal did not reach the member limit")
}

#[test]
fn one_new_member_at_the_boundary_stops_compilation() {
    let (mut a, body, table) = waiting(available());
    // Pad an unreachable owner. The copy of the pending clause has
    // no declarations. Loading m adds exactly its one exported X.
    let g = &mut a.program;
    let holder = g.slot(Definition::Inferred);
    let property = g.members[0];
    while g.members.len() < small().envelope / 4 {
        g.declare(crate::graph::Property {
            owner: holder,
            ..property
        });
    }
    assert!(!overgrown(g, small()));
    let a = select_clause(a, body, &table).unwrap();
    assert_eq!(a.modules.requests.len(), 1);
    assert!(a.modules.sources[0].completed);
    assert_eq!(a.program.members.len(), small().envelope / 4 + 1);
    assert!(cells(&a.program) < small().envelope / 4);
    assert!(limited(&a));
    assert_eq!(a.meter.work, 0);
    refuses_repeatedly(a, body, &table);
}

#[test]
fn an_oversized_selection_never_copies_or_requests_even_on_retry() {
    let (mut a, body, table) = waiting(available());
    at_boundary(&mut a);
    fill(&mut a.program, 1);
    refuses_repeatedly(a, body, &table);
}

#[test]
fn a_clause_is_not_compiled_on_an_overgrown_graph() {
    let (a, body, table) = waiting(available());
    let joined = select_clause(a, body, &table).unwrap();
    assert!(joined.modules.published && joined.waiting().is_empty());

    let (mut a, body, table) = waiting(available());
    at_boundary(&mut a);
    let before = a.program.nodes.len();
    let a = select_clause(a, body, &table).unwrap();
    assert_eq!(a.modules.requests.len(), 1);
    assert!(a.modules.sources[0].completed);
    assert!(a.program.nodes.len() > before);
    assert!(limited(&a));
    assert_eq!(a.meter.work, 0);
    refuses_repeatedly(a, body, &table);
}

#[test]
fn a_failed_import_keeps_its_error_and_blocks_growth_on_retry() {
    let (mut a, body, table) = waiting(Response::Source(units("open 'other'\npublic X = 1")));
    at_boundary(&mut a);
    let a = select_clause(a, body, &table).unwrap();
    assert_eq!(a.modules.requests.len(), 2);
    assert!(a.modules.sources[0].root.is_some() && !a.modules.sources[0].completed);
    assert!(a.provisional && a.admission.is_none() && !a.modules.published);
    assert!(a.meter.failure.is_none());
    assert!(matches!(
        a.reports.prefix[0].reason,
        Reason::Loading(Issue::Fetch(..))
    ));
    refuses_repeatedly(a, body, &table);
}

#[test]
fn cancellation_precedes_a_size_failure() {
    let (mut a, body, table) = waiting(Response::Cancelled);
    at_boundary(&mut a);
    let a = select_clause(a, body, &table).unwrap();
    assert_eq!(a.modules.requests.len(), 1);
    assert!(matches!(a.meter.failure, Some(Stop::Cancelled)));
    assert!(a.reports.count == 0 && !a.modules.published);
    refuses_repeatedly(a, body, &table);

    let (mut a, body, table) = waiting(available());
    fill(&mut a.program, 140_000);
    a.deferred.policy.cancel_at = Some(0);
    let before = lengths(&a);
    let a = select_clause(a, body, &table).unwrap();
    assert!(matches!(a.meter.failure, Some(Stop::Cancelled)));
    assert!(a.reports.count == 0 && !a.modules.published);
    assert_eq!(lengths(&a), before);
}

#[test]
fn an_existing_refusal_is_replayed_before_the_size_check() {
    let (mut a, body, table) = waiting(available());
    fill(&mut a.program, 140_000);
    a.modules.refuse(
        body,
        Verdict::Refused(Failure {
            violation: Violation::MissingOutput,
            site: None,
        }),
    );
    let before = lengths(&a);
    let a = select_clause(a, body, &table).unwrap();
    assert!(matches!(
        a.admission,
        Some(Verdict::Refused(Failure {
            violation: Violation::MissingOutput,
            ..
        }))
    ));
    assert!(a.modules.published && a.reports.count == 0 && a.meter.failure.is_none());
    assert_eq!(lengths(&a), before);
}
