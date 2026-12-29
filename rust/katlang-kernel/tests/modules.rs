//! [RUN-04, MOD-09, MOD-10, MOD-11][law] through the source entry.
//! conformance: load-parameter-name-is-reserved.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::budget::{Policy, Stop};
use katlang_kernel::graph::{Instance, Spelling};
use katlang_kernel::modules::{Inputs, Issue, Limits, Resource, Response};
use katlang_kernel::preflight::{MAX_DEPTH, RAW_DEPTH, Rejection};
use katlang_kernel::reports::{Reason, detection};
use katlang_kernel::scope::Ingress;
use katlang_kernel::{Analysis, Profile, with_modules};

fn units(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}
fn source(name: &str, text: &str) -> Resource {
    Resource {
        canonical: units(name),
        aliases: Vec::new(),
        response: Response::Source(units(text)),
    }
}
fn given(s: &str, resources: Vec<Resource>, limits: Limits, cap: usize) -> Analysis {
    with_modules(
        &units(s),
        cap,
        Profile::Native,
        &[],
        Policy::standard(),
        Some(&Inputs { resources, limits }),
    )
}
fn run(s: &str, resources: Vec<Resource>) -> Analysis {
    given(s, resources, Limits::standard(), 1000)
}
fn trace(a: &Analysis) -> Vec<String> {
    a.modules
        .requests
        .iter()
        .map(|n| match &a.program.names.words[n.0] {
            Spelling::Text(s) => String::from_utf16(s).unwrap(),
            Spelling::Holder(..) | Spelling::Hole(..) => panic!(),
        })
        .collect()
}

#[test]
fn syntax_error_beyond_warning_prefix_prevents_all_fetches() {
    let wait = given(
        "F(x) = 1\nF(0) = 2\nload = 1\nM = load('m')\nM",
        vec![source("m", "2")],
        Limits::standard(),
        1,
    );
    assert!(wait.modules.syntax_blocked && wait.modules.missing && trace(&wait).is_empty());
    assert!(wait.reports.errors > 0 && !wait.modules.published);
    let ok = given(
        "F(x) = 1\nF(0) = 2\nF(1) = 3\nM = load('m')\nM",
        vec![source("m", "2")],
        Limits::standard(),
        1,
    );
    assert!(!ok.modules.syntax_blocked && ok.modules.published);
    assert_eq!(trace(&ok), ["m"]);
}
fn inside(pairs: usize) -> String {
    format!("{}true{}", "(".repeat(pairs), ")".repeat(pairs))
}

/// The document `M = load('m0')` and modules that hold the next load in
/// lists. Each one keeps `lists + 7` levels while the next is read.
fn chain(lists: usize, links: usize, last: &str) -> Vec<Resource> {
    let mut out = Vec::new();
    for i in 0..links {
        let next = i + 1;
        let (open, close) = ("[".repeat(lists), "]".repeat(lists));
        let text = format!("public M = {open}load('m{next}'){close}\ntrue");
        out.push(source(&format!("m{i}"), &text));
    }
    out.push(source(&format!("m{links}"), last));
    out
}

fn read(profile: Profile, resources: Vec<Resource>) -> Analysis {
    let limits = Limits::standard();
    with_modules(
        &units("M = load('m0')\ntrue"),
        1000,
        profile,
        &[],
        Policy::standard(),
        Some(&Inputs { resources, limits }),
    )
}

#[test]
fn the_reference_parser_starts_a_module_below_the_levels_of_its_importers() {
    // Seven levels cost five units. Ninety-four pairs need 378 of the
    // remaining 379, one more pair needs 382.
    let fits = read(Profile::Reference, chain(0, 0, &inside(94)));
    assert!(fits.reports.errors == 0 && fits.modules.published);
    let over = read(Profile::Reference, chain(0, 0, &inside(95)));
    assert!(matches!(
        over.reports.prefix[0].reason,
        Reason::Loading(Issue::Invalid(_))
    ));
    assert!(over.modules.sources[0].tree.diagnostics.limits.nesting);
    assert!(!over.modules.published && trace(&over) == ["m0"]);
    let native = read(Profile::Native, chain(0, 0, &inside(95)));
    assert!(native.reports.errors == 0 && native.modules.published);
}

#[test]
fn the_levels_of_a_module_chain_are_bounded_in_the_reference_profile() {
    // Seven levels for the document and 37 for each module of the chain.
    // Ten modules hold 377, so the last one may use 263. Eleven leave 226.
    let sum = |n: usize| format!("1{}", "+1".repeat(n));
    let refused = |a: &Analysis| {
        a.modules.missing
            && matches!(
                a.reports.prefix[0].reason,
                Reason::Loading(Issue::Nested(_))
            )
    };
    // The loader accepts what fits. The composed program is then deeper
    // than elaboration permits, which is a report of its own.
    let accepted = |a: &Analysis| {
        !a.modules.missing
            && a.reports.errors == 1
            && matches!(
                a.structural,
                Some(Rejection::Depth(MAX_DEPTH, Some(site))) if site.span.start.0 == 0
            )
    };
    let fits = read(Profile::Reference, chain(30, 10, &sum(240)));
    assert!(accepted(&fits) && trace(&fits).len() == 11);
    let over = read(Profile::Reference, chain(30, 11, &sum(240)));
    assert!(refused(&over) && trace(&over).len() == 12);
    // After 62 smaller modules 565 levels leave seven units. The limit
    // of 64 nested imports is not reached, but nothing is requested.
    let none = read(Profile::Reference, chain(2, 62, "true"));
    assert!(refused(&none) && trace(&none).len() == 62);
    let native = read(Profile::Native, chain(2, 62, "true"));
    assert!(accepted(&native) && trace(&native).len() == 63);
}

#[test]
fn a_composition_beyond_the_raw_depth_has_no_place_of_its_own() {
    // Each text alone is within every limit. The cached modules are read
    // near the root of the program and joined deep inside each other.
    let deep = |next: &str| format!("public M = load('{next}'){}", ".a".repeat(230));
    let doc = "A = load('x')\nZ = load('z')\nB = load('y')\ntrue";
    let a = with_modules(
        &units(doc),
        1000,
        Profile::Reference,
        &[],
        Policy::standard(),
        Some(&Inputs {
            resources: vec![
                source("x", &format!("1{}", "+1".repeat(230))),
                source("z", &deep("x")),
                source("y", &deep("z")),
            ],
            limits: Limits::standard(),
        }),
    );
    assert!(!a.modules.missing && trace(&a) == ["x", "z", "y"]);
    // No written expression encloses the crossing node. Only the gate
    // around elaboration names the property that holds the import.
    assert!(matches!(
        a.structural,
        Some(Rejection::Depth(RAW_DEPTH, None))
    ));
}

#[test]
fn a_failed_unit_does_not_block_an_independent_sibling() {
    let a = run(
        "A = load('a')\nB = load('b')\nB",
        vec![source("a", "load = 1\n3"), source("b", "4")],
    );
    assert_eq!(trace(&a), ["a", "b"]);
    assert!(a.provisional && a.withheld.is_some() && !a.modules.published);
    assert_eq!(a.modules.splices.len(), 1);
    assert!(a.modules.sources[1].completed);
    assert!(matches!(
        a.reports.prefix[0].reason,
        Reason::Loading(Issue::Invalid(_))
    ));
}
// Distinguish the import sites, the supplied order, and canonical
// identity. Each site must receive the body of the unit it requested.
#[test]
fn each_directive_splices_its_own_module_and_retains_its_exports() {
    for reversed in [false, true] {
        let mut table = vec![source("a", "public X = 1"), source("b", "public Y = 2")];
        if reversed {
            table.reverse();
        }
        let a = run("A = load('a')\nB = load('b')\nA.X, B.Y", table);
        assert!(a.modules.published);
        assert_eq!(trace(&a), ["a", "b"]);
        assert_eq!(a.modules.splices.len(), 2);
        let g = &a.program;
        let root = g.body(a.root.unwrap());
        let properties = &root.properties;
        let first = g.property(properties[0]).body;
        let second = g.property(properties[1]).body;
        assert_ne!(first.0, second.0);
        for (i, (name, url, member)) in [("A", "a", "X"), ("B", "b", "Y")].into_iter().enumerate() {
            let p = g.property(properties[i]);
            let unit = &a.modules.sources[i];
            let u = a.modules.splices[i].unit;
            assert_eq!(p.body.0, unit.root.unwrap().0);
            let loaded = g.body(p.body);
            assert_eq!(loaded.module.unwrap().0, u.0);
            assert_eq!(loaded.properties.len(), 1);
            let child = g.property(loaded.properties[0]);
            assert!(child.public);
            assert_eq!(child.owner.0, p.body.0);
            assert_eq!(child.site.unwrap().unit.0, u.0);
            for (id, word) in [(p.name, name), (unit.url, url), (child.name, member)] {
                assert!(matches!(&g.names.words[id.0], Spelling::Text(s) if *s == units(word)));
            }
        }
    }
}

#[test]
fn a_canonical_diamond_has_one_identity_and_charges_the_distinct_closure() {
    let s = "A = load('a')\nA2 = load('alias')\nA";
    let top = "B = load('b')\nC = load('c')\n1";
    let mid = "D = load('d')\n2";
    let bottom = "3";
    let table = || {
        let mut a = source("a", top);
        a.aliases.push(units("alias"));
        vec![a, source("b", mid), source("c", mid), source("d", bottom)]
    };
    let a = run(s, table());
    assert_eq!(trace(&a), ["a", "b", "d", "c"]);
    let weight = top.len() + mid.len() * 2 + bottom.len();
    assert_eq!(a.modules.sources[0].weight, weight);
    assert_eq!(a.modules.sources[0].closure.len(), 4);
    let exact = s.len() + weight * 2 + bottom.len();
    assert_eq!(a.modules.aggregate, exact);
    let root = a.program.body(a.root.unwrap());
    assert_eq!(
        a.program.property(root.properties[0]).body.0,
        a.program.property(root.properties[1]).body.0
    );
    assert!(a.modules.published);
    let b = given(
        s,
        table(),
        Limits {
            aggregate: exact - 1,
            ..Limits::standard()
        },
        1000,
    );
    assert_eq!(trace(&b), trace(&a));
    assert!(b.provisional);
    assert!(
        matches!(b.reports.prefix[0].reason,Reason::Loading(Issue::Aggregate(_,w,_,_,true)) if w==weight)
    );
}
#[test]
fn cycle_and_cancellation_have_different_outcomes() {
    let text = "A = load('a')\nB = load('b')\nB";
    let cycle = run(
        text,
        vec![source("a", "C = load('a')\nC"), source("b", "1")],
    );
    assert_eq!(trace(&cycle), ["a", "b"]);
    assert!(matches!(
        cycle.reports.prefix[0].reason,
        Reason::Loading(Issue::Cycle(_))
    ));
    assert!(cycle.provisional && cycle.meter.failure.is_none());
    let mut terminated = source("a", "0");
    terminated.response = Response::Cancelled;
    let a = run(text, vec![terminated, source("b", "1")]);
    assert_eq!(trace(&a), ["a"]);
    assert!(matches!(a.meter.failure, Some(Stop::Cancelled)));
    assert!(!a.modules.published && a.modules.cancelled);
}
#[test]
fn provisional_diagnostics_do_not_escape_an_unavailable_open() {
    let a = katlang_kernel::analyze(
        &units("open 'u'\nX(x) = x\nY(y) = y\nA = B + X\nB = A + Y\n0"),
        1000,
        Profile::Native,
    );
    assert_eq!(a.reports.errors, 1);
    assert!(matches!(a.reports.prefix[0].reason, Reason::Unavailable));
    assert!(a.provisional && a.withheld.unwrap().errors > 0);
}

fn pending(rows: &str) -> Analysis {
    let source_text = format!("H(0) = 42\nH(n) = {{\n{rows}\n}}\nH(0)");
    let a = run(&source_text, vec![source("m", "public Missing = 42")]);
    assert!(trace(&a).is_empty() && !a.provisional);
    assert_eq!(a.modules.deferred.len(), 1);
    let branch = a.modules.deferred[0].body;
    assert!(a.program.body(branch).pending);
    assert_eq!(a.scopes.level(branch).region, 1);
    a
}

#[test]
fn a_module_can_change_an_open_but_cannot_supply_a_private_imports_sibling() {
    let wait = pending("open 'm'\nn + Missing");
    assert_eq!(wait.reports.errors, 0);
    assert!(wait.modules.published);
    let selection = wait.selected().unwrap();
    assert_eq!(selection.system.units.len(), 2);
    assert_eq!(selection.system.units[0].len(), 1);
    assert!(selection.system.units[1].is_empty());
    let fixed = pending("Tmp = load('m')\nTmp + Missing");
    assert_eq!(fixed.reports.errors, 1);
    assert!(matches!(
        fixed.reports.prefix[0].reason,
        Reason::Detection(katlang_kernel::reports::detection::Issue::Undeclared(..))
    ));
    assert!(!fixed.modules.published);
}

// MOD-10. Exercise the ClosedTiming obligation on the actual pending
// body. Even a capacity of zero must preserve the initial refusal.
#[test]
fn mod10_fixed_fallback_belongs_to_the_closed_body_and_blocks_publication() {
    use katlang_kernel::admission::Verdict;
    use katlang_kernel::diagnostics::Severity;
    use katlang_kernel::graph::Term;
    use katlang_kernel::reports::Phase;
    use katlang_kernel::structure::{Miss, Resolution, Route};

    for row in ["x", "~x", "x~", "Tmp"] {
        let start = format!(
            "H(0) = 42\nH(n) = {{\nTmp = load('https://katlang.org/fixed-verdicts/a.kat')\nA = {row}\nG() = A."
        );
        let at = units(&start).len();
        let text = format!("{start}foo\nn\n}}\nH(0)");
        for cap in [0, 1, 1000] {
            let a = given(&text, vec![], Limits::standard(), cap);
            assert!(a.modules.enabled && !a.provisional);
            assert!(a.modules.requests.is_empty() && a.modules.splices.is_empty());
            assert_eq!(a.modules.deferred.len(), 1);
            assert_eq!(a.reports.syntax_errors, 0);
            if row == "Tmp" {
                assert!(matches!(a.admission, Some(Verdict::Admitted)));
                assert!(a.modules.published);
                assert_eq!(a.reports.count, 0);
                continue;
            }
            assert!(a.admission.is_none() && !a.modules.published, "{text}");
            assert_eq!((a.reports.errors, a.reports.count), (1, 1));
            if cap == 0 {
                assert!(a.reports.prefix.is_empty());
                assert!(matches!(a.reports.dropped, Some(Severity::Error)));
                continue;
            }
            assert_eq!(a.reports.prefix.len(), 1);
            let d = a.reports.prefix[0];
            assert!(matches!(d.phase, Phase::Detection));
            assert!(matches!(d.severity, Severity::Error));
            let Reason::Detection(detection::Issue::Undeclared(owner, name, Some(edge))) = d.reason
            else {
                panic!("expected an undeclared dot fallback");
            };
            let g = &a.program;
            let body = g.body(a.modules.deferred[0].body);
            let closed = g.property(body.properties[2]);
            assert!(matches!(&g.names.words[closed.name.0], Spelling::Text(s) if *s == units("G")));
            assert_eq!(owner.0, closed.body.0);
            let output = g.only(g.body(owner).output).unwrap();
            assert_eq!(a.map.source(output).unwrap().0, edge.0);
            assert!(matches!(
                a.map.at(output).route,
                Route::Extension(Miss::Always)
            ));
            let Term::Dot {
                member,
                site: Some(site),
                fallback,
                arguments: None,
                ..
            } = g.expr(edge).term
            else {
                panic!("expected a dot on the written receiver");
            };
            assert_eq!(member.0, name.0);
            assert!(matches!(
                a.facts.reference(edge).route,
                Route::Extension(Miss::Always)
            ));
            assert!(matches!(
                a.facts.reference(fallback).resolution,
                Resolution::Missing
            ));
            assert!(matches!(&g.names.words[name.0], Spelling::Text(s) if *s == units("foo")));
            assert!(matches!(g.expr(fallback).term, Term::Read(n) if n.0 == name.0));
            assert_eq!((site.span.start.0, site.span.end.0), (at, at + 3));
            let spot = d.site.unwrap();
            assert!(site.in_document() && spot.in_document());
            assert_eq!((spot.span.start.0, spot.span.end.0), (at, at + 3));
        }
    }
}

#[test]
fn a_pending_receiver_does_not_publish_a_miss_or_member_metadata() {
    let a = pending("M = load('m')\nM.Value + n");
    assert!(a.modules.published);
    let id = a.modules.deferred[0].body;
    let member = a.program.body(id).properties[0];
    let child = a.program.body(a.program.property(member).body);
    assert_ne!(child.identity.0, child.written.0);
    assert!(a.exposure.requirements(member).is_none());
    let root = a.root.unwrap();
    assert!(
        a.exposure
            .requirements(a.program.body(root).properties[0])
            .is_some()
    );
    let uncertain = pending("Tmp = load('m')\nBox.R + R");
    assert_eq!(uncertain.reports.errors, 2);
    let bare = uncertain.reports.prefix[1].site.unwrap();
    let blocked = pending("Tmp = load('m')\nBox.R");
    assert_eq!(blocked.reports.errors, 1);
    let first = uncertain.reports.prefix[0].site.unwrap();
    assert_eq!(first.span.end.0 - first.span.start.0, 3);
    assert_eq!(bare.span.start.0, first.span.start.0 + 8);
    let reversed = pending("Tmp = load('m')\nR + Box.R");
    assert_eq!(reversed.reports.errors, 2);
}

#[test]
fn fixed_and_waiting_lists_and_written_provider_paths_are_distinct() {
    for s in [
        "open 'm'\nG = y * 2\nG",
        "open 'm'\nG = { public V = y\ny }\nB = { open G\nV }\nB",
        "open 'm'\nS(1) = 1\nS(-1) = -1\nT = S\nG(y) = T\nG(n)",
    ] {
        let a = pending(s);
        assert!(a.modules.published && a.reports.errors == 0, "{s}");
    }
    for s in [
        "open 'm'\nG(y) = y * 2\nG",
        "open 'm'\nG(y) = y\nB = { open G\n1 }\nB",
        "open 'm'\nS(1) = 1\nS(-1) = -1\nG(y) = S\nG(n)",
    ] {
        let a = pending(s);
        assert!(!a.modules.published && a.reports.errors == 1, "{s}");
    }
}

/// The body that stands where the program has a waiting clause.
fn joined(a: &Analysis, clause: Instance) -> Instance {
    let Some(Ingress::Arm(family, index)) = a.scopes.level(clause).ingress else {
        panic!("no clause")
    };
    a.program.body(family).arms[index].body
}

/// The written identity, the identity and the arity of each declaration.
fn versions(a: &Analysis, body: Instance) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    for &m in &a.program.body(body).properties {
        let b = a.program.body(a.program.property(m).body);
        let arity = a.program.items(b.parameters).len();
        out.push((b.written.0, b.identity.0, arity));
    }
    out
}

// The identity belongs to the actual agreeing elaboration. Allocation,
// analysis pass count and the order in which the branches are required
// have no bearing on the identity.
#[test]
fn materializing_changes_only_the_declarations_with_a_new_written_form() {
    let table = Inputs {
        limits: Limits::standard(),
        resources: vec![source("m", "public A = 10")],
    };
    let text = units(
        "F(0) = {\nopen 'm'\nP = { 5 }\nQ = { A + 1 }\nR = { p + 1 }\nP + Q\n}\nF(n) = n\nF(0)",
    );
    let a = with_modules(
        &text,
        1000,
        Profile::Native,
        &[],
        Policy::standard(),
        Some(&table),
    );
    assert!(matches!(
        a.admission,
        Some(katlang_kernel::admission::Verdict::Admitted)
    ));
    let branch = a.modules.deferred[0].body;
    let before = versions(&a, branch);
    assert_eq!(before[0].0, before[0].1);
    assert_ne!(before[1].0, before[1].1);
    assert_eq!(before[1].2, 1);
    assert_ne!(before[2].0, before[2].1);
    let b = katlang_kernel::select_clause(a, branch, &table).unwrap();
    assert!(matches!(
        b.admission,
        Some(katlang_kernel::admission::Verdict::Admitted)
    ));
    // The view that was published first stays as it is.
    let loaded = joined(&b, branch);
    assert_ne!(loaded.0, branch.0);
    assert_eq!(versions(&b, branch), before);
    let after = versions(&b, loaded);
    assert_eq!(before[0], after[0]);
    assert_eq!(before[1].0, after[1].0);
    assert_ne!(before[1].1, after[1].1);
    assert_eq!(after[1].2, 0);
    assert_eq!(before[2], after[2]);
    assert_eq!(trace(&b), ["m"]);
}

// `B` has the same text with and without the module. Only the loaded body
// is classified, and `P` needs the parameter `y`. A classification is a
// part of the declaration, so the two are different elaborations.
#[test]
fn the_classification_of_a_member_is_part_of_its_elaboration() {
    let table = Inputs {
        limits: Limits::standard(),
        resources: vec![source("m", "public Z = 5")],
    };
    for (free, same) in [("W", false), ("7", true)] {
        let text = units(&format!(
            "G(y) = {{\nW = y * 3\nF(0) = 0\nF(n) = {{\nopen 'm'\nB = {{ P = {free} + 1\nP + 0 }}\nB + Z\n}}\nF(1)\n}}\nG(1)"
        ));
        let limits = Policy::standard();
        let a = with_modules(&text, 1000, Profile::Native, &[], limits, Some(&table));
        let branch = a.modules.deferred[0].body;
        let before = versions(&a, branch);
        assert_eq!(before[0].0, before[0].1);
        let b = katlang_kernel::select_clause(a, branch, &table).unwrap();
        let after = versions(&b, joined(&b, branch));
        assert_eq!(before[0].0, after[0].0);
        assert_eq!(before[0].1 == after[0].1, same, "{free}");
    }
}

#[test]
fn a_nested_pending_clause_is_still_deferred_when_its_parent_joins() {
    let table = Inputs {
        limits: Limits::standard(),
        resources: vec![source("m", "11"), source("n", "12")],
    };
    let text = units(
        "H(0) = 0\nH(x) = {\nM = load('m')\nK(0) = 7\nK(y) = {\nN = load('n')\ny\n}\nK(x)\n}\nH(0)",
    );
    let a = with_modules(
        &text,
        1000,
        Profile::Native,
        &[],
        Policy::standard(),
        Some(&table),
    );
    assert!(matches!(
        a.admission,
        Some(katlang_kernel::admission::Verdict::Admitted)
    ));
    assert_eq!(a.modules.deferred.len(), 1);
    let outer = a.modules.deferred[0].body;
    let b = katlang_kernel::select_clause(a, outer, &table).unwrap();
    assert!(matches!(
        b.admission,
        Some(katlang_kernel::admission::Verdict::Admitted)
    ));
    assert_eq!(trace(&b), ["m"]);
    assert_eq!(b.modules.deferred.len(), 1);
    let inner = b.modules.deferred[0].body;
    let c = katlang_kernel::select_clause(b, inner, &table).unwrap();
    assert!(matches!(
        c.admission,
        Some(katlang_kernel::admission::Verdict::Admitted)
    ));
    assert_eq!(trace(&c), ["m", "n"]);
    assert!(c.modules.deferred.is_empty());
}

#[test]
fn a_recovered_parameter_does_not_change_the_earlier_availability_decision() {
    for (spelling, remains) in [
        ("Apply(load) = load(2)\nApply({ x + 1 })", false),
        ("open \"here\"\n2", true),
    ] {
        let a = katlang_kernel::analyze(&units(spelling), 1000, Profile::Native);
        assert!(a.provisional && a.modules.missing && !a.modules.published);
        assert_eq!(a.reports.errors, 2);
        assert_eq!(katlang_kernel::modules::unresolved(&a).is_some(), remains);
    }
    let p = pending("open 'm'\nn + Missing");
    assert!(katlang_kernel::modules::unresolved(&p).is_none());
}

/// The names that the program does not declare.
fn unknown(a: &Analysis) -> Vec<String> {
    a.reports
        .prefix
        .iter()
        .map(|n| {
            let Reason::Detection(detection::Issue::Undeclared(_, name, _)) = n.reason else {
                panic!()
            };
            let Spelling::Text(s) = &a.program.names.words[name.0] else {
                panic!()
            };
            String::from_utf16(s).unwrap()
        })
        .collect()
}

// A module is a program. Its root has declarations of its own, and is not
// a reference to what its only row names.
#[test]
fn a_loaded_root_provides_only_its_own_declarations() {
    let library = "L = { public X = 1 }\nL";
    for (opened, module, name) in [
        ("open M\nM = load('m')\n", "Math", "Pi"),
        ("open 'm'\n", "Math", "Pi"),
        ("open M\nM = load('m')\n", library, "X"),
        ("open 'm'\n", library, "X"),
        ("open M, N\nM = load('m')\nN = load('m')\n", library, "X"),
    ] {
        let program = format!("{opened}F() = {name}\n0");
        let a = run(&program, vec![source("m", module)]);
        assert_eq!(unknown(&a), [name], "{program}");
        let mut own = module.to_owned();
        own.insert_str(0, &format!("public {name} = 2\n"));
        let a = run(&program, vec![source("m", &own)]);
        assert_eq!(a.reports.errors, 0, "{program}");
        assert!(a.modules.published, "{program}");
        assert_eq!(trace(&a), ["m"]);
    }
    // Only a public declaration is provided.
    let a = run("open 'm'\nF() = X\n0", vec![source("m", "X = 2\nX")]);
    assert_eq!(unknown(&a), ["X"]);
}

/// A single consultation of a level must not rescan the entire output
/// for each of the names that could displace two providers. The
/// separate growth probe counts visits to original occurrences.
#[test]
fn many_ambiguities_share_the_same_provisional_receiver() {
    for count in [16, 32, 64, 128, 256, 512] {
        let names = (0..count).map(|i| format!("a{i}")).collect::<Vec<_>>();
        let declarations = names
            .iter()
            .map(|n| format!("public {n} = 1\n"))
            .collect::<String>();
        let reads = names.join(", ");
        let steps = names
            .iter()
            .map(|n| format!("Y.X.{n}"))
            .collect::<Vec<_>>()
            .join(", ");
        let text = format!(
            "open P\nP = {{ public k = {{\n{declarations}0 }}\n0 }}\n\
             H(0) = 42\nH(n) = {{\nU = {{\n{declarations}0 }}\nV = {{\n{declarations}0 }}\n\
             Outer = {{\nY = {{ open 'm'\npublic X = k\n0 }}\nG() = {{ open U, V\n[{reads}]\n}}\n\
             [{steps}]\n}}\nn\n}}\nH(0)"
        );
        let a = run(&text, vec![source("m", "public k = 5")]);
        assert!(a.admission.is_some() && a.meter.failure.is_none());
        assert_eq!(a.reports.errors, 0);
        assert!(trace(&a).is_empty() && !a.provisional);
        assert_eq!(a.modules.deferred.len(), 1);
    }
}
