//! Test-only projections of the actual [elaboration boundary][law].
//! The driver compares the recorded decisions and public rendering.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#elaboration-boundary

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

mod decisions;
mod detector;
mod names;
mod systems;
mod tape;

use katlang_kernel::admission::Verdict;
use katlang_kernel::budget::{Policy, Stop};
use katlang_kernel::graph::{Graph, Instance, Name, Spelling};
use katlang_kernel::preflight::Rejection;
use katlang_kernel::prelude::Operation;
use katlang_kernel::scope::Ingress;
use katlang_kernel::{
    Analysis, Profile,
    modules::{Inputs, Limits, Resource, Response},
    select_clause, with_modules,
};
use serde_json::{Value as Json, json};
use std::collections::VecDeque;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};

fn word(g: &Graph, name: Name) -> String {
    match &g.names.words[name.0] {
        Spelling::Text(s) => String::from_utf16(s).unwrap(),
        Spelling::Holder(_, i) => format!("$deconstruct${i}"),
        Spelling::Hole(_, i) => format!("$recovery${i}"),
    }
}

fn reports(notices: Vec<crate::Notice>, count: usize, errors: usize) -> (Json, Vec<String>) {
    let mut list = Vec::new();
    let mut phases = Vec::new();
    for d in notices {
        let at = d
            .span
            .map(|s| [s.start.line, s.start.column, s.end.line, s.end.column]);
        phases.push(format!("{:?}", d.phase));
        list.push(json!([
            format!("{:?}", d.severity),
            format!("{:?}", d.code),
            at,
            d.message,
            d.module.map(|m| json!([
                m.url,
                m.span
                    .map(|s| [s.start.line, s.start.column, s.end.line, s.end.column]),
                m.message
            ]))
        ]));
    }
    (json!({"count":count,"errors":errors,"list":list}), phases)
}

fn modules(input: &Json) -> Option<Inputs> {
    let entries = input.get("modules")?.as_object().unwrap();
    let mut resources = Vec::new();
    for (url, body) in entries {
        let text = body.as_str().unwrap().encode_utf16().collect();
        resources.push(Resource {
            canonical: url.encode_utf16().collect(),
            aliases: Vec::new(),
            response: Response::Source(text),
        });
    }
    // Authorized, deliberately absent target in this fixture collection.
    // The failed transport remains a request, unlike a denied target.
    let url = "https://modules.example/absent.kat";
    if !entries.contains_key(url) {
        resources.push(Resource {
            canonical: url.encode_utf16().collect(),
            aliases: Vec::new(),
            response: Response::Failed("404 Not Found".encode_utf16().collect()),
        });
    }
    let mut limits = Limits::standard();
    if let Some(max) = input["aggregate"].as_u64() {
        limits.aggregate = max.try_into().unwrap();
    }
    if let Some(max) = input["moduleDepth"].as_u64() {
        limits.depth = max.try_into().unwrap();
    }
    if let Some(max) = input["moduleCount"].as_u64() {
        limits.count = max.try_into().unwrap();
    }
    Some(Inputs { resources, limits })
}

fn verdict(a: &Analysis, text: &[u16]) -> Option<String> {
    a.admission.map(|v| match v {
        Verdict::Admitted => "admitted".to_owned(),
        Verdict::Structure(found) => {
            let (kind, site) = match found {
                Rejection::Cycle(site) => ("CycleDetected", site),
                Rejection::Depth(_, site) => ("DepthExceeded", site),
            };
            format!("{kind}{}", systems::at(text, site))
        }
        bad @ (Verdict::Malformed
        | Verdict::Incoming(_)
        | Verdict::Refused(_)
        | Verdict::Limit(_)) => format!("{:?}", crate::host::refusal(&a.program, bad)),
    })
}

/// The body that now stands where the program had a waiting clause.
fn joined(a: &Analysis, clause: Instance) -> Instance {
    let Some(Ingress::Arm(family, index)) = a.scopes.level(clause).ingress else {
        panic!("no clause")
    };
    a.program.body(family).arms[index].body
}

// The hosts meter different representations of a graph. Keep both
// scale counters so the comparison checks the displayed bound even
// when a one-entry diagnostic prefix hides the terminal report.
fn work_meter(a: &Analysis, row: &mut Json) {
    if let Some(Stop::Work(bound)) = a.meter.failure {
        row["workMeter"] = json!([a.meter.max_work, a.meter.max_reads, a.meter.work, bound]);
    }
}

/// Ask once for each waiting clause of an admitted program, in the order of
/// the published tree, and for those inside a body once it joins. Ask for a
/// refused clause a second time.
fn select(
    mut a: Analysis,
    text: &[u16],
    table: &Inputs,
    ids: &mut tape::Ids,
    first: Vec<Instance>,
) -> (Vec<Json>, Vec<usize>) {
    let mut rows = Vec::new();
    let mut met: Vec<_> = first.iter().map(|body| body.0).collect();
    let mut queue: VecDeque<_> = first.into_iter().enumerate().collect();
    while let Some((number, clause)) = queue.pop_front() {
        for _ in 0..2 {
            if rows.len() == 8 {
                break;
            }
            let asked = a.modules.requests.len();
            a = select_clause(a, clause, table).unwrap_or_else(|| panic!("clause {number} lost"));
            let requests: Vec<_> = a.modules.requests[asked..]
                .iter()
                .map(|&name| word(&a.program, name))
                .collect();
            let admission = verdict(&a, text);
            let failed = admission.is_none().then(|| {
                let shown = crate::semantic::notices(&a, text)
                    .unwrap_or_else(|_| panic!("production rendering refused"));
                reports(shown, 0, 0).0["list"].take()
            });
            let systems = systems::observe(&a, text);
            let done = matches!(a.admission, Some(Verdict::Admitted));
            let mut row = json!({"clause":number,"requests":requests,"reports":failed,
                "systems":systems,"admission":admission,"graph":null,"names":null,"lookup":null});
            work_meter(&a, &mut row);
            if done {
                let (graph, names, inner) = tape::observe(&a, text, ids, joined(&a, clause));
                row["graph"] = graph.into();
                row["names"] = names.names.into();
                row["lookup"] = names.lookup.into();
                for body in inner {
                    if !met.contains(&body.0) {
                        queue.push_back((met.len(), body));
                        met.push(body.0);
                    }
                }
            }
            rows.push(row);
            if done {
                break;
            }
        }
    }
    (rows, ids.families(&a))
}

fn process(input: &Json) -> Json {
    let text = if let Some(units) = input.get("units") {
        serde_json::from_value::<Vec<u16>>(units.clone()).unwrap()
    } else {
        input["source"].as_str().unwrap().encode_utf16().collect()
    };
    let mut hosts = Vec::new();
    if input["probeHost"] == true {
        hosts.push(Operation {
            name: "Probe".encode_utf16().collect(),
            parameters: Vec::new(),
        });
    }
    let mut policy = Policy::standard();
    if let Some(bytes) = input["bytes"].as_u64() {
        policy.envelope = bytes.try_into().unwrap();
    }
    let cap = input["limit"].as_u64().unwrap_or(1000).try_into().unwrap();
    let table = modules(input);
    let analysis = with_modules(
        &text,
        cap,
        Profile::Reference,
        &hosts,
        policy,
        table.as_ref(),
    );
    let requests: Vec<_> = analysis
        .modules
        .requests
        .iter()
        .map(|&name| word(&analysis.program, name))
        .collect();
    let origins: Vec<_> = analysis
        .modules
        .sources
        .iter()
        .map(|s| {
            json!([
                word(&analysis.program, s.url),
                s.region.map(|r| r.unit.0),
                s.completed,
                s.weight
            ])
        })
        .collect();
    let status = match analysis.meter.failure {
        None => "none",
        Some(Stop::Cancelled) => "cancelled",
        Some(Stop::Source) => "source",
        Some(Stop::Work(_)) => "work",
        Some(Stop::Reads(_)) => "reads",
        Some(Stop::Entries(_)) => "entries",
        Some(Stop::Storage(_)) => "storage",
        Some(Stop::Alternatives(_)) => "alternatives",
        Some(Stop::Unconfirmed(_)) => "unconfirmed",
    };
    let raw = &analysis.document.diagnostics;
    let (syntax, raw_phases) = reports(
        crate::frontend::present(&text, &analysis.document)
            .unwrap_or_else(|_| panic!("production rendering refused")),
        raw.count,
        raw.errors,
    );
    let (rendered, phases) = reports(
        crate::semantic::notices(&analysis, &text)
            .unwrap_or_else(|_| panic!("production rendering refused")),
        analysis.reports.count,
        analysis.reports.errors,
    );
    let rows = analysis.exposure.rows.as_ref().map(|r| {
        r.names
            .iter()
            .map(|names| {
                names
                    .iter()
                    .map(|&name| word(&analysis.program, name))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    });
    let mut ids = tape::Ids::default();
    let (graph, names, waiting) = analysis.root.map_or_else(
        || (Vec::new(), names::Decisions::default(), Vec::new()),
        |root| tape::observe(&analysis, &text, &mut ids, root),
    );
    // A recovery program has none of the clauses that were read.
    let deferred = !analysis.waiting().is_empty();
    let mut row = json!({"syntax":syntax,"raw_phases":raw_phases,"admission":verdict(&analysis,&text),"requests":requests,"origins":origins,"deferred":deferred,"missing":katlang_kernel::modules::unresolved(&analysis).is_some(),"missing_at_load":analysis.modules.missing,"rows":rows,"reports":rendered,"phases":phases,"id":input["id"], "raw":analysis.document.diagnostics.errors,
        "provisional":analysis.provisional,"selected":analysis.selection.finished,"rewritten":analysis.rewrites.complete,
        "exposed":analysis.exposure.complete,"published":analysis.modules.published,"deep":analysis.structural.is_some(),
        "held":analysis.withheld.as_ref().map(|w|[w.count,w.errors]),"stop":status, "settled":analysis.facts.settled,
        "graph":graph,"names":names.names,"lookup":names.lookup,"systems":systems::observe(&analysis,&text),"detector":detector::observe(&analysis),"selections":[],"families":[]});
    work_meter(&analysis, &mut row);
    if let (Some(Verdict::Admitted), Some(table)) = (analysis.admission, &table) {
        let (rows, families) = select(analysis, &text, table, &mut ids, waiting);
        row["selections"] = rows.into();
        row["families"] = families.into();
    }
    row
}

#[test]
#[ignore = "driven once by the semantic comparison on a frozen manifest"]
fn observe_front_end() {
    let input = File::open(env::var_os("KATLANG_SEMANTIC_INPUT").unwrap()).unwrap();
    let file = File::create_new(env::var_os("KATLANG_SEMANTIC_OUTPUT").unwrap()).unwrap();
    let mut output = BufWriter::new(file);
    let mut count = 0usize;
    for line in BufReader::new(input).lines() {
        let row: Json = serde_json::from_str(&line.unwrap()).unwrap();
        let data = std::panic::catch_unwind(|| process(&row))
            .unwrap_or_else(|_| panic!("observer failed on {}", row["id"]));
        serde_json::to_writer(&mut output, &data).unwrap();
        writeln!(output).unwrap();
        count += 1;
    }
    output.flush().unwrap();
    assert!(count > 0);
    println!("Observed {count} sources");
}
