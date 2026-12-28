//! Observe supplies and consumer roles inside actual [front-end decisions][corpus].
//! Read the selected role, binding and refusal records. Never infer a role from a spelling.
//!
//! [corpus]: https://github.com/katlangorg/katlangnet/blob/3db93d45781636cf946cc66d0ab10f64eb14dc04/dotnet/tests/KatLang.Tests/FrontEndDecisionCorpus.cs

use super::{Analysis, Json, word};
use katlang_kernel::graph::{
    Contract, Definition, Graph, Instance, Mode, Name, Node, PatternKind, Patterns, Term,
};
use katlang_kernel::reports::{Reason, validation::Problem::Collision};
use katlang_kernel::rewrite::Problem::Unsupplied;
use katlang_kernel::scope::{Chain, Declaration};
use katlang_kernel::signature::Selection;
use katlang_kernel::structure::{Endpoint, Miss, Route};
use serde_json::json;
use std::collections::BTreeMap;

fn label(g: &Graph, n: Node) -> Option<String> {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other callee has no label"
    )]
    match g.expr(n).term {
        Term::Read(name) | Term::Parameter(name) => Some(word(g, name)),
        Term::Dot { member, .. } => Some(word(g, member)),
        Term::Block(_) => Some("<block>".into()),
        _ => None,
    }
}

fn kind(a: &Analysis, target: Option<Instance>) -> Json {
    let g = &a.program;
    let Some(id) = target else {
        return json!({"Kind":"Dynamic"});
    };
    let category = match g.body(id).kind {
        Definition::Native(Contract::Math | Contract::Host) => "StrictValue",
        Definition::Native(Contract::Values | Contract::Callback | Contract::Loop) => {
            let name = g
                .body(a.prelude.owner)
                .properties
                .iter()
                .map(|&m| g.property(m))
                .find(|member| member.body.0 == id.0)
                .unwrap()
                .name;
            return json!({"Kind":"Builtin","Builtin":word(g,name)});
        }
        Definition::Family => "Family",
        Definition::Alias { runtime: true, .. } => "Dynamic",
        Definition::Inferred
        | Definition::Written
        | Definition::Branch
        | Definition::Alias { runtime: false, .. }
        | Definition::Native(_) => "User",
    };
    json!({"Kind":category})
}

fn roles(a: &Analysis, chosen: &Selection, n: Node, level: usize, out: &mut Vec<Json>) {
    let g = &a.program;
    let sys = &chosen.system;
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form supplies no argument"
    )]
    let (name, callee, first, args) = match g.expr(n).term {
        Term::Call(f, args) => {
            let Some(name) = label(g, f) else { return };
            let name = if matches!(g.expr(f).term, Term::Dot { .. }) {
                format!(".{name}")
            } else {
                name
            };
            let endpoint = if let Term::Block(id) = g.expr(f).term {
                Some(id)
            } else {
                sys.usage(f).callee
            };
            (name, endpoint, None, args)
        }
        Term::Dot {
            receiver,
            member,
            arguments: Some(args),
            fallback,
            ..
        } => {
            let name = word(g, member);
            let final_edge = a.map.at(n).rewritten;
            match a.map.at(final_edge).route {
                Route::Extension(Miss::Always) => {
                    (name, sys.usage(fallback).callee, Some(receiver), args)
                }
                Route::Declared(m) => {
                    let body = g.property(m).body;
                    let endpoint = match a.facts.summary(body).endpoint {
                        Endpoint::Body(id) => Some(id),
                        Endpoint::Pending | Endpoint::Refused | Endpoint::Runtime(_) => None,
                    };
                    (format!(".{name}"), endpoint, None, args)
                }
                Route::Pending
                | Route::BranchOnly(_)
                | Route::Failure
                | Route::Intrinsic(..)
                | Route::Extension(Miss::May) => (format!(".{name}"), None, None, args),
            }
        }
        _ => return,
    };
    let mut known = true;
    for (i, arg) in first
        .into_iter()
        .chain(g.bundle_items(args).iter().copied())
        .enumerate()
    {
        let term = g.expr(arg).term;
        if matches!(
            term,
            Term::Read(_)
                | Term::Dot {
                    arguments: None,
                    ..
                }
        ) {
            let value = chosen.value(sys.usage(arg).role);
            out.push(json!({"Callee":name,"Kind":kind(a,callee),
                "Position":i,"PositionKnown":known,"Role":if value {"Value"}else{"Callable"},
                "Reference":label(g,arg).unwrap(),"Level":level}));
        }
        known &= !matches!(term, Term::Spread(..));
    }
}

fn bindings(g: &Graph, n: Node, out: &mut Vec<katlang_kernel::graph::Name>) {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form supplies no binding"
    )]
    match g.expr(n).term {
        Term::Parameter(name) => out.push(name),
        Term::Spread(child, _) => bindings(g, child, out),
        Term::Capture(rows) | Term::List(rows) => {
            for &item in g.bundle_items(rows) {
                bindings(g, item, out);
            }
        }
        _ => {}
    }
}

/// The names that no parameter around a closed body supplies.
fn missing(a: &Analysis, owner: Instance, patterns: Patterns) -> Vec<Name> {
    let mut names = Vec::new();
    let mut work = vec![patterns];
    while let Some(list) = work.pop() {
        for p in a.program.items(list) {
            match p.kind {
                PatternKind::Bind(b) => {
                    let found = a.scopes.select(owner, b.name, Chain::Lexical);
                    if !matches!(found, Some(Declaration::Parameter(..)))
                        && !names.iter().any(|&n: &Name| n.0 == b.name.0)
                    {
                        names.push(b.name);
                    }
                }
                PatternKind::Sequence(items)
                | PatternKind::List(items)
                | PatternKind::Unpack(items) => work.push(items),
                PatternKind::Number(_) | PatternKind::Boolean(_) | PatternKind::Text(_) => {}
            }
        }
    }
    names
}

pub(super) fn extend(a: &Analysis, ids: &BTreeMap<usize, usize>, data: &mut Json) {
    let Some(chosen) = a.selected() else { return };
    let g = &a.program;
    let mut slots = Vec::new();
    let mut refusals = Vec::new();
    let mut lifted = 0;
    for (&key, &level) in ids {
        let id = Instance(key);
        let body = g.body(id);
        let mut params = Vec::new();
        super::detector::parameters(g, body.parameters, &mut params);
        let entry = &mut data["levels"][level];
        let before = entry["Parameters"].as_array().unwrap();
        let gained: Vec<_> = params
            .into_iter()
            .filter(|s| !before.iter().any(|v| v == s))
            .collect();
        let mut reads = Vec::new();
        // Rewriting constructs calls from the last child back to the row.
        // Match the decision corpus's pre-order observation of that row.
        for app in a
            .rewrites
            .applications
            .iter()
            .rev()
            .filter(|app| app.owner.0 == key)
        {
            lifted += 1;
            let mut names = Vec::new();
            for &n in g.bundle_items(app.arguments) {
                bindings(g, n, &mut names);
            }
            for name in names {
                let src = a.rewrites.binding(&a.scopes, id, name).unwrap();
                let distance = super::detector::depth(a, id, src.owner);
                let name = word(g, name);
                let source = if distance > 0 {
                    "Captured"
                } else if gained.contains(&name) {
                    "Forwarded"
                } else {
                    "Own"
                };
                reads.push(json!({"Name":name,"Kind":source,"Level":distance}));
            }
        }
        // The corpus attributes a missing parameter only where a written
        // value consumer makes that negative observation decisive.
        for &n in &chosen.system.rows[key] {
            let usage = chosen.system.usage(n);
            if !usage.blocked || !matches!(g.expr(n).term, Term::Read(_)) {
                continue;
            }
            let Some(demand) = usage.demand else { continue };
            let parent = a
                .map
                .source(n)
                .and_then(|n| a.scopes.site(n))
                .and_then(|s| s.parent);
            if !parent.is_some_and(|p| {
                matches!(
                    g.expr(p).term,
                    Term::Unary(..)
                        | Term::Binary(..)
                        | Term::Comparison(..)
                        | Term::Select(..)
                        | Term::Capture(_)
                        | Term::List(_)
                        | Term::Spread(..)
                )
            }) {
                continue;
            }
            if let [name] = missing(a, id, demand.patterns).as_slice() {
                reads.push(json!({"Name":word(g,*name),"Kind":"Unavailable","Level":0}));
            }
        }
        let mut reports = 0;
        let mut attributed = Vec::new();
        let mut callee = None;
        for fault in a.rewrites.issues.iter().filter(|f| f.owner.0 == key) {
            if let Unsupplied(d, group) = fault.problem {
                callee = label(g, d.reference);
                reports += group.count;
                for i in group.first..group.end {
                    let Some(v) = a.rewrites.omission(&a.scopes, fault.owner, i) else {
                        continue;
                    };
                    if !v.bound
                        && let PatternKind::Bind(b) = g.items(d.patterns)[v.parameter].kind
                        && !matches!(b.mode, Mode::Collecting)
                    {
                        let name = word(g, b.name);
                        reads.push(json!({"Name":name,"Kind":"Unavailable","Level":0}));
                        attributed.push(name);
                    }
                }
            }
        }
        if reports != 0 {
            refusals.push(
                json!({"Level":level,"Callee":callee,"Reports":reports,"Attributed":attributed}),
            );
        }
        let mut conflicts = Vec::new();
        for &member in &body.properties {
            if a.reports.prefix.iter().any(|notice| {
                matches!(notice.reason,
                    Reason::Invalid(Collision(m,_,_)) if m.0==member.0)
            }) {
                conflicts.push(word(g, g.property(member).name));
            }
        }
        entry["Forwarded"] = json!(gained);
        entry["Forwardings"] = json!(reads);
        entry["Conflicts"] = json!(conflicts);
        for &n in &chosen.system.rows[key] {
            roles(a, chosen, n, level, &mut slots);
        }
    }
    data["slots"] = json!(slots);
    data["refusals"] = json!(refusals);
    data["applications"] = json!(lifted);
}
