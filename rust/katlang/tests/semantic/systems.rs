//! Observe the [equations and selected signatures][kernel]. Identities
//! use first-appearance order under the same ordered references as C#.
//!
//! [kernel]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/lean/KatLangArityLaws/SignatureCompletion.lean

use super::{Analysis, Json, word};
use katlang_kernel::graph::{Graph, Mode, Name, Node, PatternKind, Patterns, Site, Spelling, Term};
use katlang_kernel::scope::Ingress;
use katlang_kernel::signature::{Outcome, System, Target, Violation};
use katlang_kernel::source::position;
use serde_json::json;
use std::collections::BTreeMap;

pub(super) fn at(text: &[u16], site: Option<Site>) -> Json {
    if let Some(s) = site {
        if !s.in_document() {
            return Json::Null;
        }
        let a = position(text, s.span.start).ok().unwrap();
        let b = position(text, s.span.end).ok().unwrap();
        json!([a.line, a.column, b.line, b.column])
    } else {
        Json::Null
    }
}

pub(super) fn mode(m: Mode) -> &'static str {
    match m {
        Mode::Collecting => "Collecting",
        Mode::Normal => "Normal",
        Mode::Meta => "Meta",
    }
}

fn shape(arena: &Graph, id: Patterns) -> Vec<Json> {
    arena
        .items(id)
        .iter()
        .map(|p| match p.kind {
            PatternKind::Bind(b) => json!([mode(b.mode), word(arena, b.name)]),
            PatternKind::Sequence(items) => json!(["Sequence", shape(arena, items)]),
            PatternKind::List(items) => json!(["List", shape(arena, items)]),
            PatternKind::Unpack(items) => json!(["Unpack", shape(arena, items)]),
            PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {
                panic!("literal not in signature domain")
            }
        })
        .collect()
}

fn display(arena: &Graph, n: Node) -> String {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other head has no name to show"
    )]
    match arena.expr(n).term {
        Term::Read(name) => word(arena, name),
        Term::Dot {
            receiver, member, ..
        } => {
            let mut prefix = display(arena, receiver);
            if !prefix.is_empty() {
                prefix.push('.');
            }
            prefix.push_str(&word(arena, member));
            prefix
        }
        _ => String::new(),
    }
}

fn reason(outcome: Outcome) -> &'static str {
    match outcome {
        Outcome::NonSettling => "NonSettling",
        Outcome::Contradiction => "Contradiction",
        Outcome::Ambiguous => "Ambiguous",
        Outcome::UngroundedOnly => "UngroundedOnly",
        Outcome::Undetermined => "Undetermined",
    }
}

/// Units completed in the latest operation, in selection order.
pub(super) fn observe(a: &Analysis, text: &[u16]) -> Vec<Json> {
    // A limit in a pending clause leaves earlier systems observable.
    // The failed unit and all subsequent units have no selected result.
    let answer = &a.selection;
    if !answer.finished && answer.interrupted.is_none() {
        return Vec::new();
    }
    let mut units: Vec<_> = answer
        .system
        .units
        .iter()
        .enumerate()
        .filter_map(|(unit, keys)| answer.turn(unit).map(|turn| (turn, keys)))
        .collect();
    units.sort_by_key(|&(turn, _)| turn);
    let mut result = Vec::new();
    for (_, keys) in units {
        let local: BTreeMap<_, _> = keys.iter().enumerate().map(|(i, k)| (k.0, i)).collect();
        let mut ids = BTreeMap::new();
        let mut equations = Vec::new();
        let arena = &a.program;
        for &key in keys {
            let eq = answer.system.equation(key);
            let name = match a.scopes.level(eq.owner).ingress {
                _ if arena.body(eq.owner).module.is_some() => "<anonymous>".to_owned(),
                Some(Ingress::Root) => "<root>".to_owned(),
                Some(Ingress::Member(m)) => word(arena, arena.property(m).name),
                _ => "<anonymous>".to_owned(),
            };
            let mut forwardable = Vec::new();
            for (i, w) in arena.names.words.iter().enumerate() {
                if matches!(w, Spelling::Text(_) | Spelling::Hole(..))
                    && System::forwardable(&a.scopes, eq.owner, Name(i)).is_some()
                {
                    forwardable.push(word(arena, Name(i)));
                }
            }
            forwardable.sort_by(|x, y| x.encode_utf16().cmp(y.encode_utf16()));
            let mut reads = Vec::new();
            for r in &eq.reads {
                let next = ids.len();
                let id = ids.entry(r.identity.0).or_insert(next);
                let name = display(arena, r.reference);
                let (target, external) = match r.target {
                    Target::Equation(k) => (json!(local[&k.0]), Json::Null),
                    Target::External(ps) => (json!(-1), json!(shape(arena, ps))),
                };
                let guard = r.guard.map_or_else(|| json!(-1), |k| json!(local[&k.0]));
                reads.push(
                    json!({"name":name,"at":at(text,arena.expr(r.reference).site),
                 "id":id,"target":target,"guard":guard,"external":external}),
                );
            }
            equations.push(json!({"name":name,"own":shape(arena,eq.own),"link":eq.link,
               "forwardable":forwardable,"reads":reads}));
        }
        let mut facts = Vec::new();
        for (i, &key) in keys.iter().enumerate() {
            if let Some(value) = answer.answer(key) {
                let violation = value.violation.map(|v| match v {
                    Violation::Singleton => "SingletonSequencePattern",
                    Violation::Multiple(..) => "MultipleCollectingAtOneLevel",
                    Violation::Repeated(_) => "RepeatedNameIncludesCollecting",
                });
                facts.push(
                    json!({"key":i,"patterns":shape(arena,value.patterns),"violation":violation,
                "lifted":value.lifted,"requires":value.requires}),
                );
            }
        }
        let refusals: Vec<Json> = answer
            .refusals
            .iter()
            .filter(|r| r.equations.iter().any(|k| local.contains_key(&k.0)))
            .map(|r| {
                json!({
                    "equations":r.equations.iter().map(|k|local[&k.0]).collect::<Vec<_>>(),
                    "links":r.links.iter().map(|k|local[&k.0]).collect::<Vec<_>>(),
                    "outcome":reason(r.outcome)
                })
            })
            .collect();
        result.push(json!({"equations":equations,"facts":facts,"refusals":refusals}));
    }
    result
}
