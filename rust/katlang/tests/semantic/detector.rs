//! Observe the ownership, promotion and lexical decisions of the same
//! analysis returned to the library. Traversal order matches the independent
//! [front-end decision corpus][corpus], including deconstruction holders.
//!
//! [corpus]: https://github.com/katlangorg/katlangnet/blob/3db93d45781636cf946cc66d0ab10f64eb14dc04/dotnet/tests/KatLang.Tests/FrontEndDecisionCorpus.cs

use super::{Analysis, Json, word};
use katlang_kernel::graph::{
    Contract, Deconstruction, Definition, Graph, Instance, Name, Node, PatternKind, Patterns, Term,
};
use katlang_kernel::scope::Ingress;
use katlang_kernel::structure::Resolution;
use katlang_kernel::walk::Position;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn parameters(a: &Graph, sig: Patterns, out: &mut Vec<String>) {
    for p in a.items(sig) {
        match p.kind {
            PatternKind::Bind(b) => {
                let text = word(a, b.name);
                if !out.contains(&text) {
                    out.push(text);
                }
            }
            PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {}
            PatternKind::Sequence(items)
            | PatternKind::List(items)
            | PatternKind::Unpack(items) => parameters(a, items, out),
        }
    }
}

pub(super) fn depth(a: &Analysis, from: Instance, target: Instance) -> usize {
    let mut at = from;
    for i in 0..a.scopes.levels.len() {
        if at.0 == target.0 {
            return i;
        }
        at = a.scopes.level(at).parent.unwrap();
    }
    panic!("invalid enclosing owner")
}

fn category(a: &Analysis, id: Instance, sel: Resolution) -> (&'static str, bool) {
    match sel {
        Resolution::Missing | Resolution::Unused => ("NotParticipating", false),
        Resolution::Present | Resolution::Pending => ("Pending", false),
        Resolution::Parameter(owner) if owner.0 == id.0 => ("Promoted", false),
        Resolution::Parameter(_) => ("EnclosingParameter", false),
        Resolution::Opened(_, _) => ("Resolves", true),
        Resolution::Direct(m) => {
            let p = a.program.property(m);
            if p.owner.0 == a.prelude.owner.0
                && matches!(
                    a.program.body(p.body).kind,
                    Definition::Native(
                        Contract::Load | Contract::Namespace | Contract::Math | Contract::Host
                    )
                )
            {
                ("PreludeOnly", false)
            } else {
                ("Resolves", false)
            }
        }
        Resolution::Ambiguous(_) => ("AmbiguousOpen", true),
    }
}

fn promotions(a: &Analysis, id: Instance) -> Vec<Json> {
    let mut seen = BTreeSet::new();
    let mut items = Vec::new();
    for &node in &a.scopes.level(id).occurrences {
        if let Term::Read(name) | Term::Parameter(name) = a.program.expr(node).term
            && !a.scopes.site(node).unwrap().in_open
            && seen.insert(name.0)
        {
            let (class, opened) = category(a, id, a.facts.reference(node).resolution);
            items.push(
                json!({"Name":word(&a.program,name),"Class":class,"ThroughOpen":opened,
                              "IsAsked":matches!(class,"Promoted"|"Resolves"|"AmbiguousOpen")}),
            );
        }
    }
    items
}

fn owned(a: &Analysis, at: Instance, read: Resolution) -> String {
    match read {
        Resolution::Parameter(id) => format!(".parameter {}", depth(a, at, id)),
        Resolution::Direct(m) => format!(".property {}", depth(a, at, a.program.property(m).owner)),
        Resolution::Opened(_, _)
        | Resolution::Missing
        | Resolution::Ambiguous(_)
        | Resolution::Unused => ".none".to_owned(),
        Resolution::Present | Resolution::Pending => "pending".to_owned(),
    }
}

fn position(a: &Analysis, n: Node) -> Option<&'static str> {
    let edge = a.scopes.site(n).unwrap();
    let mut here = edge;
    while matches!(here.position, Position::Grace) {
        here = a.scopes.site(here.parent.unwrap()).unwrap();
    }
    if matches!(here.position, Position::Fallback) {
        if edge.in_open {
            None
        } else {
            if a.facts.reference(here.parent.unwrap()).lowered.is_some() {
                Some("BareName")
            } else {
                Some("DotFallback")
            }
        }
    } else if edge.in_open {
        Some("OpenHead")
    } else {
        Some("BareName")
    }
}

enum Task {
    Body(Instance),
    Expression(Node),
}

struct Observed<'a> {
    a: &'a Analysis,
    ids: BTreeMap<usize, usize>,
    levels: Vec<Json>,
    occurrences: Vec<Json>,
    stack: Vec<Task>,
}

impl Observed<'_> {
    fn record(&mut self, n: Node, name: Name) {
        if let Some(site) = position(self.a, n) {
            let at = self.a.scopes.site(n).unwrap().owner;
            let resolved = self.a.facts.reference(n).resolution;
            self.occurrences.push(json!({"Level":self.ids[&at.0],"Name":word(&self.a.program,name),
                "Site":site,"IsParameter":matches!(resolved,Resolution::Parameter(_)),"Owned":owned(self.a,at,resolved)}));
        }
    }

    fn expression(&mut self, n: Node) {
        if let Term::Read(name) | Term::Parameter(name) = self.a.program.expr(n).term {
            self.record(n, name);
        } else if let Term::Block(child) = self.a.program.expr(n).term {
            self.stack.push(Task::Body(child));
        }
    }

    fn push(&mut self, id: Instance, container: Instance, open: bool) {
        for &n in self.a.facts.summary(id).detected.iter().rev() {
            let edge = self.a.scopes.site(n).unwrap();
            if edge.container.0 == container.0 && edge.in_open == open {
                self.stack.push(Task::Expression(n));
            }
        }
    }

    fn body(&mut self, id: Instance) {
        let a = self.a;
        let g = &a.program;
        let body = g.body(id);
        if matches!(body.kind, Definition::Family) {
            for arm in body.arms.iter().rev() {
                self.stack.push(Task::Body(arm.body));
            }
            return;
        }
        let level = a.scopes.level(id);
        let index = self.levels.len();
        self.ids.insert(id.0, index);
        let enclosing = level.parent.unwrap();
        let parent = self.ids.get(&enclosing.0).copied();
        let mut path = parent.map_or(Json::Null, |k| self.levels[k]["Path"].clone());
        let root = matches!(level.ingress, Some(Ingress::Root));
        if root {
            path = json!([]);
        } else if let Some(Ingress::Member(m)) = level.ingress {
            if let Some(p) = path.as_array_mut() {
                p.push(json!({"Property":word(g,g.property(m).name),"Branch":null}));
            }
        } else if let Some(Ingress::Arm(family, b)) = level.ingress {
            if let Some(p) = path.as_array_mut() {
                let Some(Ingress::Member(m)) = a.scopes.level(family).ingress else {
                    panic!()
                };
                p.push(json!({"Property":word(g,g.property(m).name),"Branch":b}));
            }
        } else {
            path = Json::Null;
        }
        let properties: Vec<String> = body
            .properties
            .iter()
            .map(|&m| word(g, g.property(m).name))
            .collect();
        let mut params = Vec::new();
        parameters(g, level.signature, &mut params);
        params.extend(
            a.facts
                .summary(id)
                .inputs
                .iter()
                .map(|input| word(g, input.name)),
        );
        let infers = a.facts.summary(id).inferred;
        let candidates = if infers {
            promotions(a, id)
        } else {
            Vec::new()
        };
        let opens = !g.bundle_items(body.opens).is_empty()
            || parent.is_some_and(|p| self.levels[p]["HasOpens"] == true);
        self.levels.push(
            json!({"Index":index,"Parameters":params,"Properties":properties,
            "IsNeverCalledRoot":root,"Infers":infers,"HasOpens":opens,"Path":path,
            "Promotions":candidates,"Parent":parent.map_or_else(||json!(-1),Json::from)}),
        );
        self.push(id, id, false);
        for &m in body.properties.iter().rev() {
            let child = g.property(m).body;
            if matches!(g.body(child).assignment, Some(Deconstruction::Holder(_))) {
                self.push(id, child, false);
            } else {
                self.stack.push(Task::Body(child));
            }
        }
        self.push(id, id, true);
    }
}

pub(super) fn observe(a: &Analysis) -> Json {
    let mut o = Observed {
        a,
        ids: BTreeMap::new(),
        levels: Vec::new(),
        occurrences: Vec::new(),
        stack: Vec::new(),
    };
    // The recovery program of a refused structure was never settled.
    if a.meter.failure.is_some() || a.structural.is_some() {
        return Json::Null;
    }
    if let Some(root) = a.root {
        o.stack.push(Task::Body(root));
    }
    while let Some(task) = o.stack.pop() {
        match task {
            Task::Body(body) => o.body(body),
            Task::Expression(n) => o.expression(n),
        }
    }
    let mut data = json!({"levels":o.levels,"occurrences":o.occurrences});
    if !a.document.diagnostics.blocked() && !a.provisional && a.rewrites.complete {
        super::decisions::extend(a, &o.ids, &mut data);
    }
    data
}
