//! [Deferred declarations][law]. An edited host copy is a distinct
//! program. Its submitted identities are judged against its own admitted
//! occurrences, then the original *view* when a region first joins. A
//! materialized version may properly have a different identity.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache

use super::{
    Definition, Failure, Graph, Index, Instance, Member, Part, Site, Verdict, Violation,
    check_root, declarations::Tracker, order,
};
use crate::Analysis;
use crate::scope::Ingress;

pub struct CopyBlock {
    pub clause: Instance,
    pub member: Vec<u16>,
    pub holder: Vec<u16>,
    pub output_from: Option<Vec<u16>>,
    pub opens_from: Option<Vec<u16>>,
    pub fresh: bool,
}

pub struct Submitted {
    pub program: Graph,
    pub result: Verdict,
    compared: Tracker,
    /// How many bodies the source program had. A clause with a later
    /// number came with a module, so no host copied anything from it.
    bodies: usize,
}

fn lookup(a: &Analysis, g: &mut Graph, owner: Instance, text: &[u16]) -> Option<Member> {
    let name = g.names.intern(text);
    a.scopes.member(owner, name)
}

fn user(def: Definition) -> bool {
    matches!(def, Definition::Written | Definition::Inferred)
}

fn install(a: &Analysis, g: &mut Graph, root: Instance, edit: &CopyBlock) -> bool {
    let Some(arm) = g.bodies.get(edit.clause.0) else {
        return false;
    };
    if !arm.pending {
        return false;
    }
    let Some(from) = lookup(a, g, edit.clause, &edit.member) else {
        return false;
    };
    let Some(to) = lookup(a, g, root, &edit.holder) else {
        return false;
    };
    let mut block = g.body(g.property(from).body).copied();
    if let Some(ref name) = edit.output_from {
        let Some(m) = lookup(a, g, root, name) else {
            return false;
        };
        let replacement = g.body(g.property(m).body);
        if !user(block.kind) || !user(replacement.kind) {
            return false;
        }
        block.output = replacement.output;
    }
    if let Some(ref name) = edit.opens_from {
        let Some(m) = lookup(a, g, root, name) else {
            return false;
        };
        block.opens = g.body(g.property(m).body).opens;
    }
    if edit.fresh {
        block.identity = g.fresh();
        block.written = block.identity;
    }
    let id = Instance(g.bodies.len());
    g.bodies.push(block);
    if let Some(target) = g.members.get_mut(to.0) {
        target.body = id;
        return true;
    }
    false
}

fn start(a: &Analysis, g: &mut Graph, changes: &[CopyBlock], compared: &mut Tracker) -> Verdict {
    let Some(root) = a.root else {
        return Verdict::Malformed;
    };
    if !matches!(a.admission, Some(Verdict::Admitted)) {
        return Verdict::Malformed;
    }
    let mut valid = true;
    for edit in changes {
        valid = valid && install(a, g, root, edit);
    }
    if !valid {
        return Verdict::Malformed;
    }
    let outcome = check_root(g, root);
    if matches!(outcome, Verdict::Admitted) {
        let prior = order::declarations(g, Part::Body(root));
        if compared.add(g, &[], &prior).is_some() {
            return Verdict::Malformed;
        }
    }
    outcome
}

/// The host gets the actual provisional view. Replacing a root property
/// does not alter the independently owned source or license its row facts.
pub fn submit(a: &Analysis, changes: &[CopyBlock]) -> Submitted {
    let mut program = a.program.fork();
    let mut compared = Tracker::new();
    let result = start(a, &mut program, changes, &mut compared);
    Submitted {
        program,
        result,
        compared,
        bodies: a.program.bodies.len(),
    }
}

/// The declarations that a loaded clause body still has. A property that
/// holds an import has become the module, so its text is gone.
fn surviving(ready: &Analysis, view: Instance) -> Index<()> {
    let mut found = Index::new();
    if let Some(Ingress::Arm(family, index)) = ready.scopes.level(view).ingress
        && let Some(&arm) = ready.program.body(family).arms.get(index)
    {
        let order = order::declarations(&ready.program, Part::Body(arm.body));
        for &id in order.before.iter() {
            found.insert(ready.program.body(id).written.0, 0, ());
        }
    }
    found
}

/// Compare the view of a clause with the copies that the host took from
/// it. Only what joins the program is compared.
fn check_copy(
    g: &mut Graph,
    compared: &mut Tracker,
    joined: &Index<()>,
    id: Instance,
    site: Option<Site>,
) -> Verdict {
    if let Some(view) = g.bodies.get_mut(id.0)
        && view.pending
    {
        view.pending = false;
        let mut more = order::declarations(g, Part::Body(id));
        let mut kept = Vec::new();
        for &body in more.before.iter() {
            if joined.get(g.body(body).written.0, 0).is_some() {
                kept.push(body);
            }
        }
        more.before = kept;
        if let Some(c) = compared.add(g, &[], &more) {
            let blame = if c.field.rank() < 2
                && let Definition::Alias { target, .. } = g.body(c.next).kind
            {
                g.expr(target).site
            } else {
                site
            };
            return Verdict::Refused(Failure {
                violation: Violation::Declaration(c),
                site: blame,
            });
        }
    }
    Verdict::Admitted
}

impl Submitted {
    /// Once a selected clause was admitted, compare its declarations with
    /// the copies. A conflict in it stands at the import of the module
    /// that writes the clause. A clause of the document has none.
    pub fn join(&mut self, ready: &Analysis, view: Instance, import: Option<Site>) {
        if !matches!(self.result, Verdict::Admitted) || view.0 >= self.bodies {
            return;
        }
        if let Some(Verdict::Admitted) = ready.admission {
            let joined = surviving(ready, view);
            self.result = check_copy(&mut self.program, &mut self.compared, &joined, view, import);
        }
    }
}
