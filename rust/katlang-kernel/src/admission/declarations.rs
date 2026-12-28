//! Compare each occurrence with the first one of its identity. The
//! lowest rank anywhere wins, with traversal order as the tie-break.

use super::written::Shapes;
use super::{Access, Conflict, Definition, Field, Graph, Index, Instance, Order};

fn user(kind: Definition) -> bool {
    matches!(
        kind,
        Definition::Inferred | Definition::Written | Definition::Branch
    )
}

pub(super) fn difference(
    g: &Graph,
    exact: &Shapes,
    left: Instance,
    right: Instance,
) -> Option<Field> {
    let a = g.body(left);
    let b = g.body(right);
    if let (
        Definition::Alias {
            target: s,
            reference: u,
            ..
        },
        Definition::Alias {
            target: t,
            reference: v,
            ..
        },
    ) = (a.kind, b.kind)
    {
        if exact.node(s) != exact.node(t) {
            return Some(Field::AliasTarget);
        }
        if u != v {
            return Some(Field::AliasKind);
        }
        if exact.rows(a.opens) != exact.rows(b.opens) {
            return Some(Field::AliasOpens);
        }
        if exact.members(left) != exact.members(right) {
            return Some(Field::AliasDeclarations);
        }
        return None;
    }
    if exact.members(left) != exact.members(right) {
        return Some(Field::Declarations);
    }
    if exact.rows(a.opens) != exact.rows(b.opens) {
        return Some(Field::Opens);
    }
    if user(a.kind) && user(b.kind) {
        if exact.list(a.parameters) != exact.list(b.parameters) {
            return Some(Field::Parameters);
        }
        if exact.rows(a.output) != exact.rows(b.output) {
            return Some(Field::Output);
        }
        return None;
    }
    if matches!((a.kind, b.kind), (Definition::Family, Definition::Family)) {
        if exact.branches(left) != exact.branches(right) {
            return Some(Field::Branches);
        }
        return None;
    }
    Some(Field::Kind)
}

fn earlier(held: Option<Conflict>, next: Conflict) -> Conflict {
    if let Some(first) = held
        && first.field.rank() <= next.field.rank()
    {
        return first;
    }
    next
}

pub(super) struct Tracker {
    exact: Shapes,
    first: Index<Instance>,
}

impl Tracker {
    pub(super) fn new() -> Self {
        Self {
            exact: Shapes::new(),
            first: Index::new(),
        }
    }

    pub(super) fn add(&mut self, g: &Graph, access: &[Access], scan: &Order) -> Option<Conflict> {
        for &part in scan.after.iter() {
            self.exact.visit(g, access, part);
        }
        let mut held = None;
        for &id in scan.before.iter() {
            let key = g.body(id).identity.0;
            if let Some(&first) = self.first.get(key, 0) {
                if let Some(field) = difference(g, &self.exact, first, id) {
                    held = Some(earlier(
                        held,
                        Conflict {
                            first,
                            next: id,
                            field,
                        },
                    ));
                }
            } else {
                self.first.insert(key, 0, id);
            }
        }
        held
    }
}

pub(super) fn conflict(g: &Graph, access: &[Access], order: &Order) -> Option<Conflict> {
    if !order.repeated {
        return None;
    }
    Tracker::new().add(g, access, order)
}
