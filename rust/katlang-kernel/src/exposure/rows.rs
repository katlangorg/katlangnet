//! [Q-42][rule]. The whole-root response applies when no output
//! identifies any missing inputs. No gate is attached to a host graph.
//!
//! [rule]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#missing-root-inputs-follow-output-row-order-q-42-2026-11-28

use super::{Definition, Exposure, Flow, Graph, Index, Instance, Member, Name, Rows};
use crate::graph::{Identity, PatternKind, Patterns};
use crate::signature::requires;
use crate::walk::PatternWalk;

#[derive(Clone, Copy)]
pub enum Gate {
    Ready,
    Whole(Patterns),
    Before(usize),
}

pub struct RowInputs {
    identity: Identity,
    root: Instance,
    opens: Rows,
    properties: Vec<Member>,
    output: Rows,
    parameters: Patterns,
    pub names: Vec<Vec<Name>>,
    pub first: usize,
}

fn same_members(left: &[Member], right: &[Member]) -> bool {
    let mut same = left.len() == right.len();
    for (i, &m) in left.iter().enumerate() {
        if let Some(&p) = right.get(i)
            && m.0 != p.0
        {
            same = false;
        }
    }
    same
}
impl RowInputs {
    fn matches(&self, arena: &Graph, root: Instance) -> bool {
        if root.0 != self.root.0 {
            return false;
        }
        let a = arena.body(root);
        if a.identity.0 != self.identity.0
            || a.opens.0 != self.opens.0
            || a.output.0 != self.output.0
            || a.parameters.0 != self.parameters.0
            || a.properties.len() != self.properties.len()
            || !matches!(a.kind, Definition::Inferred)
        {
            return false;
        }
        same_members(&a.properties, &self.properties)
    }
}

impl Exposure {
    /// Computes the step the row evaluator should take on the admitted
    /// source graph. The public host entry cannot supply row facts.
    /// # Panics
    /// The root must be an admitted body in the same immutable arena.
    pub fn gate(&self, arena: &Graph, root: Instance) -> Gate {
        if let Some(ref rows) = self.rows
            && rows.matches(arena, root)
        {
            return Gate::Before(rows.first);
        }
        let signature = arena.body(root).parameters;
        if requires(arena, signature) {
            Gate::Whole(signature)
        } else {
            Gate::Ready
        }
    }
}

// Transpose the relation twice. This visits only actual requirements,
// even for a wide root with one distinct input per row.
struct Bucket {
    name: Name,
    rows: Vec<usize>,
}

fn signature(arena: &Graph, list: Patterns) -> (Index<usize>, Vec<Bucket>) {
    let mut keys = Index::new();
    let mut order = Vec::new();
    let mut cursor = PatternWalk::start(list);
    while let Some(p) = cursor.next(arena) {
        if let PatternKind::Bind(binding) = p.kind
            && keys.insert(binding.name.0, 0, order.len())
        {
            order.push(Bucket {
                name: binding.name,
                rows: Vec::new(),
            });
        }
    }
    (keys, order)
}

fn transpose(order: &[Bucket], size: usize) -> (Vec<Vec<Name>>, usize) {
    let mut rows = Vec::new();
    let mut first = size;
    while rows.len() < size {
        rows.push(Vec::new());
    }
    for b in order.iter() {
        for &i in b.rows.iter() {
            if let Some(row) = rows.get_mut(i) {
                row.push(b.name);
            }
            if i < first {
                first = i;
            }
        }
    }
    (rows, first)
}

impl Flow {
    fn charge_rows(&self, id: Instance, keys: &Index<usize>, order: &mut [Bucket]) {
        for (i, &slot) in self.row_slots.iter().enumerate() {
            for need in self.set(slot).needs.iter() {
                if need.owner.0 == id.0
                    && let Some(&j) = keys.get(need.name.0, 0)
                    && let Some(bucket) = order.get_mut(j)
                {
                    bucket.rows.push(i);
                }
            }
        }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    pub(super) fn row_inputs(&self, arena: &Graph, root: Option<Instance>) -> Option<RowInputs> {
        let Some(id) = root else {
            return None;
        };
        let a = arena.body(id);
        if !matches!(a.kind, Definition::Inferred) || !requires(arena, a.parameters) {
            return None;
        }
        let (keys, mut order) = signature(arena, a.parameters);
        self.charge_rows(id, &keys, &mut order);
        let (names, first) = transpose(&order, self.row_slots.len());
        if first >= names.len() {
            return None;
        }
        let mut properties = Vec::new();
        for &p in a.properties.iter() {
            properties.push(p);
        }
        Some(RowInputs {
            identity: a.identity,
            root: id,
            opens: a.opens,
            properties,
            output: a.output,
            parameters: a.parameters,
            names,
            first,
        })
    }
}
