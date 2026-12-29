//! What a [shared part][law] can read of the scopes around it: the names
//! whose outer declarations can affect an alias cycle. Where two contexts
//! declare these names in the same places, one validation covers both.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee

use super::order::{Order, alias_head};
use super::{Definition, Graph, Index, Instance, Name, Part, Term};
use crate::budget::Meter;
use crate::preflight::child;

fn is_alias(g: &Graph, id: Instance) -> bool {
    let Some(body) = g.bodies.get(id.0) else {
        return false;
    };
    matches!(body.kind, Definition::Alias { .. })
}

/// Only a declaration that is itself an alias lets a bare name take
/// another step. Collect all such names once, including names on supplied
/// parents. An unused declaration can only make this set larger.
fn alias_names(g: &Graph) -> Index<()> {
    let mut names = Index::new();
    for property in g.members.iter() {
        if is_alias(g, property.body) {
            names.insert(property.name.0, 0, ());
        }
    }
    names
}

/// A bare read that cannot reach an alias ends every chase, whether the
/// name is missing or names an ordinary body. A dotted path may continue
/// through an ordinary body to an alias, so it always keeps its head.
fn dependency(g: &Graph, aliases: &Index<()>, id: Instance) -> Option<Name> {
    if let Definition::Alias { target, .. } = g.body(id).kind
        && let Term::Read(name) = g.expr(target).term
        && aliases.get(name.0, 0).is_none()
    {
        return None;
    }
    alias_head(g, id)
}

/// Names in the order of their first occurrence, without those that the
/// level between them declares.
struct Union {
    level: Option<Instance>,
    names: Vec<Name>,
    seen: Index<()>,
}

impl Union {
    fn new(level: Option<Instance>) -> Self {
        Self {
            level,
            names: Vec::new(),
            seen: Index::new(),
        }
    }

    fn add(&mut self, order: &Order, name: Name) {
        if let Some(id) = self.level
            && order.members.get(id.0, name.0).is_some()
        {
            return;
        }
        if self.seen.insert(name.0, 0, ()) {
            self.names.push(name);
        }
    }

    fn join(&mut self, order: &Order, names: &[Name], clock: &mut Meter) {
        if clock.spend(names.len()) {
            for &name in names.iter() {
                self.add(order, name);
            }
        }
    }
}

fn submitted_names(g: &Graph) -> Index<()> {
    let mut declared = Index::new();
    for property in g.members.iter() {
        declared.insert(property.name.0, 0, ());
    }
    declared
}

/// A dotted receiver can read an ordinary property. When none of
/// a list's heads are declared anywhere, no lexical path can supply
/// one. Keep the full free-name lists for each part and record that
/// fact once per list, including any names supplied by host parents.
fn absent(g: &Graph, lists: &[Vec<Name>]) -> Vec<bool> {
    let declared = submitted_names(g);
    let mut unused = Vec::new();
    for names in lists {
        let mut missing = true;
        for &name in names.iter() {
            missing = missing && declared.get(name.0, 0).is_none();
        }
        unused.push(missing);
    }
    unused
}

pub(super) struct Regions {
    /// The list at zero is empty. An expression whose operands read the
    /// same names shares their list.
    lists: Vec<Vec<Name>>,
    places: Index<usize>,
    absent: Vec<bool>,
}

impl Regions {
    /// The order lists every part after the parts below it.
    pub(super) fn new(g: &Graph, order: &Order, clock: &mut Meter) -> Self {
        let mut regions = Self {
            lists: Vec::new(),
            places: Index::new(),
            absent: Vec::new(),
        };
        regions.lists.push(Vec::new());
        let aliases = alias_names(g);
        for &part in order.after.iter() {
            regions.record(g, order, &aliases, part, clock);
        }
        if regions.has_dependencies() {
            regions.absent = absent(g, &regions.lists);
        }
        regions
    }

    fn place(&self, part: Part) -> usize {
        let (tag, id) = part.key();
        if let Some(&i) = self.places.get(tag, id) {
            i
        } else {
            0
        }
    }

    pub(super) fn has_dependencies(&self) -> bool {
        self.lists.len() > 1
    }

    pub(super) fn independent(&self, part: Part) -> bool {
        matches!(self.absent.get(self.place(part)), Some(true))
    }

    pub(super) fn names(&self, part: Part) -> &[Name] {
        let Some(names) = self.lists.get(self.place(part)) else {
            unreachable!("invariant: a place refers to a recorded list")
        };
        names
    }

    fn record(
        &mut self,
        g: &Graph,
        order: &Order,
        aliases: &Index<()>,
        part: Part,
        clock: &mut Meter,
    ) {
        let place = match part {
            // A parent level and a module start a context of their own.
            Part::Level(_) => 0,
            Part::Body(id) => {
                if g.body(id).module.is_some() {
                    0
                } else {
                    self.union(g, order, aliases, part, clock)
                }
            }
            Part::Expr(_) | Part::Rows(..) | Part::Head(_) | Part::Patterns(_) => {
                self.below(g, order, aliases, part, clock)
            }
        };
        if place != 0 {
            let (tag, id) = part.key();
            self.places.insert(tag, id, place);
        }
    }

    fn below(
        &mut self,
        g: &Graph,
        order: &Order,
        aliases: &Index<()>,
        part: Part,
        clock: &mut Meter,
    ) -> usize {
        let mut held = 0usize;
        let mut several = false;
        let mut i = 0usize;
        while let Some(edge) = child(g, part, i, true) {
            let next = self.place(edge.part);
            if held == 0 {
                held = next;
            } else if next != 0 && next != held {
                several = true;
            }
            i = i.saturating_add(1);
        }
        if several {
            self.union(g, order, aliases, part, clock)
        } else {
            held
        }
    }

    fn union(
        &mut self,
        g: &Graph,
        order: &Order,
        aliases: &Index<()>,
        part: Part,
        clock: &mut Meter,
    ) -> usize {
        let level = if let Part::Body(id) = part {
            Some(id)
        } else {
            None
        };
        let mut found = Union::new(level);
        if let Some(id) = level
            && let Some(name) = dependency(g, aliases, id)
            && clock.spend(1)
        {
            found.add(order, name);
        }
        // The same list can occur on many edges. It contributes once
        // per parent, even if other lists occur between those edges.
        let mut joined = Index::new();
        let mut i = 0usize;
        while let Some(edge) = child(g, part, i, true) {
            let place = self.place(edge.part);
            if joined.insert(place, 0, ()) {
                found.join(order, self.names(edge.part), clock);
            }
            i = i.saturating_add(1);
        }
        let size = found.names.len();
        if size == 0 || !clock.allocate((size / 8).saturating_add(1)) {
            return 0;
        }
        let place = self.lists.len();
        self.lists.push(found.names);
        place
    }
}
