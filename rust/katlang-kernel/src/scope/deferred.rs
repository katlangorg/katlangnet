//! [MOD-10][law]. Compute dependence on a not yet loaded module in
//! the written clause. A property transmits it to *all* uses of its
//! name, even in a different nested level. Ownership is a separate
//! question, answered only by the resolution authority.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![warn(clippy::arithmetic_side_effects)]

use super::{
    Deconstruction, Definition, Graph, Index, Ingress, Instance, Name, Node, Pending, Position,
    Scopes, Term,
};
use crate::modules;

#[derive(Clone, Copy)]
enum Mark {
    Body(Instance),
    Expression(Node),
}

struct Clause {
    work: Pending<Mark>,
    readers: Index<usize>,
    uses: Vec<Vec<Node>>,
    reached: Index<()>,
    /// The name of each hoisted right side of a deconstruction.
    sources: Index<Name>,
}

impl Clause {
    fn new() -> Self {
        Self {
            work: Pending::new(),
            readers: Index::new(),
            uses: Vec::new(),
            reached: Index::new(),
            sources: Index::new(),
        }
    }

    /// The right side of a deconstruction stands in the body that writes
    /// it. The targets read it by a name of its own.
    fn hoisted(&mut self, arena: &Graph, id: Instance) {
        for &m in arena.body(id).properties.iter() {
            let p = arena.property(m);
            let source = arena.body(p.body);
            if matches!(source.assignment, Some(Deconstruction::Holder(_))) {
                for &n in arena.bundle_items(source.output) {
                    self.sources.insert(n.0, 0, p.name);
                }
            }
        }
    }

    fn register(&mut self, region: usize, name: Name, n: Node) {
        if self.readers.insert(region, name.0, self.uses.len()) {
            self.uses.push(Vec::new());
        }
        if let Some(&i) = self.readers.get(region, name.0)
            && let Some(targets) = self.uses.get_mut(i)
        {
            targets.push(n);
        }
    }

    fn seed(&mut self, arena: &Graph, scopes: &mut Scopes, n: Node, directive: Name) {
        let Some(site) = scopes.site(n) else { return };
        let level = scopes.level(site.owner);
        let region = level.region;
        if modules::directive(arena, directive, n).is_some() {
            let direct = if let Some(Ingress::Member(m)) = level.ingress {
                arena.body(arena.property(m).owner).pending && modules::holder(arena, m, directive)
            } else {
                false
            };
            if !direct {
                scopes.mark_used(region);
            }
            self.work.push(Mark::Expression(n));
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "no other form writes a name"
        )]
        match arena.expr(n).term {
            Term::Read(name) | Term::Parameter(name) | Term::Dot { member: name, .. } => {
                self.register(region, name, n)
            }
            _ => {}
        }
    }

    fn forward(&mut self, scopes: &mut Scopes, region: usize, name: Name) {
        if self.reached.insert(region, name.0, ())
            && let Some(&i) = self.readers.get(region, name.0)
            && let Some(readers) = self.uses.get(i)
        {
            scopes.mark_used(region);
            for &n in readers.iter() {
                self.work.push(Mark::Expression(n));
            }
        }
    }

    fn body(&mut self, arena: &Graph, scopes: &mut Scopes, id: Instance) {
        let region = scopes.level(id).region;
        if region == 0 || scopes.level(id).reaches {
            return;
        }
        scopes.edit(id).reaches = true;
        match scopes.level(id).ingress {
            Some(Ingress::Arm(family, _)) => self.work.push(Mark::Body(family)),
            Some(Ingress::Member(m)) => {
                let p = arena.property(m);
                self.forward(scopes, region, p.name);
                self.work.push(Mark::Body(p.owner));
            }
            Some(Ingress::Block(n) | Ingress::Inline(n)) => self.work.push(Mark::Expression(n)),
            _ => {}
        }
    }

    fn expression(&mut self, scopes: &mut Scopes, n: Node) {
        let Some(site) = scopes.site(n) else { return };
        while scopes.module_reads.len() <= n.0 {
            scopes.module_reads.push(false);
        }
        let Some(mark) = scopes.module_reads.get_mut(n.0) else {
            unreachable!("invariant: one slot through the site just reached")
        };
        if *mark {
            return;
        }
        *mark = true;
        if let Some(parent) = site.parent {
            self.work.push(Mark::Expression(parent));
        } else {
            let owner = site.owner;
            if matches!(site.position, Position::Open) {
                scopes.edit(owner).opens_module = true;
            }
            if let Some(&name) = self.sources.get(n.0, 0) {
                let region = scopes.level(owner).region;
                self.forward(scopes, region, name);
            }
            self.work.push(Mark::Body(owner));
        }
    }
}

impl Scopes {
    pub(super) fn enter_region(&mut self, arena: &Graph, body: Instance, container: Instance) {
        let region = if arena.body(body).pending {
            self.regions.push(body);
            self.unused.push(true);
            self.regions.len()
        } else if arena.body(body).module.is_some() {
            0
        } else {
            self.level(container).region
        };
        let judged = self.seen(arena, body, container);
        let level = self.edit(body);
        level.region = region;
        level.judged = judged;
    }

    /// The stable number of the clause entered here, if any.
    pub(crate) fn starts_region(&self, body: Instance) -> Option<usize> {
        let region = self.level(body).region;
        if region != 0
            && let Some(&start) = self.regions.get(region.saturating_sub(1))
            && start.0 == body.0
        {
            return Some(region);
        }
        None
    }

    fn seen(&self, arena: &Graph, body: Instance, container: Instance) -> bool {
        if arena.body(body).module.is_some() {
            return false;
        }
        if self.before(container) {
            return true;
        }
        self.level(container).judged
    }

    /// Whether a waiting clause was judged with the clause around it. The
    /// errors that a module could still change then wait for a selection
    /// of this clause itself, although that module may be known by now.
    pub(crate) fn examined(&self, id: Instance) -> bool {
        let level = self.level(id);
        level.region != 0 && level.judged
    }

    fn mark_used(&mut self, region: usize) {
        if let Some(slot) = self.unused.get_mut(region.saturating_sub(1)) {
            *slot = false;
        }
    }

    pub(crate) fn independent(&self, id: Instance) -> bool {
        let region = self.level(id).region;
        region == 0 || matches!(self.unused.get(region.saturating_sub(1)), Some(true))
    }

    fn chain(&self, arena: &Graph, id: Instance) -> bool {
        let level = self.level(id);
        if level.opens_module
            || (level.reaches
                && !matches!(
                    arena.body(id).kind,
                    Definition::Branch | Definition::Written
                ))
        {
            return false;
        }
        if let Some(parent) = level.parent {
            return self.level(parent).fixed_list;
        }
        true
    }

    pub(super) fn inspect(&mut self, arena: &Graph, directive: Name) {
        let mut clause = Clause::new();
        let mut i = 0usize;
        while let Some(&id) = self.order.get(i) {
            if self.level(id).region != 0 {
                clause.hoisted(arena, id);
                let mut j = 0usize;
                while let Some(&node) = self.level(id).occurrences.get(j) {
                    clause.seed(arena, self, node, directive);
                    j = j.saturating_add(1);
                }
            }
            i = i.saturating_add(1);
        }
        while let Some(&mark) = clause.work.pop() {
            match mark {
                Mark::Expression(n) => clause.expression(self, n),
                Mark::Body(id) => clause.body(arena, self, id),
            }
        }
        let mut j = 0usize;
        while let Some(&id) = self.order.get(j) {
            if self.level(id).region != 0 {
                let fixed = self.chain(arena, id);
                self.edit(id).fixed_list = fixed;
            }
            j = j.saturating_add(1);
        }
    }

    /// A module name in a target is no evidence. Another declaration of
    /// that name can be the one that the target selects.
    pub(crate) fn fixed_opened(&self, start: Instance, through: Option<Instance>) -> bool {
        let mut current = Some(start);
        while let Some(id) = current {
            let level = self.level(id);
            if level.region == 0 {
                return true;
            }
            if level.uncertain_open {
                return false;
            }
            if let Some(limit) = through
                && id.0 == limit.0
            {
                return true;
            }
            current = level.parent;
        }
        true
    }

    pub(crate) fn fixed_binding(&self, arena: &Graph, owner: Instance) -> bool {
        self.level(owner).fixed_list
            || matches!(
                arena.body(owner).kind,
                Definition::Written | Definition::Branch
            )
    }

    /// Whether the text of a waiting clause keeps an inferred list. An
    /// inline open block stands in the body that opens it. A reference
    /// infers nothing.
    pub(crate) fn fixed_text(&self, arena: &Graph, id: Instance) -> bool {
        let mut cursor = Some(id);
        while let Some(at) = cursor {
            let level = self.level(at);
            if level.region == 0 {
                return true;
            }
            let closed = matches!(
                arena.body(at).kind,
                Definition::Written | Definition::Branch | Definition::Alias { .. }
            );
            if level.opens_module || !closed && level.reaches {
                return false;
            }
            cursor = level.parent;
            if let Some(Ingress::Inline(n)) = level.ingress
                && let Some(site) = self.site(n)
            {
                cursor = Some(site.owner);
            }
        }
        true
    }

    /// Whether no level can gain a name that none declares. The nearest
    /// inferred list of the clause answers for every one around it.
    pub(crate) fn fixed_absence(&self, arena: &Graph, site: Instance) -> bool {
        let mut cursor = Some(site);
        while let Some(id) = cursor {
            let level = self.level(id);
            if level.region == 0 {
                return true;
            }
            if !matches!(
                arena.body(id).kind,
                Definition::Written | Definition::Branch
            ) {
                return level.fixed_list;
            }
            cursor = level.parent;
        }
        true
    }

    pub(crate) fn reads_module(&self, n: Node) -> bool {
        matches!(self.module_reads.get(n.0), Some(true))
    }

    pub(crate) fn fixed_receiver(&self, site: Instance, receiver: Node) -> bool {
        self.level(site).fixed_list && !self.reads_module(receiver)
    }
}
