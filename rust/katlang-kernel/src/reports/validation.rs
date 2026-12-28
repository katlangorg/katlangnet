//! Validate the [completed signatures and providers][law]. After a
//! rejected signature selection only the detected collisions are
//! checked. The clauses that load a module then wait for their own.
//! conformance: ownership-lifted-parameter-property-collision,
//! open-parameterized-provider-rejected, open-reference-private-member-keeps-private-names.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#static-open-target-validity-audit-8

#![warn(clippy::arithmetic_side_effects)]

use super::{Graph, Ingress, Phase, Reason, Reports, Scopes, Site};
use crate::graph::{Contract, Deconstruction, Definition, Instance, Member, Name, Node, Term};
use crate::scope::{Binding, Index, Inner};
use crate::structure::{Facts, Open, plain};
use crate::walk::{Pending, Position};

#[derive(Clone, Copy)]
pub enum Problem {
    Collision(Member, Instance, Option<Site>),
    EmptyOutput(Instance),
    Target(Node, Failure),
}

#[derive(Clone, Copy)]
pub enum Failure {
    Builtin(Node),
    Family,
    Parameters(Instance),
    Unknown(Name),
    Missing(Node, Name),
    Private(Node, Name),
    Branch(Node, Name),
    Reference(Node),
}

/// Where the blocks of one body are written.
struct Blocks {
    opened: Vec<Inner>,
    /// With the holder of the deconstruction whose right side has them.
    hoisted: Vec<(Instance, Inner)>,
    output: Vec<Inner>,
}

fn blocks(arena: &Graph, scopes: &Scopes, id: Instance) -> Blocks {
    let mut found = Blocks {
        opened: Vec::new(),
        hoisted: Vec::new(),
        output: Vec::new(),
    };
    for &n in scopes.level(id).occurrences.iter() {
        let e = arena.expr(n);
        if let Term::Block(body) = e.term
            && let Some(edge) = scopes.site(n)
        {
            let inner = Inner { body, site: e.site };
            if edge.in_open {
                found.opened.push(inner);
            } else if edge.container.0 != id.0 {
                found.hoisted.push((edge.container, inner));
            } else {
                found.output.push(inner);
            }
        }
    }
    found
}

/// Adds the blocks of one right side, which are next to each other.
/// Returns the place after them.
fn sources(
    hoisted: &[(Instance, Inner)],
    holder: Instance,
    mut next: usize,
    out: &mut Vec<Inner>,
) -> usize {
    while let Some(&(at, inner)) = hoisted.get(next) {
        if at.0 != holder.0 {
            break;
        }
        out.push(inner);
        next = next.saturating_add(1);
    }
    next
}

/// Adds the declared bodies in written order. The right side of a
/// deconstruction is a declaration there, before the ones that follow it.
fn declared(
    arena: &Graph,
    id: Instance,
    hoisted: &[(Instance, Inner)],
    mut out: Vec<Inner>,
) -> Vec<Inner> {
    let mut next = 0usize;
    for &m in arena.body(id).properties.iter() {
        let p = arena.property(m);
        if matches!(
            arena.body(p.body).assignment,
            Some(Deconstruction::Holder(_))
        ) {
            next = sources(hoisted, p.body, next, &mut out);
        } else {
            out.push(Inner {
                body: p.body,
                site: p.site,
            });
        }
    }
    out
}

fn clauses(arena: &Graph, id: Instance, out: &mut Vec<Inner>) {
    for &arm in arena.body(id).arms.iter() {
        out.push(Inner {
            body: arm.body,
            site: None,
        });
    }
}

/// The bodies directly inside one body, in the order that a walk of the
/// completed program enters them.
fn inside(arena: &Graph, scopes: &Scopes, id: Instance) -> Vec<Inner> {
    let own = blocks(arena, scopes, id);
    let mut out = declared(arena, id, &own.hoisted, own.opened);
    clauses(arena, id, &mut out);
    for &inner in own.output.iter() {
        out.push(inner);
    }
    out
}

fn conflicting(
    arena: &Graph,
    scopes: &Scopes,
    id: Instance,
    name: Name,
) -> Option<(Instance, Binding)> {
    let mut at = Some(id);
    while let Some(owner) = at {
        let level = scopes.level(owner);
        if matches!(level.ingress, Some(Ingress::Root)) && owner.0 != id.0 {
            return None;
        }
        // The nearest binding decides. While a module can still change it,
        // the verdict waits, whatever the levels around it bind.
        if let Some(b) = scopes.completed(arena, owner, name) {
            let written = matches!(
                arena.body(owner).kind,
                Definition::Written | Definition::Branch
            );
            return if written || scopes.fixed_text(arena, owner) {
                Some((owner, b))
            } else {
                None
            };
        }
        at = level.parent;
    }
    None
}

/// Whether a level belongs to an inline `open` block of a waiting clause.
/// The provisional view describes no provider there.
fn undescribed(scopes: &Scopes, id: Instance) -> bool {
    let mut at = Some(id);
    while let Some(owner) = at {
        let level = scopes.level(owner);
        if level.region == 0 {
            return false;
        }
        if matches!(level.ingress, Some(Ingress::Inline(_))) {
            return true;
        }
        at = level.parent;
    }
    false
}

fn builtin(arena: &Graph, id: Instance) -> bool {
    matches!(
        arena.body(id).kind,
        Definition::Native(Contract::Callback | Contract::Loop | Contract::Values)
    )
}

fn provider(arena: &Graph, id: Instance, target: Node) -> Option<Failure> {
    let b = arena.body(id);
    if builtin(arena, id) {
        Some(Failure::Builtin(target))
    } else if matches!(b.kind, Definition::Family) {
        Some(Failure::Family)
    } else if !arena.items(b.parameters).is_empty() {
        Some(Failure::Parameters(id))
    } else {
        None
    }
}

fn unknown(arena: &Graph, facts: &Facts, step: Node) -> Option<Failure> {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "only a name or a step can be missing"
    )]
    match arena.expr(step).term {
        Term::Read(name) => Some(Failure::Unknown(name)),
        Term::Dot {
            receiver, member, ..
        } => {
            if let Open::Provider(id) = facts.reference(receiver).open
                && facts.branch_member(id, member)
            {
                Some(Failure::Branch(receiver, member))
            } else {
                Some(Failure::Missing(receiver, member))
            }
        }
        _ => None,
    }
}

fn first_invalid(arena: &Graph, facts: &Facts, n: Node) -> Option<Failure> {
    let mut current = n;
    while let Term::Dot { receiver, .. } = arena.expr(current).term {
        if !matches!(facts.reference(receiver).open, Open::Invalid) {
            return Some(Failure::Reference(current));
        }
        current = receiver;
    }
    if matches!(arena.expr(current).term, Term::Read(_)) {
        Some(Failure::Reference(current))
    } else {
        None
    }
}

fn check_target(arena: &Graph, scopes: &Scopes, facts: &Facts, n: Node) -> Option<Failure> {
    let mut head = n;
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = arena.expr(head).term
    {
        head = receiver;
    }
    if head.0 != n.0
        && let Open::Provider(id) = facts.reference(head).open
        && builtin(arena, id)
    {
        return Some(Failure::Builtin(head));
    }
    match facts.published_open(arena, scopes, n) {
        Open::Provider(id) => provider(arena, id, n),
        Open::Missing(step) => unknown(arena, facts, step),
        Open::Private(step) => {
            if let Term::Dot {
                receiver, member, ..
            } = arena.expr(step).term
            {
                Some(Failure::Private(receiver, member))
            } else {
                None
            }
        }
        Open::Invalid => first_invalid(arena, facts, n),
        Open::Pending | Open::Parameter(_) => None,
    }
}

#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
fn inferred_anchor(arena: &Graph, scopes: &Scopes, facts: &Facts, id: Instance) -> Option<Site> {
    if let Some(input) = facts.summary(id).inputs.get(0)
        && let Some(s) = arena.expr(input.first).site
    {
        return Some(s);
    }
    match scopes.level(id).ingress {
        Some(Ingress::Member(m)) => arena.property(m).site,
        Some(Ingress::Inline(n) | Ingress::Block(n)) => arena.expr(n).extent,
        Some(Ingress::Root) => first_row(arena, scopes, id),
        _ => None,
    }
}

fn first_row(arena: &Graph, scopes: &Scopes, id: Instance) -> Option<Site> {
    let mut found = None;
    for r in scopes.level(id).written.iter() {
        if found.is_none() {
            found = arena.expr(plain(arena, r.value)).site;
        }
    }
    found
}

impl Reports {
    /// The bodies of the latest operation in the order of the checks. The
    /// walk also notes where it meets each module.
    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn entered(&mut self, arena: &Graph, scopes: &Scopes) -> Vec<Instance> {
        let mut order = Vec::new();
        let mut seen = Index::new();
        let mut work = Pending::new();
        if let Some(&body) = scopes.order.get(0) {
            work.push(Inner { body, site: None });
        }
        while let Some(&at) = work.pop() {
            if !scopes.before(at.body) && !scopes.examined(at.body) && seen.insert(at.body.0, 0, ())
            {
                self.import(Phase::Validation, arena, at);
                order.push(at.body);
                let list = inside(arena, scopes, at.body);
                let mut i = list.len();
                while i > 0 {
                    i = i.saturating_sub(1);
                    if let Some(&next) = list.get(i) {
                        work.push(next);
                    }
                }
            }
        }
        order
    }

    fn invalid(&mut self, site: Site, p: Problem) {
        self.error(Phase::Validation, Some(site), Reason::Invalid(p));
    }

    fn collision(&mut self, arena: &Graph, m: Member, owner: Instance, b: Binding) {
        let prop = arena.property(m);
        let body = arena.body(prop.body);
        let problem = Problem::Collision(m, owner, b.written);
        // The clauses of an imported family have no places of their own.
        if matches!(body.kind, Definition::Family)
            && matches!(prop.site, Some(s) if s.in_document())
        {
            for arm in body.arms.iter() {
                if let Some(s) = arm.name {
                    self.invalid(s, problem);
                }
            }
        } else if let Some(s) = prop.site {
            self.invalid(s, problem);
        }
    }

    fn colliding(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        for &m in arena.body(id).properties.iter() {
            let name = arena.property(m).name;
            if let Some((owner, b)) = conflicting(arena, scopes, id, name) {
                self.collision(arena, m, owner, b);
            }
        }
    }

    fn collisions(&mut self, arena: &Graph, scopes: &Scopes, order: &[Instance], selected: bool) {
        for &id in order {
            if selected || scopes.level(id).region == 0 {
                self.colliding(arena, scopes, id);
            }
        }
    }

    fn providers(&mut self, arena: &Graph, scopes: &Scopes, facts: &Facts, order: &[Instance]) {
        for &id in order {
            for &n in scopes.level(id).occurrences.iter() {
                if let Some(edge) = scopes.site(n)
                    && matches!(edge.position, Position::Open)
                    && let Some(site) = arena.expr(n).site
                    && let Some(why) = check_target(arena, scopes, facts, n)
                    && facts.fixed_target(
                        arena,
                        scopes,
                        id,
                        n,
                        !matches!(
                            why,
                            Failure::Parameters(_) | Failure::Builtin(_) | Failure::Family
                        ),
                    )
                    && (!matches!(why, Failure::Unknown(_)) || scopes.fixed_absence(arena, id))
                    && (!matches!(why, Failure::Builtin(head) if head.0 == n.0)
                        || !undescribed(scopes, id))
                {
                    self.invalid(site, Problem::Target(n, why));
                }
            }
        }
    }

    fn outputs(&mut self, arena: &Graph, scopes: &Scopes, facts: &Facts, order: &[Instance]) {
        for &id in order {
            let body = arena.body(id);
            if matches!(body.kind, Definition::Inferred)
                && !arena.items(body.parameters).is_empty()
                && arena.bundle_items(body.output).is_empty()
                && scopes.fixed_text(arena, id)
                && let Some(site) = inferred_anchor(arena, scopes, facts, id)
            {
                self.invalid(site, Problem::EmptyOutput(id));
            }
        }
    }

    pub(crate) fn validate(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        selected: bool,
    ) {
        let order = self.entered(arena, scopes);
        self.collisions(arena, scopes, &order, selected);
        if selected {
            self.providers(arena, scopes, facts, &order);
            self.outputs(arena, scopes, facts, &order);
        }
    }
}
