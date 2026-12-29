//! The shared [structural queries][law]. Identities in this table are
//! contextual body instances. An unresolved identity can prove presence
//! but cannot provide a callee, a namespace or a completed publication.
//! conformance: open-two-spellings-one-provider,
//! closed-list-must-fallback-name-is-checked, closed-list-may-fallback-name-is-runtime.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/static-structure-query-contracts-2026-10.md

#![warn(clippy::arithmetic_side_effects)]

mod agreement;
mod deferred;
mod gain;
mod inputs;
mod opens;
mod order;
mod queries;
mod solve;
#[cfg(test)]
mod tests;

use crate::budget::Meter;
pub(crate) use gain::Gains;
pub(crate) use solve::Layers;

use crate::graph::{Definition, Graph, Instance, Member, Name, Node, Term};
use crate::prelude::Prelude;
use crate::scope::{Chain, Declaration, Index, Ingress, Scopes};
use crate::walk::Position;

#[derive(Clone, Copy)]
pub enum Resolution {
    Unused,
    Pending,
    Present,
    Missing,
    Parameter(Instance),
    Direct(Member),
    Opened(Instance, Member),
    Ambiguous(Instance),
}

impl Resolution {
    /// Only a uniquely selected declaration has a callable to project.
    pub fn member(self) -> Option<Member> {
        match self {
            Self::Direct(m) | Self::Opened(_, m) => Some(m),
            Self::Pending
            | Self::Present
            | Self::Unused
            | Self::Missing
            | Self::Parameter(_)
            | Self::Ambiguous(_) => None,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Intrinsic {
    String,
    Invoke,
    Arguments,
    Algorithm,
}

#[derive(Clone, Copy)]
pub enum Miss {
    May,
    Always,
}

#[derive(Clone, Copy)]
pub enum Route {
    Pending,
    Declared(Member),
    BranchOnly(Instance),
    Failure,
    Intrinsic(Miss, Intrinsic),
    Extension(Miss),
}

#[derive(Clone, Copy)]
pub enum Namespace {
    Pending,
    Known(Instance),
    Runtime(Option<Instance>),
    Value,
    Failure,
}

/// The target graph differs from the namespace graph. A braced carrier
/// terminates the latter even when the former has a reference successor.
#[derive(Clone, Copy)]
pub enum Link {
    Pending,
    Calculation,
    Runtime(Node),
    Target(Instance),
}

#[derive(Clone, Copy)]
pub enum Endpoint {
    Pending,
    Refused,
    Body(Instance),
    Runtime(Instance),
}

#[derive(Clone, Copy)]
pub enum Open {
    Pending,
    Invalid,
    Parameter(Node),
    Missing(Node),
    Private(Node),
    Provider(Instance),
}

#[derive(Clone, Copy)]
pub struct Provider {
    pub written: Node,
    pub key: Instance,
}

#[derive(Clone, Copy)]
pub struct Input {
    pub name: Name,
    pub first: Node,
    pub fallback: Option<Node>,
}

#[derive(Clone, Copy)]
pub struct Reference {
    pub resolution: Resolution,
    pub route: Route,
    pub receiver: Namespace,
    /// The non-transported path is diagnostic evidence only. A written
    /// runtime alias can still explain an inferred fallback name.
    pub written: Option<Instance>,
    pub open: Open,
    /// D1 replaces this extension by a call with a spread first slot.
    pub lowered: Option<Member>,
    // Certificates vote only on observations. They never select a callee.
    participates: bool,
    non_runtime: bool,
}

impl Reference {
    fn initial() -> Self {
        Self {
            resolution: Resolution::Unused,
            route: Route::Pending,
            receiver: Namespace::Pending,
            written: None,
            open: Open::Pending,
            lowered: None,
            participates: false,
            non_runtime: false,
        }
    }
}

#[derive(Clone, Copy)]
enum Gate {
    Waiting,
    Allow,
    Refuse,
}

/// Whether the references of a transparent row ever end. A loop of
/// them never does, and neither does any path that runs into one.
#[derive(Clone, Copy)]
enum Extent {
    Waiting,
    Ends,
    Endless,
}

/// The body whose own row decides how a path goes on. A step names the
/// first member still to be found below that body.
#[derive(Clone, Copy)]
struct Stop {
    body: Instance,
    step: Option<Node>,
}

pub struct Summary {
    /// The last written reference on the way to the callable.
    naming: Option<Node>,
    pub inputs: Vec<Input>,
    pub undecided: Vec<Name>,
    pub detected: Vec<Node>,
    pub complete: bool,
    pub providers: Vec<Provider>,
    pub closed: bool,
    pub link: Link,
    pub endpoint: Endpoint,
    pub surface: Namespace,
    pub direct: Namespace,
    direct_target: Option<Instance>,
    // The body that still has to give this one a member.
    direct_wait: Option<Instance>,
    // Terminal reference whose direct head failed. Selection can turn
    // this particular body into a calculation with its own namespace.
    direct_miss: Option<Instance>,
    pub transparent: bool,
    /// The lone name or path of the body. A Grace marker on it moves an
    /// inferred parameter. It never changes what the name refers to.
    pub row: Option<Node>,
    /// Keep a marked row a calculation during inference. The recovered
    /// row can still form a reference after detection removes its marker.
    held_marker: bool,
    /// The lone row is the right side of a deconstruction. Path and cycle
    /// queries read it as written. The body has no output to forward, so
    /// a call of the body ends there.
    hoisted: bool,
    pub inferred: bool,
    has_input: bool,
    guard: Gate,
    extent: Extent,
    returned: bool,
}

/// Braces, declarations and opens each give a body its own structure.
/// So does the root of a loaded module, even if its text is one name.
pub(crate) fn unbraced(arena: &Graph, id: Instance) -> bool {
    let body = arena.body(id);
    !body.block
        && body.module.is_none()
        && body.properties.is_empty()
        && arena.bundle_items(body.opens).is_empty()
}

fn referring(term: Term) -> bool {
    matches!(
        term,
        Term::Read(_)
            | Term::Parameter(_)
            | Term::Dot {
                arguments: None,
                ..
            }
    )
}

/// A path that names declarations all the way to its head. A block can
/// only be the head of a member path.
fn static_path(arena: &Graph, row: Node) -> bool {
    matches!(
        arena.expr(queries::head(arena, row, false)).term,
        Term::Read(_) | Term::Block(_)
    )
}

#[expect(
    clippy::get_first,
    reason = "K2: the pinned extraction models slice.get"
)]
fn lone_row(arena: &Graph, scopes: &Scopes, id: Instance) -> Option<Node> {
    let a = arena.body(id);
    let level = scopes.level(id);
    if !matches!(a.kind, Definition::Inferred)
        || matches!(level.ingress, None | Some(Ingress::Root))
        || a.assignment.is_some()
        || level.written.len() != 1
    {
        return None;
    }
    if let Some(row) = level.written.get(0) {
        let written = plain(arena, row.value);
        if referring(arena.expr(written).term) {
            return Some(written);
        }
    }
    None
}

/// A marker on the only name can decide whether a reference exists.
/// A marker on a dot fallback has no bearing on the path's head.
#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
fn marked_name(arena: &Graph, scopes: &Scopes, id: Instance) -> Option<(Node, Name)> {
    if let Some(first) = scopes.level(id).written.get(0)
        && let Term::Grace(..) = arena.expr(first.value).term
    {
        let n = plain(arena, first.value);
        if let Term::Read(name) = arena.expr(n).term {
            return Some((n, name));
        }
    }
    None
}

/// At selection an inline open block starts at the prelude. Its raw
/// structure cannot borrow the clause's earlier judgment about a marker.
fn selected_inline(scopes: &Scopes, id: Instance) -> bool {
    let mut inline = false;
    if let Some(root) = scopes.first()
        && matches!(scopes.level(root).ingress, Some(Ingress::Arm(..)))
    {
        let mut current = Some(id);
        while !inline && let Some(at) = current {
            let level = scopes.level(at);
            inline = matches!(level.ingress, Some(Ingress::Inline(_)));
            current = level.parent;
        }
    }
    inline
}

/// In a loading clause only a written declaration or binder establishes
/// the marker's refusal before selection. An opened name can still change.
fn pending_marker(arena: &Graph, scopes: &Scopes, id: Instance) -> bool {
    let Some((_, name)) = marked_name(arena, scopes, id) else {
        return false;
    };
    if selected_inline(scopes, id) {
        return true;
    }
    if scopes.level(id).region == 0 {
        return false;
    }
    match scopes.select(id, name, Chain::Lexical) {
        Some(Declaration::Property(..)) => false,
        Some(Declaration::Parameter(_, binding)) => {
            matches!(binding.capture.record, crate::graph::Record::Detected(_))
        }
        None => true,
    }
}

impl Summary {
    /// The row still contributes to detection and orders its own input.
    /// Only the reference and the projections through it stop here.
    fn keep_marker(&mut self, id: Instance) {
        self.held_marker = true;
        self.transparent = false;
        self.link = Link::Calculation;
        self.endpoint = Endpoint::Body(id);
        self.extent = Extent::Ends;
        self.direct = Namespace::Known(id);
        self.surface = Namespace::Known(id);
    }

    fn new(arena: &Graph, scopes: &Scopes, id: Instance) -> Self {
        let row = lone_row(arena, scopes, id);
        let hoisted = row.is_some() && arena.only(arena.body(id).output).is_none();
        let closed = arena.bundle_items(arena.body(id).opens).is_empty();
        let transparent = row.is_some() && unbraced(arena, id);
        let surface = if transparent {
            Namespace::Pending
        } else {
            Namespace::Known(id)
        };
        let extent = if transparent {
            Extent::Waiting
        } else {
            Extent::Ends
        };
        let (link, endpoint) = if row.is_some() {
            (Link::Pending, Endpoint::Pending)
        } else {
            (Link::Calculation, Endpoint::Body(id))
        };
        let inferred = matches!(arena.body(id).kind, Definition::Inferred)
            && !matches!(
                arena.body(id).assignment,
                Some(crate::graph::Deconstruction::Holder(_))
            );
        let mut summary = Self {
            inputs: Vec::new(),
            undecided: Vec::new(),
            detected: Vec::new(),
            complete: !inferred,
            providers: Vec::new(),
            closed,
            link,
            endpoint,
            surface,
            direct: surface,
            direct_target: None,
            direct_wait: None,
            direct_miss: None,
            naming: None,
            transparent,
            row,
            held_marker: false,
            hoisted,
            inferred,
            has_input: false,
            guard: Gate::Allow,
            extent,
            returned: false,
        };
        if row.is_some() && pending_marker(arena, scopes, id) {
            summary.keep_marker(id);
        }
        summary
    }
}

pub struct Facts {
    pub prelude: Prelude,
    pub summaries: Vec<Summary>,
    pub references: Vec<Reference>,
    pub settled: bool,
    candidates: Index<()>,
    absent: Index<()>,
    branch_names: Index<()>,
    // Only populated for already rejected duplicate declarations. The
    // recovered signature and dependency maps contain the last entry
    // for such a name. Structural syntax queries keep their own surface.
    recovered: Index<Member>,
    // The first public declaration of each name in such a body. An open
    // passes over a private one in front of it.
    offered: Index<Member>,
    offers: opens::Offers,
    /// Whether a declaration that an operation has read spreads its output.
    pub(crate) spreads: bool,
}

impl Facts {
    /// # Panics
    /// The handle must belong to this operation.
    pub fn summary(&self, id: Instance) -> &Summary {
        let Some(s) = self.summaries.get(id.0) else {
            unreachable!("invariant: one summary per contextual body")
        };
        s
    }

    fn edit(&mut self, id: Instance) -> &mut Summary {
        let Some(s) = self.summaries.get_mut(id.0) else {
            unreachable!("invariant: one summary per contextual body")
        };
        s
    }

    /// # Panics
    /// Only written nodes have static facts.
    pub fn reference(&self, n: Node) -> Reference {
        let Some(&v) = self.references.get(n.0) else {
            unreachable!("invariant: one reference slot per written expression")
        };
        v
    }

    fn at(&mut self, n: Node) -> &mut Reference {
        let Some(v) = self.references.get_mut(n.0) else {
            unreachable!("invariant: registered written expression")
        };
        v
    }

    pub(crate) fn intrinsic(&self, name: Name) -> Option<Intrinsic> {
        if name.0 == self.prelude.string.0 {
            Some(Intrinsic::String)
        } else if name.0 == self.prelude.invoke.0 {
            Some(Intrinsic::Invoke)
        } else if name.0 == self.prelude.arguments.0 {
            Some(Intrinsic::Arguments)
        } else if name.0 == self.prelude.algorithm.0 {
            Some(Intrinsic::Algorithm)
        } else {
            None
        }
    }

    /// Whether a body is known to infer a name.
    pub(crate) fn infers(&self, id: Instance, name: Name) -> bool {
        let mut found = false;
        for input in self.summary(id).inputs.iter() {
            found = found || input.name.0 == name.0;
        }
        found
    }

    pub(crate) fn branch_member(&self, id: Instance, name: Name) -> bool {
        self.branch_names.get(id.0, name.0).is_some()
    }

    /// The member that an open of `owner` can select for a name.
    ///
    /// # Panics
    /// The handles must belong to this operation.
    pub fn public_member(
        &self,
        arena: &Graph,
        scopes: &Scopes,
        owner: Instance,
        name: Name,
    ) -> Option<Member> {
        let mut found = scopes.member(owner, name);
        if let Some(first) = found
            && !arena.property(first).public
        {
            found = None;
            if let Some(&later) = self.offered.get(owner.0, name.0) {
                found = Some(later);
            }
        }
        found
    }

    fn duplicates(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        let properties = &arena.body(id).properties;
        let mut repeated = false;
        let mut i = properties.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&m) = properties.get(i) {
                let name = arena.property(m).name;
                if let Some(first) = scopes.member(id, name)
                    && first.0 != m.0
                {
                    self.recovered.insert(id.0, name.0, m);
                    repeated = true;
                }
            }
        }
        if repeated {
            for &m in properties.iter() {
                let p = arena.property(m);
                if p.public {
                    self.offered.insert(id.0, p.name.0, m);
                }
            }
        }
    }

    fn census(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        self.duplicates(arena, scopes, id);
        if let Some(Ingress::Arm(family, _)) = scopes.level(id).ingress {
            for &m in arena.body(id).properties.iter() {
                self.branch_names
                    .insert(family.0, arena.property(m).name.0, ());
            }
        }
        if self.summary(id).inferred {
            self.collect_candidates(arena, scopes, id);
        }
    }

    /// Enter a body once under each name that it declares for an open.
    fn publish(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        for &m in arena.body(id).properties.iter() {
            let name = arena.property(m).name;
            if let Some(first) = self.public_member(arena, scopes, id, name)
                && first.0 == m.0
            {
                self.offers.declare(name, id);
            }
        }
    }

    pub(crate) fn recovered_member(&self, arena: &Graph, m: Member) -> Member {
        if self.recovered.len() != 0 {
            let p = arena.property(m);
            if let Some(&last) = self.recovered.get(p.owner.0, p.name.0) {
                return last;
            }
        }
        m
    }

    fn collect_candidates(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        for &n in scopes.level(id).occurrences.iter() {
            if let Term::Read(name) = arena.expr(n).term
                && let Some(site) = scopes.site(n)
                && !site.in_open
            {
                self.candidates.insert(id.0, name.0, ());
            }
        }
    }

    pub(crate) fn empty(prelude: Prelude) -> Self {
        Self {
            prelude,
            summaries: Vec::new(),
            references: Vec::new(),
            settled: false,
            candidates: Index::new(),
            absent: Index::new(),
            branch_names: Index::new(),
            recovered: Index::new(),
            offered: Index::new(),
            offers: opens::Offers::new(),
            spreads: false,
        }
    }

    /// Enter the bodies of the latest operation. What an earlier one has
    /// settled stays as it is.
    fn extend(&mut self, arena: &Graph, scopes: &Scopes) {
        let known = self.summaries.len();
        self.settled = false;
        while self.summaries.len() < arena.bodies.len() {
            let id = Instance(self.summaries.len());
            self.summaries.push(Summary::new(arena, scopes, id));
        }
        while self.references.len() < arena.nodes.len() {
            self.references.push(Reference::initial());
        }
        self.offers.extend(arena);
        if known == 0 {
            // The prelude and its namespaces are no part of the order.
            let prelude = self.prelude;
            self.publish(arena, scopes, prelude.owner);
            self.publish(arena, scopes, prelude.math);
        }
        for &id in scopes.order.iter() {
            // An earlier selection can have loaded a module that no body
            // reached before.
            if id.0 < known {
                *self.edit(id) = Summary::new(arena, scopes, id);
            }
            self.census(arena, scopes, id);
            self.publish(arena, scopes, id);
        }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    pub(crate) fn known(&self, arena: &Graph, n: Node) -> Option<Instance> {
        let r = self.reference(n);
        match arena.expr(n).term {
            Term::Block(id) => Some(id),
            Term::Read(_) => {
                if let Some(m) = r.resolution.member() {
                    Some(arena.property(m).body)
                } else {
                    None
                }
            }
            Term::Dot {
                arguments: None, ..
            } => {
                if let Route::Declared(m) = r.route {
                    Some(arena.property(m).body)
                } else {
                    None
                }
            }
            Term::Grace(inner, _, _) => {
                if let Some(m) = self.reference(inner).resolution.member() {
                    Some(arena.property(m).body)
                } else {
                    None
                }
            }
            Term::Number(_)
            | Term::Text(_, _)
            | Term::Boolean(_)
            | Term::Empty
            | Term::Hole
            | Term::Parameter(_)
            | Term::Capture(_)
            | Term::List(_)
            | Term::Call(_, _)
            | Term::Dot {
                arguments: Some(_), ..
            }
            | Term::Select(_, _)
            | Term::Spread(_, _)
            | Term::Unary(_, _)
            | Term::Binary(_, _, _)
            | Term::Comparison(_, _) => None,
        }
    }
}

pub(crate) fn plain(arena: &Graph, node: Node) -> Node {
    let mut n = node;
    while let Term::Grace(inner, _, _) = arena.expr(n).term {
        n = inner;
    }
    n
}

pub(crate) fn fallback(arena: &Graph, scopes: &Scopes, n: Node) -> Option<Node> {
    let mut cursor = n;
    while let Some(edge) = scopes.site(cursor) {
        if matches!(edge.position, Position::Fallback) {
            return edge.parent;
        }
        if let Some(parent) = edge.parent
            && matches!(arena.expr(parent).term, Term::Grace(..))
        {
            cursor = parent;
        } else {
            return None;
        }
    }
    None
}

/// Settle the bodies of the latest operation. Earlier ones only answer.
pub(crate) fn settle(
    arena: &Graph,
    scopes: &mut Scopes,
    facts: &mut Facts,
    layers: &mut Layers,
    meter: &mut Meter,
) {
    facts.extend(arena, scopes);
    solve::run(arena, scopes, facts, layers, meter);
    if meter.failure.is_none() {
        facts.order_inputs(arena, scopes);
        if !scopes.regions.is_empty() {
            facts.opened_verdicts(arena, scopes);
        }
    }
}
