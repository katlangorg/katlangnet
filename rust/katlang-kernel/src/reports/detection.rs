//! Diagnostics at [parameter detection][law]. The work stack preserves
//! the detector's order. A potential miss occupies its original position
//! once its certainty is known. No report is moved to the end of the bag.
//! conformance: closed-list-must-fallback-name-is-checked,
//! closed-list-may-fallback-name-is-runtime, bare-load-has-no-value.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#grace

#![warn(clippy::arithmetic_side_effects)]

use super::{Graph, Phase, Reason, Reports};
use crate::graph::{Definition, Instance, Name, Node, Rows, Term};
use crate::overlay::Map;
use crate::scope::{Chain, Declaration, Index, Ingress, Inner, Scopes, declared};
use crate::structure::{self, Facts, Miss, Open, Resolution, Route};
use crate::walk::{self, Pending, Position};

#[derive(Clone, Copy)]
pub enum Ineffective {
    Property,
    Opened,
    Builtin,
    Branch,
    Explicit,
    Enclosing,
    Closed,
    Head,
    Uninferred,
    Structural,
    Intrinsic(Miss),
}

#[derive(Clone, Copy)]
pub enum Issue {
    Circular(Instance),
    OpenParameter(Node, Name),
    Undeclared(Instance, Name, Option<Node>),
    Grace(Name, Ineffective),
    UnboundLoad,
    Ambiguous(Name, Instance),
}

#[derive(Clone, Copy)]
enum Step {
    Enter(Inner),
    Check(Instance),
    Visit(Node),
    MemberGrace(Node),
    Children(Node, usize),
    Arguments(Rows, usize),
}

struct State {
    work: Pending<Step>,
    seen: Index<()>,
    gains: structure::Gains,
    // A refused selection never decides the misses detection left open.
    // The reports that wait for one are then not made.
    decided: bool,
}

/// Whether selection made a miss certain that detection left open.
fn confirmed(map: &Map, n: Node) -> bool {
    map.at(map.at(n).detected).confirmed
}

fn route(map: &Map, facts: &Facts, n: Node) -> Route {
    let stamp = map.at(map.output(map.at(n).detected)).route;
    if confirmed(map, n) {
        match stamp {
            Route::Intrinsic(Miss::May, k) => Route::Intrinsic(Miss::Always, k),
            Route::Extension(Miss::May) => Route::Extension(Miss::Always),
            Route::Pending
            | Route::Declared(_)
            | Route::BranchOnly(_)
            | Route::Failure
            | Route::Intrinsic(Miss::Always, _)
            | Route::Extension(Miss::Always) => stamp,
        }
    } else if matches!(stamp, Route::Pending) {
        facts.reference(n).route
    } else {
        stamp
    }
}

fn participates(map: &Map, facts: &Facts, edge: Option<Node>) -> bool {
    if let Some(n) = edge {
        matches!(route(map, facts, n), Route::Extension(Miss::Always))
    } else {
        true
    }
}

fn ineffective(
    arena: &Graph,
    facts: &Facts,
    map: &Map,
    read: (Node, Name),
    owner: Instance,
    dot: Option<Node>,
) -> Option<Ineffective> {
    let (n, name) = read;
    if let Some(edge) = dot {
        match route(map, facts, edge) {
            Route::Intrinsic(m, _) => return Some(Ineffective::Intrinsic(m)),
            Route::Extension(_) => {}
            Route::Pending | Route::Declared(_) | Route::BranchOnly(_) | Route::Failure => {
                return Some(Ineffective::Structural);
            }
        }
    }
    let kind = arena.body(owner).kind;
    match facts.reference(n).resolution {
        Resolution::Parameter(id) => {
            if id.0 != owner.0 {
                Some(Ineffective::Enclosing)
            } else if matches!(kind, Definition::Branch) {
                Some(Ineffective::Head)
            } else if matches!(kind, Definition::Written) {
                Some(Ineffective::Explicit)
            } else {
                None
            }
        }
        Resolution::Direct(m) => {
            if arena.property(m).owner.0 == facts.prelude.owner.0 {
                Some(Ineffective::Builtin)
            } else {
                Some(Ineffective::Property)
            }
        }
        Resolution::Opened(..) | Resolution::Ambiguous(_) => Some(Ineffective::Opened),
        Resolution::Missing | Resolution::Unused | Resolution::Pending | Resolution::Present => {
            if matches!(kind, Definition::Branch) {
                Some(Ineffective::Branch)
            } else if matches!(kind, Definition::Written) {
                Some(Ineffective::Closed)
            } else if facts.infers(owner, name) {
                None
            } else {
                Some(Ineffective::Uninferred)
            }
        }
    }
}

/// The level that binds a name to a parameter which no module can change.
fn fixed_parameter(arena: &Graph, scopes: &Scopes, facts: &Facts, n: Node) -> bool {
    matches!(arena.expr(n).term, Term::Read(_))
        && matches!(facts.reference(n).resolution, Resolution::Parameter(at)
            if scopes.fixed_binding(arena, at))
}

/// Whether no module of a waiting clause can change what a report on a
/// marker says. An intrinsic whose receiver is open can still be a member.
fn fixed_marker(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    at: (Node, Instance),
    reason: (Option<Node>, Ineffective),
    gains: &mut structure::Gains,
) -> bool {
    let (core, owner) = at;
    let (dot, why) = reason;
    if scopes.level(owner).region == 0 {
        return true;
    }
    let mut supplied = false;
    let mut open = false;
    if let Some(edge) = dot
        && let Term::Dot { receiver, .. } = arena.expr(edge).term
    {
        supplied = fixed_parameter(arena, scopes, facts, structure::plain(arena, receiver));
        // A marker on the lexical fallback also needs a settled
        // receiver. Detection can establish a miss independently of
        // an unrelated open on the path to the written use.
        let lexical = matches!(why, Ineffective::Opened | Ineffective::Enclosing);
        if !(supplied
            || scopes.fixed_receiver(owner, receiver)
            || lexical
                && gains.marker_miss(
                    arena,
                    scopes,
                    facts,
                    owner,
                    receiver,
                    facts.reference(edge).route,
                ))
        {
            return false;
        }
        open = confirmed(map, edge);
    }
    match why {
        Ineffective::Intrinsic(Miss::May) => supplied,
        Ineffective::Intrinsic(Miss::Always) => !open,
        Ineffective::Structural | Ineffective::Property | Ineffective::Builtin => true,
        Ineffective::Explicit | Ineffective::Head => fixed_parameter(arena, scopes, facts, core),
        Ineffective::Enclosing => {
            let Term::Read(name) = arena.expr(core).term else {
                return false;
            };
            let Resolution::Parameter(at) = facts.reference(core).resolution else {
                return false;
            };
            gains.enclosing_reason(arena, scopes, facts, at, name)
        }
        Ineffective::Opened => {
            let Term::Read(name) = arena.expr(core).term else {
                return false;
            };
            let (Resolution::Opened(level, _) | Resolution::Ambiguous(level)) =
                facts.reference(core).resolution
            else {
                return false;
            };
            gains.opened_reason(arena, scopes, facts, owner, name, level)
        }
        Ineffective::Closed | Ineffective::Branch => {
            let Term::Read(name) = arena.expr(core).term else {
                return false;
            };
            gains.settled(arena, scopes, facts, owner, name, None)
        }
        Ineffective::Uninferred => false,
    }
}

/// The dot edge that selects a name on a miss. An edge whose receiver
/// call spreads is itself a call, and its callee is an ordinary name.
fn edge(arena: &Graph, scopes: &Scopes, facts: &Facts, n: Node) -> Option<Node> {
    let mut found = structure::fallback(arena, scopes, n);
    if let Some(dot) = found
        && facts.reference(dot).lowered.is_some()
    {
        found = None;
    }
    found
}

fn grace(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    n: Node,
    state: &mut State,
    notices: &mut Reports,
) {
    if let Some(site) = scopes.site(n)
        && let Term::Grace(..) = arena.expr(n).term
    {
        let core = structure::plain(arena, n);
        let dot = edge(arena, scopes, facts, core);
        if let Term::Read(name) = arena.expr(core).term
            && let Some(why) = ineffective(arena, facts, map, (core, name), site.owner, dot)
            && (state.decided
                || scopes.level(site.owner).region != 0
                || !matches!(why, Ineffective::Intrinsic(Miss::May)))
            && fixed_marker(
                arena,
                scopes,
                facts,
                map,
                (core, site.owner),
                (dot, why),
                &mut state.gains,
            )
        {
            notices.detect(arena, n, Issue::Grace(name, why));
        }
    }
}

fn read(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    n: Node,
    notices: &mut Reports,
    gains: &mut structure::Gains,
) {
    if let Term::Read(name) = arena.expr(n).term
        && let Some(site) = scopes.site(n)
    {
        let dot = edge(arena, scopes, facts, n);
        if !participates(map, facts, dot) {
            return;
        }
        match facts.reference(n).resolution {
            Resolution::Ambiguous(level) => {
                if gains.settled(arena, scopes, facts, site.owner, name, Some(level))
                    && facts.fixed_miss(arena, scopes, site.owner, dot)
                {
                    notices.detect(arena, n, Issue::Ambiguous(name, level));
                }
            }
            Resolution::Direct(m)
                if m.0 == facts.prelude.directive.0
                    && !matches!(site.position, Position::Callee)
                    && facts.fixed_miss(arena, scopes, site.owner, dot) =>
            {
                notices.detect(arena, n, Issue::UnboundLoad);
            }
            Resolution::Direct(_)
            | Resolution::Opened(..)
            | Resolution::Missing
            | Resolution::Pending
            | Resolution::Present
            | Resolution::Parameter(_)
            | Resolution::Unused => {}
        }
    }
}

/// The targets with a parameter at their head. The parameters that the
/// body infers itself are known only after the others.
fn targets(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    id: Instance,
    own: bool,
    notices: &mut Reports,
) {
    let written = matches!(
        arena.body(id).kind,
        Definition::Written | Definition::Branch
    );
    for &n in scopes.level(id).occurrences.iter() {
        if let Some(site) = scopes.site(n)
            && matches!(site.position, Position::Open)
            && let Open::Parameter(head) = facts.reference(n).open
            && let Term::Read(name) = arena.expr(head).term
            && let Some(Declaration::Parameter(at, _)) = scopes.select(id, name, Chain::OpenHead)
            && (at.0 == id.0 && !written) == own
            && scopes.fixed_binding(arena, at)
        {
            notices.detect(arena, head, Issue::OpenParameter(n, name));
        }
    }
}

/// Whether the running receiver or a later pass decides a miss.
fn open_miss(arena: &Graph, facts: &Facts, map: &Map, edge: Option<Node>) -> bool {
    if let Some(n) = edge
        && let Term::Dot { member, .. } = arena.expr(n).term
        && facts.intrinsic(member).is_none()
    {
        return matches!(
            route(map, facts, n),
            Route::Extension(Miss::May) | Route::Pending
        );
    }
    false
}

/// Whether an open miss of a closed body could add a name to its report.
/// The names and their order are then not known yet.
fn withheld(arena: &Graph, scopes: &Scopes, facts: &Facts, map: &Map, id: Instance) -> bool {
    let mut open = false;
    for &n in scopes.level(id).occurrences.iter() {
        if let Term::Read(_) = arena.expr(n).term
            && let Some(site) = scopes.site(n)
            && !site.in_open
            && matches!(facts.reference(n).resolution, Resolution::Missing)
            && open_miss(arena, facts, map, structure::fallback(arena, scopes, n))
        {
            open = true;
        }
    }
    open
}

/// The names whose report a module can still change. A member with an
/// open miss can use its name as well. Imported text shows no occurrence,
/// so each of its members must be fixed.
fn unsettled(arena: &Graph, scopes: &Scopes, facts: &Facts, map: &Map, id: Instance) -> Index<()> {
    let mut names = Index::new();
    for &n in scopes.level(id).occurrences.iter() {
        if let Term::Read(name) = arena.expr(n).term
            && matches!(scopes.site(n), Some(site) if !site.in_open)
            && let Some(edge) = structure::fallback(arena, scopes, n)
            && matches!(facts.reference(n).resolution, Resolution::Missing)
        {
            let shown = matches!(arena.expr(n).site, Some(s) if s.in_document());
            let fixed = !participates(map, facts, Some(edge))
                || facts.fixed_miss(arena, scopes, id, Some(edge));
            if open_miss(arena, facts, map, Some(edge)) || (!shown && !fixed) {
                names.insert(name.0, 0, ());
            }
        }
    }
    names
}

fn closed(
    arena: &Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    id: Instance,
    notices: &mut Reports,
    gains: &mut structure::Gains,
) {
    let waiting = scopes.level(id).region != 0;
    let open = if waiting {
        unsettled(arena, scopes, facts, map, id)
    } else {
        Index::new()
    };
    let mut missing = Index::new();
    // A marked extension reads the callee first (D1). Keep the written
    // dot for the diagnostic explanation even when detection lowers it.
    for &n in facts.summary(id).detected.iter() {
        if let Term::Read(name) = arena.expr(n).term
            && let Some(at) = scopes.site(n)
            && !at.in_open
            && matches!(facts.reference(n).resolution, Resolution::Missing)
        {
            let fallback = structure::fallback(arena, scopes, n);
            let late = waiting && open_miss(arena, facts, map, fallback);
            // A plain name that comes first settles the occurrence order.
            // Its binding still depends on the enclosing parameter lists.
            let settled = open.get(name.0, 0).is_none()
                || (fallback.is_none() && matches!(arena.expr(n).site, Some(s) if s.in_document()));
            if (late || participates(map, facts, fallback))
                && missing.insert(name.0, 0, ())
                && !late
                && settled
                && gains.settled(arena, scopes, facts, id, name, None)
                && facts.fixed_miss(arena, scopes, id, fallback)
            {
                notices.detect(arena, n, Issue::Undeclared(id, name, fallback));
            }
        }
    }
}

// A rejected open can contain ordinary operand expressions. Their
// blocks are still elaborated at the prelude, but only the open walk
// carries the detector's diagnostic sink into a block. In particular
// list items stay in that walk and capture rows leave it.
fn reports_block(arena: &Graph, scopes: &Scopes, body: Instance) -> bool {
    let Some(Ingress::Inline(mut n)) = scopes.level(body).ingress else {
        return true;
    };
    while let Some(edge) = scopes.site(n) {
        let Some(parent) = edge.parent else {
            return true;
        };
        match edge.position {
            Position::Item => {
                if matches!(arena.expr(parent).term, Term::Capture(_)) {
                    return false;
                }
            }
            Position::Argument(_) | Position::Operand | Position::Selector | Position::Selected => {
                return false;
            }
            Position::Open
            | Position::Callee
            | Position::Grace
            | Position::Receiver
            | Position::Fallback
            | Position::Expanded
            | Position::Output(_)
            | Position::Assignment => {}
        }
        n = parent;
    }
    true
}

impl State {
    fn nodes(&mut self, scopes: &Scopes, id: Instance, assignments: bool) {
        let rows = &scopes.level(id).written;
        let mut i = rows.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(row) = rows.get(i)
                && matches!(row.position, Position::Assignment) == assignments
            {
                self.work.push(Step::Visit(row.value));
            }
        }
    }

    fn enter(&mut self, list: &[Inner]) {
        let mut i = list.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&next) = list.get(i) {
                self.work.push(Step::Enter(next));
            }
        }
    }

    fn expression(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        n: Node,
        notices: &mut Reports,
    ) {
        let e = arena.expr(n);
        match e.term {
            Term::Read(_) => read(arena, scopes, facts, map, n, notices, &mut self.gains),
            Term::Grace(inner, ..) => {
                if edge(arena, scopes, facts, n).is_none() {
                    grace(arena, scopes, facts, map, n, self, notices);
                }
                self.work.push(Step::Visit(inner));
            }
            Term::Block(body) => self.work.push(Step::Enter(Inner { body, site: e.site })),
            Term::Call(f, args) => {
                self.work.push(Step::Visit(f));
                self.work.push(Step::Arguments(args, 0));
            }
            Term::Dot {
                receiver,
                fallback,
                arguments,
                ..
            } => {
                self.work.push(Step::Visit(fallback));
                // A call visits its spread receiver before its arguments.
                let call = facts.reference(n).lowered.is_some();
                if !call {
                    self.work.push(Step::Visit(receiver));
                    self.work.push(Step::MemberGrace(fallback));
                }
                if let Some(args) = arguments {
                    self.work.push(Step::Arguments(args, 0));
                }
                if call {
                    self.work.push(Step::Visit(receiver));
                }
            }
            Term::Empty
            | Term::Parameter(_)
            | Term::Hole
            | Term::Number(_)
            | Term::Text(..)
            | Term::Boolean(_) => {}
            Term::Select(..)
            | Term::Spread(..)
            | Term::List(_)
            | Term::Capture(_)
            | Term::Comparison(..)
            | Term::Binary(..)
            | Term::Unary(..) => self.work.push(Step::Children(n, 0)),
        }
    }

    fn step(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        v: Step,
        notices: &mut Reports,
    ) {
        match v {
            Step::Enter(at) => {
                if !scopes.before(at.body)
                    && !scopes.examined(at.body)
                    && reports_block(arena, scopes, at.body)
                    && self.seen.insert(0, at.body.0, ())
                {
                    notices.import(Phase::Detection, arena, at);
                    self.work.push(Step::Check(at.body));
                    self.enter(&scopes.opened(arena, at.body));
                }
            }
            Step::Check(id) => {
                targets(arena, scopes, facts, id, false, notices);
                if !facts.summary(id).undecided.is_empty() && scopes.level(id).fixed_list {
                    let site = match scopes.level(id).ingress {
                        Some(Ingress::Member(m)) => arena.property(m).site,
                        _ => None,
                    };
                    notices.error(
                        Phase::Detection,
                        site,
                        Reason::Detection(Issue::Circular(id)),
                    );
                }
                targets(arena, scopes, facts, id, true, notices);
                if matches!(
                    arena.body(id).kind,
                    Definition::Written | Definition::Branch
                ) && (self.decided
                    || scopes.level(id).region != 0
                    || !withheld(arena, scopes, facts, map, id))
                {
                    closed(arena, scopes, facts, map, id, notices, &mut self.gains);
                }
                self.nodes(scopes, id, true);
                self.nodes(scopes, id, false);
                self.enter(&declared(arena, id));
            }
            Step::MemberGrace(n) => grace(arena, scopes, facts, map, n, self, notices),
            Step::Visit(n) => {
                if self.seen.insert(1, n.0, ()) {
                    self.expression(arena, scopes, facts, map, n, notices);
                }
            }
            Step::Children(n, i) => {
                if let Some((next, _)) = walk::child(arena, arena.expr(n).term, i) {
                    self.work.push(Step::Children(n, i.saturating_add(1)));
                    self.work.push(Step::Visit(next));
                }
            }
            Step::Arguments(rows, i) => {
                if let Some(&next) = arena.bundle_items(rows).get(i) {
                    self.work.push(Step::Arguments(rows, i.saturating_add(1)));
                    self.work.push(Step::Visit(next));
                }
            }
        }
    }
}

impl Reports {
    fn detect(&mut self, arena: &Graph, n: Node, issue: Issue) {
        self.error(
            Phase::Detection,
            arena.expr(n).site,
            Reason::Detection(issue),
        );
    }

    pub(crate) fn detection(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        root: Option<Instance>,
        decided: bool,
    ) {
        let mut state = State {
            work: Pending::new(),
            seen: Index::new(),
            gains: structure::Gains::new(),
            decided,
        };
        if let Some(body) = root {
            state.work.push(Step::Enter(Inner { body, site: None }));
        }
        while let Some(&step) = state.work.pop() {
            state.step(arena, scopes, facts, map, step, self);
        }
    }
}
