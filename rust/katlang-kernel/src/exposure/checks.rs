//! The first statically impossible check in each written path, after
//! exposure has settled. The expression walk deliberately ignores lexical
//! fallbacks. An open follows a transparent alias at the consulting site.
//! A clause that waits for a module is judged by its own text alone, and
//! only where none of its modules can change the verdict.

use super::clause::{self, Reads};
use super::crossing::{Crossings, View, denoted, head};
use super::paths::selection;
use super::{
    Definition, Exposure, Facts, Graph, Index, Instance, Member, Meter, Name, Node, Pending,
    References, Requirement, Resolution, Route, Rows, Scopes, Selection, Term,
};
use crate::graph::Deconstruction;
use crate::walk::child;

#[derive(Clone, Copy)]
pub struct Denied {
    pub read: Node,
    pub receiver: Node,
    pub name: Name,
    /// A branch-only name has no accessible declaration.
    pub declaration: Option<Member>,
    pub requirement: Option<Requirement>,
    pub opening: bool,
}

fn branch_only(read: Node, receiver: Node, name: Name) -> Denied {
    Denied {
        read,
        receiver,
        name,
        declaration: None,
        requirement: None,
        opening: false,
    }
}

fn given(facts: &Facts, level: Instance, found: &mut Index<Node>) {
    for &p in facts.summary(level).providers.iter() {
        found.insert(level.0, p.key.0, p.written);
    }
}

/// The first written target that gives a level each of its providers. A
/// selected clause also reads the names that the levels around it open.
fn targets(scopes: &Scopes, facts: &Facts) -> Index<Node> {
    let mut found = Index::new();
    for &level in scopes.order.iter() {
        given(facts, level, &mut found);
    }
    let mut at = None;
    if let Some(first) = scopes.first() {
        at = scopes.level(first).parent;
    }
    while let Some(outer) = at {
        given(facts, outer, &mut found);
        at = scopes.level(outer).parent;
    }
    found
}

/// The edges of a path. The one next to its head is on top.
fn edges(arena: &Graph, outer: Node, receiver: Node) -> Pending<Node> {
    let mut found = Pending::new();
    found.push(outer);
    let mut cursor = receiver;
    while let Term::Dot {
        receiver: next,
        arguments: None,
        ..
    } = arena.expr(cursor).term
    {
        found.push(cursor);
        cursor = next;
    }
    found
}

impl Exposure {
    #[expect(clippy::manual_find, reason = "K5: avoid closures in the kernel")]
    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn impossible(&self, site: Instance, m: Member) -> Option<Requirement> {
        let Some(list) = self.members.get(m.0) else {
            return None;
        };
        for &r in list.iter() {
            if !self.reachable(site, r.owner) {
                return Some(r);
            }
        }
        None
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn denial(
        &self,
        arena: &Graph,
        site: Instance,
        m: Member,
        read: Node,
        receiver: Node,
        opening: bool,
    ) -> Option<Denied> {
        if let Some(r) = self.impossible(site, m) {
            Some(Denied {
                read,
                receiver,
                name: arena.property(m).name,
                declaration: Some(m),
                requirement: Some(r),
                opening,
            })
        } else {
            None
        }
    }

    // A module of the clause can supply the name before an open does.
    fn provided(
        &self,
        arena: &Graph,
        around: References<'_>,
        targets: &Index<Node>,
        site: Instance,
        n: Node,
    ) -> Option<Denied> {
        if around.scopes.level(site).region == 0
            && let Resolution::Opened(level, m) = selection(around.facts, around.map, n)
            && let Some(&receiver) = targets.get(level.0, arena.property(m).owner.0)
        {
            return self.denial(arena, site, m, n, receiver, false);
        }
        None
    }

    fn steps(
        &self,
        arena: &Graph,
        around: References<'_>,
        site: Instance,
        edges: &mut Pending<Node>,
    ) -> Option<Denied> {
        while let Some(&read) = edges.pop() {
            let Term::Dot {
                receiver, member, ..
            } = arena.expr(read).term
            else {
                return None;
            };
            match around.map.at(read).route {
                Route::Declared(m) => {
                    if let Some(issue) = self.denial(arena, site, m, read, receiver, false) {
                        return Some(issue);
                    }
                }
                Route::BranchOnly(_) => return Some(branch_only(read, receiver, member)),
                Route::Pending | Route::Failure | Route::Intrinsic(..) | Route::Extension(_) => {
                    return None;
                }
            }
        }
        None
    }
}

#[derive(Clone, Copy)]
enum Task {
    Body(Instance),
    Expression(Instance, Node),
    Children(Instance, Node, usize),
    Opening(Instance, Node),
}

struct Walk {
    work: Pending<Task>,
    bodies: Index<()>,
    nodes: Index<()>,
    bundles: Index<()>,
    targets: Index<Node>,
    denied: Vec<Denied>,
    paths: Crossings,
}

impl Walk {
    fn rows(&mut self, arena: &Graph, site: Instance, rows: Rows) {
        if !self.bundles.insert(site.0, rows.0, ()) {
            return;
        }
        let items = arena.bundle_items(rows);
        if !self.paths.clock.spend(items.len()) {
            return;
        }
        let mut i = items.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = items.get(i) {
                self.work.push(Task::Expression(site, n));
            }
        }
    }

    fn contents(&mut self, arena: &Graph, id: Instance) {
        let a = arena.body(id);
        if let Definition::Alias { target, .. } = a.kind {
            self.work.push(Task::Expression(id, target));
        } else if matches!(a.kind, Definition::Family) {
            if !self.paths.clock.spend(a.arms.len()) {
                return;
            }
            let mut i = a.arms.len();
            while i > 0 {
                i = i.saturating_sub(1);
                if let Some(arm) = a.arms.get(i) {
                    self.work.push(Task::Body(arm.body));
                }
            }
        } else {
            self.rows(arena, id, a.output);
        }
    }

    /// The right side of a deconstruction is rows of the body that
    /// declares its targets, so it is judged there.
    fn declaration(&mut self, arena: &Graph, owner: Instance, id: Instance) {
        let body = arena.body(id);
        if matches!(body.assignment, Some(Deconstruction::Holder(_))) {
            self.rows(arena, owner, body.output);
        } else {
            self.work.push(Task::Body(id));
        }
    }

    fn enter(&mut self, arena: &Graph, scopes: &Scopes, id: Instance) {
        if scopes.before(id) || !self.bodies.insert(id.0, 0, ()) {
            return;
        }
        self.contents(arena, id);
        let body = arena.body(id);
        let opens = arena.bundle_items(body.opens);
        if !self.paths.clock.spend(body.properties.len()) || !self.paths.clock.spend(opens.len()) {
            return;
        }
        let mut j = body.properties.len();
        while j > 0 {
            j = j.saturating_sub(1);
            if let Some(&m) = body.properties.get(j) {
                self.declaration(arena, id, arena.property(m).body);
            }
        }
        let mut i = opens.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = opens.get(i)
                && let Term::Block(b) = arena.expr(head(arena, n)).term
            {
                self.work.push(Task::Body(b));
            }
        }
        i = opens.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = opens.get(i) {
                self.work.push(Task::Opening(id, n));
            }
        }
    }

    fn note(&mut self, issue: Option<Denied>) {
        if let Some(d) = issue {
            self.denied.push(d);
        }
    }

    // One step of a path in a waiting clause. The value it leads to is
    // None at the end of the path, and where the text does not fix it.
    fn stride(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        site: Instance,
        from: Instance,
        edges: &mut Pending<Node>,
    ) -> (Option<Instance>, Option<Denied>) {
        let Some(&read) = edges.pop() else {
            return (None, None);
        };
        let Term::Dot {
            receiver, member, ..
        } = arena.expr(read).term
        else {
            return (None, None);
        };
        let Some(owner) = self.paths.place(arena, around, access, from, View::Fixed) else {
            return (None, None);
        };
        let Some(m) = around.scopes.member(owner, member) else {
            if around.facts.branch_member(owner, member) {
                return (None, Some(branch_only(read, receiver, member)));
            }
            return (None, None);
        };
        if !self.paths.usable(arena, around, m, View::Fixed) {
            return (None, None);
        }
        let issue = access.denial(arena, site, m, read, receiver, false);
        if issue.is_some() {
            return (None, issue);
        }
        (Some(arena.property(m).body), None)
    }

    fn waiting(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        site: Instance,
        start: Node,
        edges: &mut Pending<Node>,
    ) {
        let mut at = denoted(arena, around, start);
        let mut issue = None;
        while let Some(from) = at {
            let (next, found) = self.stride(arena, around, access, site, from, edges);
            at = next;
            issue = found;
        }
        self.note(issue);
    }

    fn dotted(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        site: Instance,
        outer: Node,
        receiver: Node,
    ) {
        let start = head(arena, receiver);
        if !matches!(arena.expr(start).term, Term::Block(_) | Term::Read(_)) {
            self.work.push(Task::Expression(site, receiver));
            return;
        }
        let mut path = edges(arena, outer, receiver);
        if around.scopes.level(site).region != 0 {
            self.waiting(arena, around, access, site, start, &mut path);
        } else if let Some(d) = access.provided(arena, around, &self.targets, site, start) {
            self.denied.push(d);
        } else {
            self.note(access.steps(arena, around, site, &mut path));
        }
        if matches!(arena.expr(start).term, Term::Block(_)) {
            self.work.push(Task::Expression(site, start));
        }
    }

    fn visit(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        site: Instance,
        n: Node,
    ) {
        if !self.nodes.insert(site.0, n.0, ()) {
            return;
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form reads its operands"
        )]
        match arena.expr(n).term {
            Term::Read(_) => {
                let issue = access.provided(arena, around, &self.targets, site, n);
                self.note(issue);
            }
            Term::Block(id) => self.work.push(Task::Body(id)),
            Term::Dot {
                receiver,
                arguments,
                ..
            } => {
                if let Some(args) = arguments {
                    self.rows(arena, site, args);
                }
                self.dotted(arena, around, access, site, n, receiver);
            }
            Term::Call(f, args) => {
                self.rows(arena, site, args);
                self.work.push(Task::Expression(site, f));
            }
            _ => self.work.push(Task::Children(site, n, 0)),
        }
    }

    fn refused(
        &self,
        arena: &Graph,
        access: &Exposure,
        site: Instance,
        n: Node,
        path: usize,
    ) -> Option<Denied> {
        let mut i = 0usize;
        while let Some(c) = self.paths.check(path, i) {
            if let Some(d) = access.denial(arena, site, c.member, n, c.receiver, true) {
                return Some(d);
            }
            i = i.saturating_add(1);
        }
        None
    }

    fn step(&mut self, arena: &Graph, around: References<'_>, access: &Exposure, task: Task) {
        match task {
            Task::Body(id) => self.enter(arena, around.scopes, id),
            Task::Expression(site, n) => self.visit(arena, around, access, site, n),
            Task::Opening(site, n) => {
                let view = if around.scopes.level(site).region == 0 {
                    View::Settled
                } else {
                    View::Fixed
                };
                let path = self.paths.follow(arena, around, access, n, view, true);
                self.note(self.refused(arena, access, site, n, path));
            }
            Task::Children(site, n, i) => {
                if let Some((next, _)) = child(arena, arena.expr(n).term, i) {
                    self.work.push(Task::Children(site, n, i.saturating_add(1)));
                    self.work.push(Task::Expression(site, next));
                }
            }
        }
    }
}

impl Exposure {
    /// The first check of each path that can never pass, in source order.
    pub(crate) fn check(
        &self,
        arena: &Graph,
        around: References<'_>,
        choices: &Selection,
        root: Instance,
        mut clock: Meter,
    ) -> (Vec<Denied>, Meter) {
        let reads = if around.scopes.regions.is_empty() {
            Reads::none()
        } else {
            clause::read(arena, around, self, choices, &mut clock)
        };
        let limit = self.levels.height(around.scopes).saturating_add(1);
        let mut cursor = Walk {
            work: Pending::new(),
            bodies: Index::new(),
            nodes: Index::new(),
            bundles: Index::new(),
            targets: targets(around.scopes, around.facts),
            denied: Vec::new(),
            paths: Crossings::new(reads, limit, clock),
        };
        cursor.work.push(Task::Body(root));
        while let Some(&task) = cursor.work.pop() {
            if !cursor.paths.clock.spend(1) {
                break;
            }
            cursor.step(arena, around, self, task);
        }
        (cursor.denied, cursor.paths.clock)
    }
}
