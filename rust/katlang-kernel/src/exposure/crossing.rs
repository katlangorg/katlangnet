//! What a path charges for the transparent references on it. The
//! evaluator follows a reference from the reference's own scope, and makes
//! every check at the level that writes the open. The checks of one
//! reference are the same wherever it is opened. One summary of them
//! serves every open, so `K` opens over a chain of `L` references cost
//! [no more than both together][law].
//! conformance: open-reference-checked-where-it-is-opened.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee

use super::clause::Reads;
use super::paths::selection;
use super::{
    Definition, Exposure, Graph, Index, Instance, Member, Meter, Node, Pending, References,
    Resolution, Term,
};
use crate::structure::Namespace;

/// The text that a path may use.
#[derive(Clone, Copy)]
pub(super) enum View {
    /// The structures of the finished program.
    Settled,
    /// What a clause writes before its modules are known. A path ends
    /// where one of them can supply what it leads to.
    Written,
    /// As written. A member of the clause must also keep what it requires.
    Fixed,
}

fn tag(view: View) -> usize {
    match view {
        View::Settled => 0,
        View::Written => 1,
        View::Fixed => 2,
    }
}

/// A member that a path selects, and the receiver that it is written on.
#[derive(Clone, Copy)]
pub(super) struct Selected {
    pub(super) member: Member,
    pub(super) receiver: Node,
}

struct Path {
    view: View,
    /// An open selects public members. A reference selects any.
    public: bool,
    /// The steps still to take. The next one is on top.
    steps: Pending<Node>,
    /// The value that the path has reached, and at its end the structure
    /// of that value. None once it leads nowhere known.
    at: Option<Instance>,
    checks: Vec<Selected>,
    finished: bool,
}

pub(super) struct Crossings {
    pub(super) clock: Meter,
    pub(super) reads: Reads,
    /// No place passes this many checks that each add an owner.
    limit: usize,
    paths: Vec<Path>,
    /// The path of each reference, in each view.
    known: Index<usize>,
    owners: Index<()>,
}

/// The head of a written path.
pub(super) fn head(arena: &Graph, n: Node) -> Node {
    let mut at = n;
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = arena.expr(at).term
    {
        at = receiver;
    }
    at
}

/// The value that the head of a path denotes. Only the owner walk finds
/// it. An open supplies no head of an open target or of a crossed path.
pub(super) fn denoted(arena: &Graph, around: References<'_>, head: Node) -> Option<Instance> {
    if let Term::Block(id) = arena.expr(head).term {
        return Some(id);
    }
    if matches!(arena.expr(head).term, Term::Read(_))
        && let Resolution::Direct(m) = selection(around.facts, around.map, head)
    {
        return Some(arena.property(m).body);
    }
    None
}

fn referred(arena: &Graph, id: Instance) -> Option<Node> {
    if let Definition::Alias {
        reference: true,
        target,
        ..
    } = arena.body(id).kind
    {
        return Some(target);
    }
    None
}

impl Crossings {
    pub(super) fn new(reads: Reads, limit: usize, clock: Meter) -> Self {
        Self {
            clock,
            reads,
            limit,
            paths: Vec::new(),
            known: Index::new(),
            owners: Index::new(),
        }
    }

    fn path(&self, i: usize) -> &Path {
        let Some(p) = self.paths.get(i) else {
            unreachable!("invariant: allocated path")
        };
        p
    }

    fn edit(&mut self, i: usize) -> &mut Path {
        let Some(p) = self.paths.get_mut(i) else {
            unreachable!("invariant: allocated path")
        };
        p
    }

    /// None if the path leads nowhere, or comes back to where it began.
    pub(super) fn end(&self, i: usize) -> Option<Instance> {
        let p = self.path(i);
        if p.finished { p.at } else { None }
    }

    pub(super) fn check(&self, i: usize, k: usize) -> Option<Selected> {
        if let Some(&c) = self.path(i).checks.get(k) {
            return Some(c);
        }
        None
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    fn begun(&self, id: Instance, view: View) -> Option<usize> {
        match self.known.get(id.0, tag(view)) {
            Some(&i) => Some(i),
            None => None,
        }
    }

    fn begin(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        n: Node,
        view: View,
        public: bool,
    ) -> usize {
        let mut steps = Pending::new();
        let mut cursor = n;
        while let Term::Dot {
            receiver,
            arguments: None,
            ..
        } = arena.expr(cursor).term
        {
            steps.push(cursor);
            cursor = receiver;
        }
        let at = denoted(arena, around, cursor);
        let i = self.paths.len();
        self.paths.push(Path {
            view,
            public,
            steps,
            at,
            checks: Vec::new(),
            finished: at.is_none(),
        });
        i
    }

    // A check whose owners were all met before it cannot be the first to
    // fail. After as many new owners as any place has levels, one fails.
    fn record(&mut self, access: &Exposure, i: usize, c: Selected) {
        if self.path(i).checks.len() >= self.limit {
            return;
        }
        let mut fresh = false;
        if let Some(list) = access.members.get(c.member.0)
            && self.clock.spend(list.len())
        {
            for r in list.iter() {
                if self.owners.insert(i, r.owner.0, ()) {
                    fresh = true;
                }
            }
        }
        if fresh {
            self.edit(i).checks.push(c);
        }
    }

    fn cross(&mut self, access: &Exposure, i: usize, from: usize) {
        if !self.path(from).finished {
            return;
        }
        let mut k = 0usize;
        while let Some(c) = self.check(from, k) {
            if !self.clock.spend(1) {
                return;
            }
            self.record(access, i, c);
            k = k.saturating_add(1);
        }
    }

    /// The structure of a value whose references have been followed.
    fn structure(
        &self,
        arena: &Graph,
        around: References<'_>,
        id: Instance,
        view: View,
    ) -> Option<Instance> {
        if !matches!(view, View::Settled) {
            if let Some(i) = self.begun(id, view) {
                return self.end(i);
            }
            let directive = arena.property(around.facts.prelude.directive).name;
            if crate::modules::holding(arena, id, directive) {
                return None;
            }
            if around.scopes.level(id).region != 0 {
                return if around.facts.unresolved(arena, id) {
                    None
                } else {
                    Some(id)
                };
            }
        }
        if let Namespace::Known(found) = around.facts.summary(id).surface {
            return Some(found);
        }
        None
    }

    fn select(
        &self,
        arena: &Graph,
        around: References<'_>,
        i: usize,
        owner: Instance,
        step: Node,
    ) -> Option<Selected> {
        let Term::Dot {
            receiver, member, ..
        } = arena.expr(step).term
        else {
            return None;
        };
        let found = if self.path(i).public {
            around
                .facts
                .public_member(arena, around.scopes, owner, member)
        } else {
            around.scopes.member(owner, member)
        };
        if let Some(m) = found
            && self.usable(arena, around, m, self.path(i).view)
        {
            return Some(Selected {
                member: m,
                receiver,
            });
        }
        None
    }

    /// Whether a view may go through a member that it has found.
    pub(super) fn usable(
        &self,
        arena: &Graph,
        around: References<'_>,
        m: Member,
        view: View,
    ) -> bool {
        let p = arena.property(m);
        match view {
            View::Settled | View::Written => true,
            View::Fixed => around.scopes.level(p.owner).region == 0 || self.reads.fixed(p.body),
        }
    }

    /// Whether the path goes on after the value that it has reached.
    fn advance(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        i: usize,
        id: Instance,
    ) -> bool {
        let view = self.path(i).view;
        if let Some(from) = self.begun(id, view) {
            self.cross(access, i, from);
        }
        let mut end = self.structure(arena, around, id, view);
        if let Some(&step) = self.edit(i).steps.pop() {
            if let Some(owner) = end
                && let Some(c) = self.select(arena, around, i, owner, step)
            {
                self.record(access, i, c);
                self.edit(i).at = Some(arena.property(c.member).body);
                return true;
            }
            end = None;
        }
        let p = self.edit(i);
        p.at = end;
        p.finished = true;
        false
    }

    /// Finish a path. Each reference on it is finished first, once.
    fn run(&mut self, arena: &Graph, around: References<'_>, access: &Exposure, first: usize) {
        let mut work = Pending::new();
        work.push(first);
        while let Some(&i) = work.pop() {
            if !self.clock.spend(1) {
                return;
            }
            let view = self.path(i).view;
            if let Some(id) = self.path(i).at
                && !self.path(i).finished
            {
                if let Some(target) = referred(arena, id)
                    && self.begun(id, view).is_none()
                {
                    let next = self.begin(arena, around, target, view, false);
                    self.known.insert(id.0, tag(view), next);
                    work.push(i);
                    work.push(next);
                } else if self.advance(arena, around, access, i, id) {
                    work.push(i);
                }
            }
        }
    }

    pub(super) fn follow(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        n: Node,
        view: View,
        public: bool,
    ) -> usize {
        let i = self.begin(arena, around, n, view, public);
        self.run(arena, around, access, i);
        i
    }

    /// The structure that a value gives to a path through it.
    pub(super) fn place(
        &mut self,
        arena: &Graph,
        around: References<'_>,
        access: &Exposure,
        id: Instance,
        view: View,
    ) -> Option<Instance> {
        if let Some(target) = referred(arena, id)
            && self.begun(id, view).is_none()
        {
            let i = self.begin(arena, around, target, view, false);
            self.known.insert(id.0, tag(view), i);
            self.run(arena, around, access, i);
        }
        self.structure(arena, around, id, view)
    }
}
