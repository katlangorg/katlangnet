//! Structural [admission before every consumer][law]. The height memo
//! charges the entire remaining path at each repeated edge. An edge to
//! an active ancestor is a cycle. An edge to a completed subtree is not.
//! conformance: hunt-output-spread-zero-supply-call-spreads.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets

#![warn(clippy::arithmetic_side_effects)]

mod edges;
pub(crate) use edges::child;

use crate::graph::{
    Definition, Graph, Instance, Node, Parent, PatternKind, Patterns, Rows, Site, Term,
};
use crate::scope::Index;
use crate::walk::Pending;

pub const MAX_DEPTH: usize = 300;
pub const RAW_DEPTH: usize = 640;

/// The consumer of a tree. Only the gate around elaboration places a
/// refused import at the property that holds it.
#[derive(Clone, Copy)]
pub enum Profile {
    Loaded,
    Source,
    Evaluation,
}

#[derive(Clone, Copy)]
pub enum Rejection {
    Cycle(Option<Site>),
    Depth(usize, Option<Site>),
}

#[derive(Clone, Copy)]
pub(crate) enum Part {
    Body(Instance),
    Level(Parent),
    Expr(Node),
    Rows(Rows, bool),
    Head(Patterns),
    Patterns(Patterns),
}

fn spine(term: Term) -> bool {
    matches!(
        term,
        Term::Unary(..)
            | Term::Binary(..)
            | Term::Comparison(..)
            | Term::Select(..)
            | Term::List(_)
    )
}

/// Whether an expression has operands. The bundle of a group or a list
/// only holds its rows together. Without rows it is no operand.
fn composite(arena: &Graph, n: Node) -> bool {
    if let Term::Capture(rows) | Term::List(rows) = arena.expr(n).term {
        return !arena.bundle_items(rows).is_empty();
    }
    child(arena, Part::Expr(n), 0, false).is_some()
}

fn transition(arena: &Graph, from: Part, to: Part, profile: Profile) -> usize {
    if matches!(profile, Profile::Loaded | Profile::Source) {
        return 0;
    }
    let Part::Expr(n) = to else {
        return 0;
    };
    let term = arena.expr(n).term;
    if !composite(arena, n) {
        return 0;
    }
    let from_spine = match from {
        Part::Rows(_, flag) => flag,
        Part::Expr(x) => spine(arena.expr(x).term),
        Part::Body(_) | Part::Level(_) | Part::Head(_) | Part::Patterns(_) => false,
    };
    if from_spine && !spine(term) {
        return 7;
    }
    if let Part::Expr(x) = from
        && matches!(arena.expr(x).term, Term::Spread(..))
        && !matches!(term, Term::Spread(..))
    {
        return 8;
    }
    0
}

fn weight(term: Term, profile: Profile) -> usize {
    let iterative = matches!(profile, Profile::Evaluation);
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form costs one frame"
    )]
    match term {
        Term::Capture(_) | Term::Call(..) => 2,
        Term::Dot {
            arguments: Some(_), ..
        } => {
            if iterative {
                4
            } else {
                2
            }
        }
        Term::Dot { .. } if iterative => 3,
        Term::Spread(..) if iterative => 0,
        _ => 1,
    }
}

impl Part {
    pub(crate) fn key(self) -> (usize, usize) {
        match self {
            Self::Body(id) => (0, id.0),
            Self::Level(p) => (1, p.0),
            Self::Expr(n) => (2, n.0),
            Self::Rows(r, false) => (3, r.0),
            Self::Rows(r, true) => (4, r.0),
            Self::Head(h) => (5, h.0),
            Self::Patterns(p) => (6, p.0),
        }
    }

    fn location(self, arena: &Graph, nearest: Option<Site>) -> Option<Site> {
        if let Self::Expr(n) = self
            && let Some(s) = arena.expr(n).site
            && s.in_document()
        {
            return Some(s);
        }
        nearest
    }

    #[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
    fn cost(self, arena: &Graph, profile: Profile) -> usize {
        match self {
            Self::Body(_) | Self::Level(_) => 1,
            Self::Rows(..) => 0,
            Self::Expr(n) => weight(arena.expr(n).term, profile),
            Self::Patterns(p) => {
                if arena.items(p).is_empty() {
                    0
                } else {
                    1
                }
            }
            Self::Head(ps) => {
                if arena.items(ps).len() == 1
                    && let Some(p) = arena.items(ps).get(0)
                    && !matches!(p.kind, PatternKind::List(_) | PatternKind::Sequence(_))
                {
                    return 0;
                }
                1
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Path {
    prior: usize,
    nearest: Option<Site>,
}

#[derive(Clone, Copy)]
struct Frame {
    part: Part,
    path: Path,
    weight: usize,
    next: usize,
    slot: usize,
    longest: usize,
}

#[derive(Clone, Copy)]
enum Step {
    Visit(Part, Path),
    More(Frame),
    Return(Frame, usize),
}

struct Walk {
    work: Pending<Step>,
    slots: Index<usize>,
    heights: Vec<Option<usize>>,
    height: usize,
    limit: usize,
    profile: Profile,
    failure: Option<Rejection>,
}

impl Walk {
    fn exceeds(&self, prior: usize, height: usize) -> bool {
        height > self.limit.saturating_sub(prior) || prior > self.limit
    }

    /// Where a part that the walk meets again is refused. A bundle has no
    /// place of its own. Its first row that is open or too deep does.
    fn refused(&self, arena: &Graph, part: Part, path: Path) -> Rejection {
        let mut problem = None;
        if let Part::Rows(rows, _) = part {
            for &n in arena.bundle_items(rows) {
                if problem.is_none() {
                    let extra = transition(arena, part, Part::Expr(n), self.profile);
                    let prior = path.prior.saturating_add(extra);
                    problem = self.misfit(arena, Part::Expr(n), prior, path.nearest);
                }
            }
        } else {
            problem = self.misfit(arena, part, path.prior, path.nearest);
        }
        match problem {
            Some(found) => found,
            None => Rejection::Depth(self.limit, path.nearest),
        }
    }

    #[expect(
        clippy::question_mark,
        reason = "K2: propagation stays explicit for the extraction"
    )]
    fn misfit(
        &self,
        arena: &Graph,
        part: Part,
        prior: usize,
        around: Option<Site>,
    ) -> Option<Rejection> {
        let (tag, index) = part.key();
        let nearest = part.location(arena, around);
        let Some(&slot) = self.slots.get(tag, index) else {
            return None;
        };
        if let Some(&Some(height)) = self.heights.get(slot) {
            if self.exceeds(prior, height) {
                Some(Rejection::Depth(self.limit, nearest))
            } else {
                None
            }
        } else {
            Some(Rejection::Cycle(nearest))
        }
    }

    fn enter(&mut self, arena: &Graph, part: Part, path: Path) {
        let (tag, index) = part.key();
        let nearest = part.location(arena, path.nearest);
        if let Some(&slot) = self.slots.get(tag, index) {
            if let Some(&Some(height)) = self.heights.get(slot) {
                if self.exceeds(path.prior, height) {
                    self.failure = Some(self.refused(arena, part, path));
                }
                self.height = height;
            } else {
                self.failure = Some(self.refused(arena, part, path));
            }
            return;
        }
        let weight = part.cost(arena, self.profile);
        let prior = path.prior.saturating_add(weight);
        if prior > self.limit {
            self.failure = Some(Rejection::Depth(self.limit, nearest));
            return;
        }
        let slot = self.heights.len();
        self.heights.push(None);
        self.slots.insert(tag, index, slot);
        self.work.push(Step::More(Frame {
            part,
            path: Path { prior, nearest },
            weight,
            next: 0,
            slot,
            longest: 0,
        }));
    }

    fn next(&mut self, arena: &Graph, mut frame: Frame) {
        if let Some(edge) = child(arena, frame.part, frame.next, false) {
            frame.next = frame.next.saturating_add(1);
            let extra = transition(arena, frame.part, edge.part, self.profile);
            let mut path = frame.path;
            path.prior = path.prior.saturating_add(extra);
            if let Some(s) = edge.site
                && matches!(self.profile, Profile::Source)
                && s.in_document()
            {
                path.nearest = Some(s);
            }
            self.work.push(Step::Return(frame, extra));
            self.work.push(Step::Visit(edge.part, path));
        } else {
            self.height = frame.weight.saturating_add(frame.longest);
            if let Some(cached) = self.heights.get_mut(frame.slot) {
                *cached = Some(self.height);
            }
        }
    }
}

pub(crate) fn check(
    arena: &Graph,
    root: Part,
    limit: usize,
    profile: Profile,
) -> Result<usize, Rejection> {
    let mut walk = Walk {
        work: Pending::new(),
        slots: Index::new(),
        heights: Vec::new(),
        height: 0,
        limit,
        profile,
        failure: None,
    };
    walk.work.push(Step::Visit(
        root,
        Path {
            prior: 0,
            nearest: None,
        },
    ));
    while let Some(&task) = walk.work.pop() {
        match task {
            Step::Visit(part, path) => walk.enter(arena, part, path),
            Step::More(frame) => walk.next(arena, frame),
            Step::Return(mut frame, extra) => {
                let height = walk.height.saturating_add(extra);
                if frame.longest < height {
                    frame.longest = height;
                }
                walk.work.push(Step::More(frame));
            }
        }
        if let Some(problem) = walk.failure {
            return Err(problem);
        }
    }
    Ok(walk.height)
}

/// A gate names its own limit. What has no place in the document stands
/// at the import around it.
fn placed(refusal: Rejection, limit: usize, import: Option<Site>) -> Rejection {
    match refusal {
        Rejection::Cycle(None) => Rejection::Cycle(import),
        Rejection::Cycle(Some(site)) => Rejection::Cycle(Some(site)),
        Rejection::Depth(_, None) => Rejection::Depth(limit, import),
        Rejection::Depth(_, Some(site)) => Rejection::Depth(limit, Some(site)),
    }
}

/// The gates of a loaded clause. The syntax around it holds `level`
/// levels already. The import is that of the module that writes it.
pub(crate) fn clause(
    arena: &Graph,
    body: Instance,
    level: usize,
    import: Option<Site>,
) -> Option<Rejection> {
    let part = Part::Body(body);
    let raw = RAW_DEPTH.saturating_sub(level);
    if let Err(refusal) = check(arena, part, raw, Profile::Loaded) {
        return Some(placed(refusal, RAW_DEPTH, import));
    }
    let rest = MAX_DEPTH.saturating_sub(level);
    if let Err(refusal) = check(arena, part, rest, Profile::Loaded) {
        return Some(placed(refusal, MAX_DEPTH, import));
    }
    None
}

/// The evaluator gate of a loaded clause body, which has joined a program
/// that was admitted without it. The deepest path to the body leaves the
/// body what it does not use itself.
pub(crate) fn joined(
    arena: &Graph,
    program: Part,
    body: Instance,
    import: Option<Site>,
) -> Option<Rejection> {
    let part = Part::Body(body);
    if let Ok(whole) = check(arena, program, usize::MAX, Profile::Evaluation)
        && let Ok(own) = check(arena, part, usize::MAX, Profile::Evaluation)
        && let Err(refusal) = check(
            arena,
            part,
            MAX_DEPTH.saturating_sub(whole.saturating_sub(own)),
            Profile::Evaluation,
        )
    {
        return Some(placed(refusal, MAX_DEPTH, import));
    }
    None
}

pub(crate) fn source(arena: &Graph, root: Option<Instance>, composed: bool) -> Option<Rejection> {
    if let Some(id) = root {
        if composed && let Err(failure) = check(arena, Part::Body(id), RAW_DEPTH, Profile::Loaded) {
            return Some(failure);
        }
        if let Err(failure) = check(arena, Part::Body(id), MAX_DEPTH, Profile::Source) {
            return Some(failure);
        }
    }
    None
}
