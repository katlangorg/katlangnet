//! Determine [written directive positions][rule] from the actual
//! lowered syntax. The directive is opaque, including on refusal.
//! A branch inherits a pending outer region until that region is entered.
//!
//! [rule]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use super::{Definition, Graph, Instance, Name, Node, Pending, Rows, Term, directive};
use crate::graph::{Member, Site};
use crate::walk::{Position, child};

#[derive(Clone, Copy)]
pub(super) enum Form {
    Static(Name),
    Recovered,
    Runtime,
    Arity,
    NotLiteral,
}

/// The outermost clause around a directive. It waits as a whole.
#[derive(Clone, Copy)]
pub(super) struct Waiting {
    pub body: Instance,
    pub level: usize,
}

/// A root body stands at level one of its source. Each body, row and
/// operand stands one level below the syntax that holds it.
#[derive(Clone, Copy)]
pub(super) struct Load {
    pub node: Node,
    pub site: Option<Site>,
    pub holder: Option<Member>,
    pub branch: Option<Waiting>,
    pub form: Form,
    pub level: usize,
}

#[derive(Clone, Copy)]
struct Context {
    allowed: bool,
    holder: Option<Member>,
    branch: Option<Waiting>,
    level: usize,
}

impl Context {
    fn below(self) -> Self {
        Self {
            level: self.level.saturating_add(1),
            ..self
        }
    }

    fn with(self, allowed: bool) -> Self {
        Self {
            allowed,
            holder: None,
            ..self.below()
        }
    }

    fn nested(self, term: Term, position: Position) -> Self {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "a directive stands in data or at the head of a path"
        )]
        let inherited = match term {
            Term::Capture(_) | Term::List(_) | Term::Spread(..) | Term::Grace(..) => true,
            Term::Dot {
                arguments: None, ..
            } => matches!(position, Position::Receiver),
            _ => false,
        };
        self.with(inherited && self.allowed)
    }
}

#[derive(Clone, Copy)]
enum Task {
    Body(Instance, Context),
    Row(Node, Context),
    Children(Node, Context, usize),
}

struct Scan {
    work: Pending<Task>,
    directive: Name,
    sites: Vec<Load>,
}

fn form(arena: &Graph, args: Rows, allowed: bool) -> Form {
    if !allowed {
        return Form::Runtime;
    }
    let Some(arg) = arena.only(args) else {
        return Form::Arity;
    };
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "the argument of a directive is a literal"
    )]
    match arena.expr(arg).term {
        Term::Text(_, true) => Form::Recovered,
        Term::Text(url, false) => Form::Static(url),
        _ => Form::NotLiteral,
    }
}

pub(crate) fn holder(arena: &Graph, m: Member, name: Name) -> bool {
    holding(arena, arena.property(m).body, name)
}

/// A body that writes one `load` directive and nothing else. A module
/// takes its place.
pub(crate) fn holding(arena: &Graph, id: Instance, name: Name) -> bool {
    let b = arena.body(id);
    matches!(b.kind, Definition::Inferred)
        && b.assignment.is_none()
        && arena.items(b.parameters).is_empty()
        && arena.bundle_items(b.opens).is_empty()
        && b.properties.is_empty()
        && matches!(arena.only(b.output),Some(n) if directive(arena,name,n).is_some())
}

impl Scan {
    fn rows(&mut self, arena: &Graph, list: Rows, context: Context) {
        let rows = arena.bundle_items(list);
        let mut i = rows.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&n) = rows.get(i) {
                self.work.push(Task::Row(n, context));
            }
        }
    }

    fn clauses(&mut self, arena: &Graph, id: Instance, context: Context) {
        let arms = &arena.body(id).arms;
        let mut i = arms.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(arm) = arms.get(i) {
                let mut inside = context.with(true);
                if inside.branch.is_none() {
                    inside.branch = Some(Waiting {
                        body: arm.body,
                        level: inside.level,
                    });
                }
                self.work.push(Task::Body(arm.body, inside));
            }
        }
    }

    fn properties(&mut self, arena: &Graph, id: Instance, context: Context) {
        let list = &arena.body(id).properties;
        let mut i = list.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&m) = list.get(i) {
                let mut inside = context.with(true);
                if holder(arena, m, self.directive) {
                    inside.holder = Some(m);
                }
                self.work.push(Task::Body(arena.property(m).body, inside));
            }
        }
    }

    fn body(&mut self, arena: &Graph, id: Instance, context: Context) {
        let b = arena.body(id);
        if matches!(b.kind, Definition::Family) {
            self.clauses(arena, id, context);
        } else {
            self.rows(arena, b.output, context.below());
            self.properties(arena, id, context);
        }
        self.rows(arena, b.opens, context.with(true));
    }

    fn row(&mut self, arena: &Graph, n: Node, context: Context) {
        let e = arena.expr(n);
        if let Some(args) = directive(arena, self.directive, n) {
            self.sites.push(Load {
                node: n,
                site: e.site,
                holder: context.holder,
                branch: context.branch,
                form: form(arena, args, context.allowed),
                level: context.level,
            });
        } else if let Term::Block(id) = e.term {
            self.work
                .push(Task::Body(id, context.with(context.allowed)));
        } else {
            self.work.push(Task::Children(n, context, 0));
        }
    }

    fn step(&mut self, arena: &Graph, task: Task) {
        match task {
            Task::Body(id, c) => self.body(arena, id, c),
            Task::Row(n, c) => self.row(arena, n, c),
            Task::Children(n, c, i) => {
                let term = arena.expr(n).term;
                if let Some((next, position)) = child(arena, term, i) {
                    self.work.push(Task::Children(n, c, i.saturating_add(1)));
                    if !matches!(position, Position::Fallback) {
                        self.work.push(Task::Row(next, c.nested(term, position)));
                    }
                }
            }
        }
    }
}

/// Where a scan starts. A selected clause permits a directive in its rows.
#[derive(Clone, Copy)]
pub(super) struct Start {
    pub body: Instance,
    pub selected: bool,
    pub level: usize,
}

/// Before any splices the syntax is a tree of occurrences. A shared
/// module root gets one scan, on the cache miss that parses its text.
pub(super) fn sites(arena: &Graph, name: Name, start: Start) -> Vec<Load> {
    let mut scan = Scan {
        work: Pending::new(),
        directive: name,
        sites: Vec::new(),
    };
    scan.work.push(Task::Body(
        start.body,
        Context {
            allowed: start.selected,
            branch: None,
            holder: None,
            level: start.level,
        },
    ));
    while let Some(&task) = scan.work.pop() {
        scan.step(arena, task);
    }
    scan.sites
}
