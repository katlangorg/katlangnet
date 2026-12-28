//! Depth-first acquisition of supplied module outcomes. Only a
//! successful unit enters the cache. Its immutable source charge is
//! the union of the canonical units reached by successful splices.

mod cache;
use super::discover::{Form, Load, Start, Waiting, sites};
use super::source::{Inputs, Issue, Limits, Modules, PendingBody, Response, Source, Splice};
use super::{Graph, Instance, Name, Pending, Phase, Prelude, Reason, Reports, Term};
use crate::graph::{Site, Unit};
use crate::preflight::RAW_DEPTH;
use crate::reader::REFERENCE;
use crate::scope::Index;
use crate::{Profile, lower, parse};

#[derive(Clone, Copy)]
struct Target {
    url: Name,
    index: usize,
}

#[derive(Clone, Copy)]
struct Context {
    owner: Unit,
    depth: usize,
    base: usize,
}

#[derive(Clone, Copy)]
struct Request {
    target: Target,
    literal: Load,
    context: Context,
    site: Option<Site>,
}

impl Request {
    /// The C# loader reads a module inside the walks of its importers.
    /// Their levels stay active, and so do four frames per module.
    fn held(self) -> usize {
        self.context
            .base
            .saturating_add(self.literal.level)
            .saturating_add(4)
    }
}

/// What a module may use of the parser's budget and of the raw depth.
#[derive(Clone, Copy)]
struct Room {
    profile: Profile,
    height: usize,
}

impl Room {
    /// Every three held levels cost two parser units. At least eight
    /// units must remain, which leaves 76 levels or more. The native
    /// parser and loader keep no frames, so each module starts afresh.
    fn under(profile: Profile, held: usize) -> Option<Self> {
        if matches!(profile, Profile::Native) {
            return Some(Self {
                profile,
                height: RAW_DEPTH,
            });
        }
        let used = held.saturating_add(held).saturating_add(2) / 3;
        if used > REFERENCE.saturating_sub(8) {
            return None;
        }
        Some(Self {
            profile: Profile::Nested(used),
            height: RAW_DEPTH.saturating_sub(held),
        })
    }
}

#[derive(Clone, Copy)]
enum Step {
    Visit(Context, Load),
    Complete(Request, Unit, usize),
}

struct Loader {
    directive: Name,
    capacity: usize,
    profile: Profile,
    limits: Limits,
    targets: Index<Target>,
    active: Vec<bool>,
    cached: Vec<Option<Unit>>,
    work: Pending<Step>,
    state: Modules,
    joining: Unit,
}

impl Loader {
    fn new(arena: &mut Graph, settings: Settings, inputs: &Inputs) -> Self {
        let mut targets = Index::new();
        let mut active = Vec::new();
        let mut cached = Vec::new();
        for (index, r) in inputs.resources.iter().enumerate() {
            let url = arena.names.intern(&r.canonical);
            let mut target = Target { url, index };
            if let Some(&known) = targets.get(url.0, 0) {
                target = known;
            }
            targets.insert(url.0, 0, target);
            for alias in r.aliases.iter() {
                let key = arena.names.intern(alias);
                targets.insert(key.0, 0, target);
            }
            active.push(false);
            cached.push(None);
        }
        Self {
            directive: settings.directive,
            capacity: settings.capacity,
            profile: settings.profile,
            limits: inputs.limits.bounded(),
            targets,
            active,
            cached,
            work: Pending::new(),
            state: Modules::new(settings.length, true, settings.blocked),
            joining: Unit(0),
        }
    }

    fn discover(&mut self, arena: &Graph, start: Start, context: Context) {
        let loads = sites(arena, self.directive, start);
        let mut i = loads.len();
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(&load) = loads.get(i) {
                self.work.push(Step::Visit(context, load));
            }
        }
    }

    fn refuse(&mut self, notices: &mut Reports, site: Option<Site>, issue: Issue) {
        self.state.missing = true;
        notices.error(Phase::Loading, site, Reason::Loading(issue));
    }

    fn defer(&mut self, arena: &mut Graph, clause: Waiting, load: Load, c: Context) {
        if !arena.body(clause.body).pending {
            arena.edit(clause.body).pending = true;
            self.state.deferred.push(PendingBody {
                body: clause.body,
                directive: load.node,
                owner: c.owner,
                depth: c.depth,
                base: c.base,
                level: clause.level,
                refused: None,
            });
        }
    }

    fn spelling(
        &mut self,
        arena: &mut Graph,
        notices: &mut Reports,
        load: Load,
        c: Context,
    ) -> Option<Name> {
        if let Some(clause) = load.branch {
            self.defer(arena, clause, load, c);
        }
        let issue = match load.form {
            Form::Static(name) => return Some(name),
            Form::Recovered => None,
            Form::Runtime => Some(Issue::Runtime),
            Form::Arity => Some(Issue::Arity),
            Form::NotLiteral => Some(Issue::NonLiteral),
        };
        if let Some(problem) = issue {
            let site = self.place(c, load);
            notices.error(Phase::Loading, site, Reason::Loading(problem));
        }
        if load.branch.is_none() {
            self.state.missing = true;
        }
        None
    }

    fn visit(
        &mut self,
        arena: &mut Graph,
        notices: &mut Reports,
        inputs: &Inputs,
        c: Context,
        load: Load,
    ) {
        let Some(spelling) = self.spelling(arena, notices, load, c) else {
            return;
        };
        if load.branch.is_some() {
            return;
        }
        let site = self.place(c, load);
        let Some(&target) = self.targets.get(spelling.0, 0) else {
            self.refuse(notices, site, Issue::Target);
            return;
        };
        let request = Request {
            target,
            literal: load,
            context: c,
            site,
        };
        let active = self.is_active(target.index);
        if active {
            self.refuse(notices, site, Issue::Cycle(target.url));
        } else if let Some(&Some(unit)) = self.cached.get(target.index) {
            if self.joining.0 != 0 && reaches(&self.state, unit, self.joining) {
                self.refuse(notices, site, Issue::Cycle(target.url));
            } else {
                self.hit(arena, notices, request, unit);
            }
        } else if self.state.syntax_blocked {
            self.state.missing = true;
        } else {
            self.fetch(arena, notices, inputs, request);
        }
    }

    fn is_active(&self, index: usize) -> bool {
        if let Some(&v) = self.active.get(index) {
            v
        } else {
            false
        }
    }

    fn fetch(&mut self, arena: &mut Graph, notices: &mut Reports, inputs: &Inputs, r: Request) {
        let url = r.target.url;
        if r.context.depth >= self.limits.depth {
            self.refuse(notices, r.site, Issue::Depth(url, self.limits.depth));
            return;
        }
        if self.state.requests.len() >= self.limits.count {
            self.refuse(notices, r.site, Issue::Count(url, self.limits.count));
            return;
        }
        let Some(room) = Room::under(self.profile, r.held()) else {
            self.refuse(notices, r.site, Issue::Nested(url));
            return;
        };
        self.state.requests.push(url);
        let Some(item) = inputs.resources.get(r.target.index) else {
            unreachable!("invariant: registered response")
        };
        match &item.response {
            Response::Cancelled => self.state.cancelled = true,
            Response::Failed(detail) => {
                let error = arena.names.intern(detail);
                self.refuse(notices, r.site, Issue::Fetch(url, error));
            }
            Response::Source(text) => self.accept(arena, notices, r, room, text),
        }
    }

    fn accept(
        &mut self,
        arena: &mut Graph,
        notices: &mut Reports,
        r: Request,
        room: Room,
        text: &[u16],
    ) {
        if text.len() > crate::lexer::MAX_SOURCE {
            self.refuse(notices, r.site, Issue::Length(r.target.url, text.len()));
            return;
        }
        if !self.charge(notices, r, text.len(), false) {
            return;
        }
        let tree = parse(text, self.capacity, room.profile);
        let unit = Unit(self.state.sources.len().saturating_add(1));
        let bad = tree.diagnostics.blocked();
        let site = self.origin(arena, r);
        let mut saved = Vec::new();
        for &u in text {
            saved.push(u);
        }
        self.state.sources.push(Source {
            url: r.target.url,
            text: saved,
            tree,
            load: r.site,
            site,
            region: None,
            root: None,
            closure: Vec::new(),
            weight: 0,
            completed: false,
            imports: Vec::new(),
        });
        if bad {
            self.refuse(notices, r.site, Issue::Invalid(unit));
            return;
        }
        self.parsed(arena, notices, r, unit, room.height);
    }

    fn place(&self, c: Context, load: Load) -> Option<Site> {
        if let Some(source) = self.state.source(c.owner) {
            source.load
        } else {
            load.site
        }
    }

    fn origin(&self, arena: &Graph, r: Request) -> Option<Site> {
        if let Some(source) = self.state.source(r.context.owner) {
            return source.site;
        }
        if let Some(m) = r.literal.holder {
            return arena.property(m).site;
        }
        r.site
    }

    fn parsed(
        &mut self,
        arena: &mut Graph,
        notices: &mut Reports,
        r: Request,
        unit: Unit,
        room: usize,
    ) {
        let Some(s) = self.state.source(unit) else {
            unreachable!("invariant: accepted source")
        };
        for (i, d) in s.tree.diagnostics.prefix.iter().enumerate() {
            notices.record(
                Phase::Loading,
                r.site,
                Reason::Loading(Issue::Warning(unit, i)),
                d.severity,
            );
        }
        if let Some(level) = s.tree.diagnostics.dropped {
            notices.record(
                Phase::Loading,
                r.site,
                Reason::Loading(Issue::Warning(unit, s.tree.diagnostics.prefix.len())),
                level,
            );
        }
        if let Some(height) = s.tree.height
            && height > room
        {
            self.refuse(notices, r.site, Issue::Nested(r.target.url));
            return;
        }
        let region = lower::append(unit, &s.text, &s.tree, arena);
        let Some(root) = lower::root(region, &s.tree) else {
            unreachable!("invariant: clean syntax retained its root")
        };
        arena.edit(root).module = Some(unit);
        if let Some(entry) = self.state.edit(unit) {
            entry.root = Some(root);
            entry.region = Some(region);
        }
        if let Some(b) = self.active.get_mut(r.target.index) {
            *b = true;
        }
        self.work.push(Step::Complete(r, unit, notices.errors));
        self.discover(
            arena,
            Start {
                body: root,
                selected: false,
                level: 1,
            },
            Context {
                owner: unit,
                depth: r.context.depth.saturating_add(1),
                base: r.held(),
            },
        );
    }

    fn step(&mut self, arena: &mut Graph, notices: &mut Reports, inputs: &Inputs, task: Step) {
        match task {
            Step::Visit(c, load) => self.visit(arena, notices, inputs, c, load),
            Step::Complete(request, unit, errors) => {
                self.finish(arena, notices, request, unit, errors)
            }
        }
    }

    fn execute(&mut self, arena: &mut Graph, notices: &mut Reports, inputs: &Inputs) {
        while let Some(&task) = self.work.pop() {
            if self.state.cancelled {
                return;
            }
            self.step(arena, notices, inputs, task);
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Settings {
    pub length: usize,
    pub directive: Name,
    pub blocked: bool,
    pub capacity: usize,
    pub profile: Profile,
}

pub(crate) fn load(
    arena: &mut Graph,
    root: Option<Instance>,
    prelude: Prelude,
    settings: Settings,
    inputs: Option<&Inputs>,
    notices: &mut Reports,
) -> Modules {
    let Some(table) = inputs else {
        let mut state = Modules::new(settings.length, false, settings.blocked);
        state.missing = super::unavailable(arena, root, prelude, notices);
        return state;
    };
    let mut loader = Loader::new(arena, settings, table);
    if let Some(id) = root {
        loader.discover(
            arena,
            Start {
                body: id,
                selected: false,
                level: 1,
            },
            Context {
                owner: Unit(0),
                depth: 0,
                base: 0,
            },
        );
        loader.execute(arena, notices, table);
    }
    loader.state
}

// A required clause adds its direct imports to its unit. A cached
// splice closes a cycle if the target already reaches that unit. Use
// published imports, not the original cache charge (which stays frozen).
fn reaches(state: &Modules, from: Unit, goal: Unit) -> bool {
    let mut work = Pending::new();
    let mut seen = Index::new();
    work.push(from);
    let mut hit = false;
    while !hit && let Some(&v) = work.pop() {
        if v.0 == goal.0 {
            hit = true;
        } else if seen.insert(v.0, 0, ())
            && let Some(source) = state.source(v)
        {
            for &next in source.imports.iter() {
                work.push(next);
            }
        }
    }
    hit
}

impl Loader {
    fn restore(&mut self, state: Modules, owner: Unit) {
        self.joining = owner;
        self.state = state;
        self.state.missing = false;
        self.state.cancelled = false;
        self.state.published = false;
        for (i, s) in self.state.sources.iter().enumerate() {
            if s.completed
                && let Some(target) = self.targets.get(s.url.0, 0)
                && let Some(slot) = self.cached.get_mut(target.index)
            {
                *slot = Some(Unit(i.saturating_add(1)));
            }
        }
    }
}

/// Load what one clause imports. The body is a fresh copy of its text.
pub(crate) fn require(
    arena: &mut Graph,
    settings: Settings,
    inputs: &Inputs,
    prior: Modules,
    selected: PendingBody,
    notices: &mut Reports,
) -> Modules {
    let mut loader = Loader::new(arena, settings, inputs);
    loader.restore(prior, selected.owner);
    arena.edit(selected.body).pending = false;
    loader.discover(
        arena,
        Start {
            body: selected.body,
            selected: true,
            level: selected.level,
        },
        Context {
            owner: selected.owner,
            depth: selected.depth,
            base: selected.base,
        },
    );
    loader.execute(arena, notices, inputs);
    loader.state
}
