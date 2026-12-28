//! Model inputs at the [source acquisition boundary][rule]. A finite
//! host table gives the target admission decision, the canonical request
//! for each admitted spelling, and its deterministic outcome. No transport
//! or ambient host access is available to the kernel.
//!
//! [rule]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use crate::admission::Verdict;
use crate::graph::{Instance, Name, Node, Site, Unit};
use crate::lower::Region;
use crate::materialization::prefix;
use crate::raw::Document;

#[derive(Clone, Copy)]
pub struct Limits {
    pub depth: usize,
    pub count: usize,
    pub aggregate: usize,
}

impl Limits {
    /// Upper bounds from the source processing contract. Infallible.
    pub fn standard() -> Self {
        Self {
            depth: 64,
            count: 256,
            aggregate: 8_388_608,
        }
    }

    pub(super) fn bounded(self) -> Self {
        let caps = Self::standard();
        Self {
            depth: cap(self.depth, caps.depth),
            count: cap(self.count, caps.count),
            aggregate: cap(self.aggregate, caps.aggregate),
        }
    }
}

fn cap(x: usize, max: usize) -> usize {
    if x < max { x } else { max }
}

pub enum Response {
    Source(Vec<u16>),
    Failed(Vec<u16>),
    Cancelled,
}

pub struct Resource {
    /// Host-admitted, already canonical request. Spellings not listed
    /// here or in aliases have no grant, even if a response looks similar.
    pub canonical: Vec<u16>,
    pub aliases: Vec<Vec<u16>>,
    pub response: Response,
}

pub struct Inputs {
    pub resources: Vec<Resource>,
    pub limits: Limits,
}

#[derive(Clone, Copy)]
pub enum Issue {
    Runtime,
    Arity,
    NonLiteral,
    Target,
    Fetch(Name, Name),
    Cycle(Name),
    Depth(Name, usize),
    Count(Name, usize),
    /// The importing chain leaves too few structural levels.
    Nested(Name),
    Length(Name, usize),
    Aggregate(Name, usize, usize, usize, bool),
    Invalid(Unit),
    Warning(Unit, usize),
}

pub struct Source {
    pub url: Name,
    pub text: Vec<u16>,
    pub tree: Document,
    /// The program's own import. Module text has no program coordinates,
    /// so every loading report inside it stands here.
    pub load: Option<Site>,
    pub site: Option<Site>,
    pub region: Option<Region>,
    pub root: Option<Instance>,
    pub closure: Vec<Unit>,
    pub weight: usize,
    pub completed: bool,
    pub imports: Vec<Unit>,
}

#[derive(Clone, Copy)]
pub struct Splice {
    pub written: Node,
    pub unit: Unit,
    /// The source that writes the directive.
    pub owner: Unit,
    pub cached: bool,
}

#[derive(Clone, Copy)]
pub struct PendingBody {
    pub body: Instance,
    pub directive: Node,
    pub owner: Unit,
    /// Modules imported around the clause.
    pub depth: usize,
    /// Structural levels that these imports hold.
    pub base: usize,
    /// Level of the clause body in its own source.
    pub level: usize,
    /// What admission found against the loaded body. Another selection
    /// gets the same answer and loads nothing.
    pub refused: Option<Verdict>,
}

/// What the registry held before a selection.
#[derive(Clone, Copy)]
pub(crate) struct Attempt {
    owner: Unit,
    splices: usize,
    deferred: usize,
    imports: usize,
}

pub struct Modules {
    pub enabled: bool,
    pub syntax_blocked: bool,
    pub missing: bool,
    pub cancelled: bool,
    pub requests: Vec<Name>,
    pub sources: Vec<Source>,
    pub splices: Vec<Splice>,
    pub deferred: Vec<PendingBody>,
    pub aggregate: usize,
    pub published: bool,
}

impl Modules {
    pub(super) fn new(length: usize, enabled: bool, blocked: bool) -> Self {
        Self {
            enabled,
            syntax_blocked: blocked,
            missing: false,
            cancelled: false,
            requests: Vec::new(),
            sources: Vec::new(),
            splices: Vec::new(),
            deferred: Vec::new(),
            aggregate: length,
            published: false,
        }
    }

    /// The program is unit zero. Module coordinates are retained on
    /// their own units and never interpreted as program coordinates.
    pub fn source(&self, id: Unit) -> Option<&Source> {
        if id.0 == 0 {
            return None;
        }
        self.sources.get(id.0.saturating_sub(1))
    }

    pub(super) fn edit(&mut self, id: Unit) -> Option<&mut Source> {
        if id.0 == 0 {
            return None;
        }
        self.sources.get_mut(id.0.saturating_sub(1))
    }

    /// Begin a selection of a clause that this source writes.
    pub(crate) fn attempt(&self, owner: Unit) -> Attempt {
        let imports = if let Some(source) = self.source(owner) {
            source.imports.len()
        } else {
            0
        };
        Attempt {
            owner,
            splices: self.splices.len(),
            deferred: self.deferred.len(),
            imports,
        }
    }

    /// Whether a source stays in the program when the selection fails. A
    /// module that was completed on the way does. The clause does not.
    fn lasting(&self, attempt: Attempt, unit: Unit) -> bool {
        if let Some(source) = self.source(unit) {
            return unit.0 != attempt.owner.0 && source.completed;
        }
        false
    }

    /// Take back the imports of a failed selection and their charges. A
    /// download stays charged, and so do the imports of a module that lasts.
    pub(crate) fn refund(&mut self, attempt: Attempt) {
        let mut unpaid = 0usize;
        let mut i = attempt.splices;
        while let Some(&splice) = self.splices.get(i) {
            if splice.cached
                && !self.lasting(attempt, splice.owner)
                && let Some(source) = self.source(splice.unit)
            {
                unpaid = unpaid.saturating_add(source.weight);
            }
            i = i.saturating_add(1);
        }
        self.aggregate = self.aggregate.saturating_sub(unpaid);
        if let Some(source) = self.edit(attempt.owner) {
            source.imports = prefix(&source.imports, attempt.imports);
        }
    }

    /// Drop the clauses that wait inside a body that does not join. Those
    /// in a module that lasts stay.
    pub(crate) fn forget(&mut self, attempt: Attempt) {
        let mut kept = prefix(&self.deferred, attempt.deferred);
        let mut i = attempt.deferred;
        while let Some(&item) = self.deferred.get(i) {
            if self.lasting(attempt, item.owner) {
                kept.push(item);
            }
            i = i.saturating_add(1);
        }
        self.deferred = kept;
    }

    /// A clause that has joined the program waits no longer.
    pub(crate) fn join(&mut self, body: Instance) {
        let mut kept = Vec::new();
        for &item in self.deferred.iter() {
            if item.body.0 != body.0 {
                kept.push(item);
            }
        }
        self.deferred = kept;
    }

    pub(crate) fn refuse(&mut self, body: Instance, verdict: Verdict) {
        let mut i = 0usize;
        while let Some(item) = self.deferred.get_mut(i) {
            if item.body.0 == body.0 {
                item.refused = Some(verdict);
            }
            i = i.saturating_add(1);
        }
    }
}
