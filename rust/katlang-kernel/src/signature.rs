//! Joint [signature selection][law] over the detected bodies. An equation
//! owns its order. It reads another equation only through the normalized
//! callee identity. Selected answers are sealed before rewriting.
//! conformance: hunt-lifting-cycle-settles-as-one-signature,
//! hunt-lifting-cycle-declaration-order-unobservable, unliftable-clause-family.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#signature-selection-b3-5-november-2026-owner-direction-2026-11-05-x-04--plain-a-agree-with-r1-origins-cg4--a-agree

#![warn(clippy::arithmetic_side_effects)]

mod bundles;
mod components;
mod equations;
pub(crate) use equations::closed;
mod lists;
pub(crate) use lists::Form;
mod origins;
mod regions;
pub use origins::{Cycle, Root};
mod roles;
pub(crate) use roles::References;
mod replay;
mod rounds;
mod seal;
mod search;
mod select;
pub use seal::{Demand, Plan};
mod shapes;
pub(crate) use shapes::{Inspection, inspect, requires};

use crate::budget::Meter;
use crate::catalog::Table;
use crate::graph::{
    Contract, Definition, Graph, Instance, Member, Mode, Name, Node, Pattern, PatternKind,
    Patterns, Rows,
};
use crate::overlay::Map;
use crate::scope::{Binding, Chain, Declaration, Index, Ingress, Scopes};
use crate::structure::{Endpoint, Facts, Miss, Namespace, Route};
use crate::walk::Pending;

#[derive(Clone, Copy)]
pub struct Key(pub usize);

#[derive(Clone, Copy)]
pub enum Role {
    Callable,
    Value,
    Guarded(Key),
}

#[derive(Clone, Copy)]
pub enum Target {
    Equation(Key),
    External(Patterns),
}

#[derive(Clone, Copy)]
pub enum InvalidFamily {
    Unnamed(usize),
    Disagreement(usize, usize),
    Repeated(usize, usize, Name),
}

#[derive(Clone, Copy)]
pub enum Signature {
    Known(Target),
    Family(InvalidFamily),
    Absent,
}

#[derive(Clone, Copy)]
pub struct Read {
    pub reference: Node,
    pub identity: Instance,
    pub target: Target,
    pub guard: Option<Key>,
}

pub struct Equation {
    pub owner: Instance,
    pub own: Patterns,
    pub link: bool,
    pub reads: Vec<Read>,
}

#[derive(Clone, Copy)]
pub enum Violation {
    Singleton,
    Multiple(Name, Name),
    Repeated(Name),
}

#[derive(Clone, Copy)]
pub struct Answer {
    pub joined: Patterns,
    pub patterns: Patterns,
    pub violation: Option<Violation>,
    pub lifted: bool,
    pub requires: bool,
}

#[derive(Clone, Copy)]
pub enum Outcome {
    NonSettling,
    Ambiguous,
    Contradiction,
    UngroundedOnly,
    Undetermined,
}

pub struct Refusal {
    pub equations: Vec<Key>,
    pub links: Vec<Key>,
    pub outcome: Outcome,
}

#[derive(Clone, Copy)]
pub struct Use {
    pub role: Role,
    pub miss_guard: Option<Key>,
    pub decisive: bool,
    pub callee: Option<Instance>,
    pub marker: Option<Member>,
    /// A closed body around this value reference lacks an argument for
    /// its callee. The reference stays a read.
    pub blocked: bool,
    pub spread_requires_call: bool,
    pub demand: Option<Demand>,
}

impl Use {
    fn new() -> Self {
        Self {
            role: Role::Callable,
            miss_guard: None,
            decisive: false,
            callee: None,
            marker: None,
            blocked: false,
            spread_requires_call: false,
            demand: None,
        }
    }
}

/// The equations of a program. A selected clause adds those of its
/// loaded body. It reads the others as they were selected.
pub struct System {
    /// Each list is selected independently, after the enclosing system.
    pub units: Vec<Vec<Key>>,
    pub equations: Vec<Equation>,
    /// How many equations the earlier operations registered.
    earlier: usize,
    pub uses: Vec<Use>,
    pub signatures: Vec<Signature>,
    pub conflicts: Vec<Vec<Name>>,
    pub order: Vec<Instance>,
    pub rows: Vec<Vec<Node>>,
}

impl System {
    fn new() -> Self {
        Self {
            units: Vec::new(),
            equations: Vec::new(),
            earlier: 0,
            uses: Vec::new(),
            signatures: Vec::new(),
            conflicts: Vec::new(),
            order: Vec::new(),
            rows: Vec::new(),
        }
    }

    /// Make room for what the program gained since the last operation. A
    /// native body has the signature that the host gave it.
    fn reopen(&mut self, arena: &Graph) {
        self.earlier = self.equations.len();
        self.units = Vec::new();
        self.order = Vec::new();
        while self.uses.len() < arena.nodes.len() {
            self.uses.push(Use::new());
        }
        while let Some(a) = arena.bodies.get(self.signatures.len()) {
            self.signatures
                .push(if matches!(a.kind, Definition::Native(_)) {
                    Signature::Known(Target::External(a.parameters))
                } else {
                    Signature::Absent
                });
            self.rows.push(Vec::new());
        }
    }

    /// Whether the latest operation registered an equation.
    fn current(&self, key: Key) -> bool {
        key.0 >= self.earlier
    }

    /// # Panics
    /// The key must belong to this selection.
    pub fn equation(&self, key: Key) -> &Equation {
        let Some(eq) = self.equations.get(key.0) else {
            unreachable!("invariant: registered equation")
        };
        eq
    }

    fn edit(&mut self, key: Key) -> &mut Equation {
        let Some(eq) = self.equations.get_mut(key.0) else {
            unreachable!("invariant: registered equation")
        };
        eq
    }

    /// # Panics
    /// The node must belong to the detected tree.
    pub fn usage(&self, n: Node) -> Use {
        let Some(&v) = self.uses.get(n.0) else {
            unreachable!("invariant: detected expression")
        };
        v
    }

    fn at(&mut self, n: Node) -> &mut Use {
        let Some(v) = self.uses.get_mut(n.0) else {
            unreachable!("invariant: detected expression")
        };
        v
    }

    /// # Panics
    /// The instance must belong to this analysis.
    pub fn signature(&self, id: Instance) -> Signature {
        let Some(&v) = self.signatures.get(id.0) else {
            unreachable!("invariant: contextual declaration")
        };
        v
    }

    pub(crate) fn key(&self, id: Instance) -> Option<Key> {
        if let Signature::Known(Target::Equation(key)) = self.signature(id) {
            Some(key)
        } else {
            None
        }
    }

    /// Which enclosing binding supplies this name? A declaration of this
    /// owner masks every outer binding. Own captures are handled separately.
    pub fn forwardable(scopes: &Scopes, owner: Instance, name: Name) -> Option<Binding> {
        if scopes.member(owner, name).is_none()
            && let Some(parent) = scopes.level(owner).parent
            && let Some(Declaration::Parameter(_, b)) = scopes.select(parent, name, Chain::Lexical)
        {
            return Some(b);
        }
        None
    }
}

pub struct Selection {
    /// Whether the latest operation ran to its end.
    pub finished: bool,
    pub system: System,
    pub plans: Vec<Plan>,
    pub(crate) forms: Index<Form>,
    bundles: Table<bool>,
    /// Whether a closed body supplies one callee list.
    gates: Index<bool>,
    pub cycles: Vec<Cycle>,
    pub answers: Vec<Option<Answer>>,
    pub refusals: Vec<Refusal>,
    /// For each completed unit, its selection order and refusal interval.
    ranges: Vec<Option<(usize, usize, usize)>>,
    pub rounds: usize,
    pub classifications: usize,
    /// The pending unit where selection stopped. The operation retains
    /// the first limit. The earlier completed units retain their turns.
    pub interrupted: Option<usize>,
}

impl Selection {
    pub(crate) fn empty() -> Self {
        Self {
            finished: false,
            system: System::new(),
            answers: Vec::new(),
            plans: Vec::new(),
            forms: Index::new(),
            bundles: Table::new(),
            gates: Index::new(),
            cycles: Vec::new(),
            refusals: Vec::new(),
            ranges: Vec::new(),
            rounds: 0,
            classifications: 0,
            interrupted: None,
        }
    }

    /// Begin another operation. The refusals of the last one go. Its
    /// answers stay, for they are what the next one reads.
    fn reopen(&mut self, arena: &Graph) {
        self.finished = false;
        self.system.reopen(arena);
        self.bundles = Table::new();
        self.refusals = Vec::new();
        self.ranges = Vec::new();
        self.interrupted = None;
        self.rounds = 0;
        self.classifications = 0;
    }

    /// Every equation gets a slot for its answer. An operation without
    /// a selection left its equations without a plan.
    fn prepare(&mut self) {
        while self.answers.len() < self.system.equations.len() {
            self.answers.push(None);
        }
        while self.plans.len() < self.system.earlier {
            let own = self.system.equation(Key(self.plans.len())).own;
            self.plans.push(Plan {
                own,
                parameters: own,
                dependencies: Vec::new(),
            });
        }
    }

    /// Whether every name of a callee reads one list. A list that takes
    /// over parameters is one for all operations. A finished body that
    /// takes none over is read anew under each name, as a written list is.
    pub(crate) fn uniform(&self, demand: Demand) -> bool {
        let Some(key) = self.system.key(demand.callee) else {
            return false;
        };
        if self.system.current(key) {
            return true;
        }
        matches!(self.answers.get(key.0), Some(Some(answer)) if answer.lifted)
    }

    /// Whether one unit of the latest operation selects an equation.
    fn selects(&self, scopes: &Scopes, key: Key, region: usize) -> bool {
        if self.system.current(key) {
            return scopes.level(self.system.equation(key).owner).region == region;
        }
        false
    }

    pub(crate) fn range(&self, unit: usize) -> (usize, usize) {
        match self.ranges.get(unit) {
            Some(&Some((_, first, last))) => (first, last),
            _ => (0, 0),
        }
    }

    /// Where this unit completed selection in the latest operation.
    pub fn turn(&self, unit: usize) -> Option<usize> {
        if let Some(&Some((turn, _, _))) = self.ranges.get(unit) {
            return Some(turn);
        }
        None
    }

    pub(crate) fn interrupted(&self, unit: usize) -> bool {
        self.interrupted.is_some() && self.turn(unit).is_none()
    }

    /// A refused unit keeps its detected bodies. The refusal of a clause
    /// that loads a module does not stop the program around it.
    pub fn refused(&self, unit: usize) -> bool {
        let (first, end) = self.range(unit);
        first != end || self.interrupted(unit)
    }

    /// No answer may be used for rewriting if its unit was refused.
    pub fn answer(&self, k: Key) -> Option<Answer> {
        if let Some(&answer) = self.answers.get(k.0) {
            answer
        } else {
            None
        }
    }

    /// Strictly after joint selection. Guarded roles are callable unless
    /// that link was selected as a calculation.
    pub fn value(&self, role: Role) -> bool {
        match role {
            Role::Callable => false,
            Role::Value => true,
            Role::Guarded(k) => matches!(self.answer(k),Some(a) if a.patterns.0!=0),
        }
    }
}

/// Select the signatures of the bodies that the latest operation entered.
pub(crate) fn complete(
    arena: &mut Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    result: &mut Selection,
    meter: &mut Meter,
) {
    result.reopen(arena);
    if !facts.settled || meter.failure.is_some() {
        return;
    }
    result.system.analyze(arena, scopes, facts, meter);
    result.prepare();
    if meter.failure.is_none() {
        result.select(arena, scopes, facts, map, meter);
        if !result.refused(0) && meter.failure.is_none() {
            prepare_rewrite(arena, scopes, facts, map, result, meter);
        }
    }
    result.finished = meter.failure.is_none();
}

/// Seal exactly the units available to the rewrite. This also supplies
/// the committed prefix of a rewrite interrupted at a pending clause.
pub(crate) fn prepare_rewrite(
    arena: &mut Graph,
    scopes: &Scopes,
    facts: &Facts,
    map: &Map,
    result: &mut Selection,
    meter: &mut Meter,
) {
    let lifted = replay::resolve(arena, scopes, map, result, meter);
    result.close(arena, scopes, facts, map, meter);
    result.seal(arena, scopes, meter);
    result.marked(arena, scopes, facts, map, meter);
    if lifted && meter.failure.is_none() {
        result.arrange(arena, scopes, map, meter);
    }
}
