//! A clause that imports a module [joins the program when it is selected][law].
//! A selection works on a copy of the clause and on what it imports. The
//! program that was published before is read, and never derived again. If
//! the clause is refused, the program stays as it was.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![warn(clippy::arithmetic_side_effects)]

mod copy;
#[cfg(test)]
mod tests;
mod undecided;

use crate::Analysis;
use crate::admission::{self, History, Verdict, classified, joining::Submitted};
use crate::budget::{Meter, Policy, Size, Stop, overgrown};
use crate::exposure;
use crate::graph::{Definition, Graph, Instance, Node, Patterns, Rows, Site, Unit};
use crate::host::Access;
use crate::modules::source::{Attempt, PendingBody};
use crate::modules::{self, Inputs, Settings};
use crate::preflight;
use crate::prelude::Prelude;
use crate::reports::Reports;
use crate::rewrite::Rewrites;
use crate::scope::{self, Clause, Ingress, Scopes};
use crate::signature::References;
use crate::structure::Layers;
use copy::{Copies, Origins};

/// What the parser and the loader gave to a body.
#[derive(Clone, Copy)]
struct Original {
    kind: Definition,
    opens: Rows,
    output: Rows,
    parameters: Patterns,
}

/// What a later selection needs besides the published program.
pub(crate) struct Deferred {
    pub(crate) policy: Policy,
    pub(crate) recovery: Instance,
    /// The clauses of a program that was never admitted cannot join it.
    admitted: bool,
    pub(crate) layers: Layers,
    settings: Settings,
    /// Every operation reads the prelude, so it counts for each limit.
    base: Size,
    text: Vec<Original>,
    history: History,
    origins: Origins,
    /// For each clause the bodies whose parameters its text leaves open.
    undecided: Vec<Vec<Instance>>,
}

pub(crate) fn prefix<T: Copy>(v: &[T], len: usize) -> Vec<T> {
    let mut out = Vec::new();
    if let Some(items) = v.get(0..len) {
        for &x in items {
            out.push(x);
        }
    }
    out
}

pub(crate) fn table<T: Copy>(v: &[Vec<T>], len: usize) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    if let Some(lists) = v.get(0..len) {
        for items in lists {
            out.push(prefix(items, items.len()));
        }
    }
    out
}

impl Deferred {
    pub(crate) fn new(
        settings: Settings,
        policy: Policy,
        recovery: Instance,
        prelude: Prelude,
        base: Size,
    ) -> Self {
        Self {
            policy,
            recovery,
            admitted: false,
            layers: Layers::new(prelude),
            settings,
            base,
            text: Vec::new(),
            history: History::new(),
            origins: Origins::new(),
            undecided: Vec::new(),
        }
    }

    /// Keep the text of the new bodies while nothing has changed them. A
    /// program without a waiting clause needs nothing of this.
    pub(crate) fn retain(&mut self, g: &Graph, scopes: &Scopes, prelude: Prelude) {
        if scopes.regions.is_empty() {
            self.layers = Layers::new(prelude);
            return;
        }
        self.history.retain(g, scopes, self.settings.directive);
        while let Some(b) = g.bodies.get(self.text.len()) {
            self.text.push(Original {
                kind: b.kind,
                opens: b.opens,
                output: b.output,
                parameters: b.parameters,
            });
        }
    }

    /// Give each body that the passes changed an identity of its own.
    pub(crate) fn identify(&mut self, g: &mut Graph, scopes: &Scopes, access: &[Access]) {
        self.history.identify(g, scopes, access);
    }
}

impl Analysis {
    /// The expression that the parser made, for a copy of it.
    pub fn written(&self, n: Node) -> Node {
        self.deferred.origins.written(n)
    }

    /// The latest copy of an expression that the parser made.
    pub fn current(&self, n: Node) -> Node {
        self.deferred.origins.newest(n)
    }

    /// The clauses of the program that wait for a module. A program that
    /// was refused for its depth or its cost keeps none.
    pub fn waiting(&self) -> Vec<Instance> {
        let mut found = Vec::new();
        if self.clause.is_none() && (self.structural.is_some() || self.meter.failure.is_some()) {
            return found;
        }
        for item in self.modules.deferred.iter() {
            if self.scopes.entered(item.body) {
                found.push(item.body);
            }
        }
        found
    }

    /// The bodies of the selected clause whose parameters its own text
    /// left open. What they pass on was never charged to the family.
    pub fn undecided(&self) -> Option<&Vec<Instance>> {
        if let Some(clause) = self.clause {
            let region = self.scopes.level(clause).region;
            return self.deferred.undecided.get(region.saturating_sub(1));
        }
        None
    }
}

/// A clause that can be selected, and where it stands.
#[derive(Clone, Copy)]
struct Request {
    item: PendingBody,
    place: Clause,
    /// Where the document imports the module that writes the clause.
    import: Option<Site>,
}

fn requested(a: &Analysis, body: Instance) -> Option<Request> {
    if !a.deferred.admitted || !a.scopes.entered(body) {
        return None;
    }
    let Some(Ingress::Arm(family, index)) = a.scopes.level(body).ingress else {
        return None;
    };
    for &item in a.modules.deferred.iter() {
        if item.body.0 == body.0 {
            let import = if let Some(source) = a.modules.source(item.owner) {
                source.load
            } else {
                None
            };
            return Some(Request {
                item,
                place: Clause { family, index },
                import,
            });
        }
    }
    None
}

/// Every selection has its own reports, with the whole capacity.
fn begin(a: &mut Analysis, request: Request) {
    a.clause = Some(request.item.body);
    a.admission = None;
    a.structural = None;
    a.provisional = false;
    a.withheld = None;
    a.selection.finished = false;
    a.rewrites = Rewrites::empty();
    a.exposure.complete = false;
    a.meter = Meter::sized(Size::none(), a.deferred.policy).for_source();
    a.reports = Reports::with_capacity(a.document.diagnostics.capacity);
    if let Some(site) = request.import {
        a.reports.anchor(request.item.owner, site);
    }
}

fn copied(a: &mut Analysis, item: PendingBody) -> PendingBody {
    let copies = Copies::of(&mut a.program, &a.deferred.text, &[item.body]);
    a.deferred.origins.record(&copies.pairs);
    PendingBody {
        body: copies.body(item.body),
        directive: copies.node(item.directive),
        ..item
    }
}

/// Import what the clause names, then judge the depth of the whole body.
fn load(mut a: Analysis, request: Request, item: PendingBody, table: &Inputs) -> Analysis {
    a.modules = modules::require(
        &mut a.program,
        a.deferred.settings,
        table,
        a.modules,
        item,
        &mut a.reports,
    );
    a.provisional = a.modules.missing;
    if a.modules.cancelled {
        a.meter.stop(Stop::Cancelled);
        return a;
    }
    a.structural = preflight::clause(&a.program, item.body, item.level, request.import);
    if let Some(refusal) = a.structural {
        a.reports.structure(refusal);
    }
    a
}

/// The provisional view charged its family as if the modules of the clause
/// declared nothing. Nobody can charge the family for more afterwards.
fn expose(mut a: Analysis, item: PendingBody, family: Instance) -> Analysis {
    let around = References {
        scopes: &a.scopes,
        facts: &a.facts,
        map: &a.map,
    };
    let (joined, uncharged, meter) =
        exposure::resume(&a.program, around, family, item.body, a.exposure, a.meter);
    a.exposure = joined;
    a.meter = meter;
    if !uncharged.is_empty() {
        let site = a.program.expr(item.directive).site;
        a.reports
            .forwarded(&a.program, &a.scopes, &a.rewrites, &uncharged, site);
    } else if a.exposure.complete {
        a = crate::check_reads(a, item.body);
    }
    a
}

/// Run the passes over the loaded body, with limits of its own. A refused
/// inference still leaves the names of its parameters to be compared. The
/// limits count only this body, so the graph around it needs its own check.
fn compile(mut a: Analysis, item: PendingBody, place: Clause) -> Analysis {
    if overgrown(&a.program, a.deferred.policy) {
        a.meter.stop(Stop::Source);
        crate::check_limits(&mut a);
        return a;
    }
    a.scopes = scope::resume(&a.program, a.prelude, a.scopes, item.body, place);
    let size = a.scopes.size(&a.program).with(a.deferred.base);
    a.meter = Meter::sized(size, a.deferred.policy).for_source();
    crate::resolve(&mut a, Some(item.body));
    let selected = a.rewrites.complete && !a.reports.refused;
    if a.meter.failure.is_none() && (!selected || a.reports.errors == 0) {
        a.scopes.complete(&a.program);
        a.reports
            .validate(&a.program, &a.scopes, &a.facts, selected);
    }
    if selected && a.meter.failure.is_none() && a.reports.errors == 0 {
        a = expose(a, item, place.family);
    }
    if a.exposure.complete {
        let access = classified(&a.program, &a.scopes, &a.exposure);
        a.deferred.identify(&mut a.program, &a.scopes, &access);
    }
    crate::check_limits(&mut a);
    a
}

fn attach(g: &mut Graph, place: Clause, body: Instance) {
    if let Some(arm) = g.edit(place.family).arms.get_mut(place.index) {
        arm.body = body;
    }
}

/// An admitted program can be asked for its clauses.
pub(crate) fn record_admission(a: &mut Analysis) {
    a.deferred.admitted = true;
    let around = References {
        scopes: &a.scopes,
        facts: &a.facts,
        map: &a.map,
    };
    undecided::record(&a.program, around, &a.selection, &mut a.deferred.undecided);
}

/// The body takes the place of its provisional view if the program that
/// holds it is admitted.
fn judge(a: &mut Analysis, request: Request, body: Instance) {
    let Some(root) = a.root else {
        return;
    };
    let view = request.item.body;
    attach(&mut a.program, request.place, body);
    let verdict = admission::check_joined(&mut a.program, root, body, request.import);
    if matches!(verdict, Verdict::Admitted) {
        a.modules.join(view);
        record_admission(a);
    } else {
        attach(&mut a.program, request.place, view);
        a.modules.refuse(view, verdict);
    }
    a.admission = Some(verdict);
}

/// Whether the latest operation has read a module of this list.
fn used(a: &Analysis, units: &[Unit]) -> bool {
    let mut found = false;
    for &unit in units {
        if let Some(source) = a.modules.source(unit)
            && let Some(id) = source.root
            && a.scopes.current(id)
        {
            found = true;
        }
    }
    found
}

/// A module that the selection completed stays loaded. No body of the
/// program holds it, so whoever imports it next starts from its text. A
/// module that imports it and waits for its own use needs the new copy.
fn renew(a: &mut Analysis) {
    let mut roots = Vec::new();
    for source in a.modules.sources.iter() {
        if source.completed
            && let Some(id) = source.root
            && used(a, &source.closure)
        {
            roots.push(id);
        }
    }
    let copies = Copies::of(&mut a.program, &a.deferred.text, &roots);
    a.deferred.origins.record(&copies.pairs);
    let mut i = 0usize;
    while let Some(source) = a.modules.sources.get_mut(i) {
        if let Some(id) = source.root {
            source.root = Some(copies.body(id));
        }
        i = i.saturating_add(1);
    }
    let mut j = 0usize;
    while let Some(item) = a.modules.deferred.get_mut(j) {
        item.body = copies.body(item.body);
        item.directive = copies.node(item.directive);
        j = j.saturating_add(1);
    }
}

/// The body does not join. Only the modules that it loaded stay.
fn withdraw(a: &mut Analysis, began: Attempt, spreads: bool, body: Instance) {
    a.facts.spreads = spreads;
    a.exposure.complete = false;
    a.modules.forget(began);
    if a.scopes.entered(body) {
        renew(a);
    }
}

fn select(mut a: Analysis, request: Request, table: &Inputs) -> Analysis {
    begin(&mut a, request);
    if let Some(verdict) = request.item.refused {
        a.modules.published = true;
        a.admission = Some(verdict);
        return a;
    }
    // A failed load can leave the graph too large even when it never
    // reached compile. Refuse a retry before making another copy. Keep
    // the check in compile for growth during this attempt.
    if overgrown(&a.program, a.deferred.policy) {
        a.modules.published = false;
        a.modules.missing = false;
        a.modules.cancelled = false;
        a.meter.stop(Stop::Source);
        crate::check_limits(&mut a);
        return a;
    }
    let spreads = a.facts.spreads;
    let began = a.modules.attempt(request.item.owner);
    let item = copied(&mut a, request.item);
    a = load(a, request, item, table);
    if a.reports.errors == 0 && !a.provisional && a.meter.failure.is_none() {
        a = compile(a, item, request.place);
    }
    a.modules.published = crate::eligible(&a);
    if a.modules.published {
        judge(&mut a, request, item.body);
    } else {
        a.modules.refund(began);
    }
    if !matches!(a.admission, Some(Verdict::Admitted)) {
        withdraw(&mut a, began, spreads, item.body);
    }
    a
}

/// Require a clause previously reported as pending on this admitted
/// program. The library retains the same input grant table throughout.
/// An invalid selection makes no request and returns no new analysis.
pub fn select_clause(input: Analysis, body: Instance, table: &Inputs) -> Option<Analysis> {
    if let Some((result, _)) = select_for(input, body, table, None) {
        Some(result)
    } else {
        None
    }
}

/// The same for a program that a host has edited. The loaded body is then
/// also compared with the copies that the host took.
#[expect(
    clippy::question_mark,
    reason = "K2: propagation stays explicit for the extraction"
)]
pub fn select_for(
    input: Analysis,
    body: Instance,
    table: &Inputs,
    mut submitted: Option<Submitted>,
) -> Option<(Analysis, Option<Submitted>)> {
    if let Some(ref host) = submitted
        && !matches!(host.result, Verdict::Admitted)
    {
        return None;
    }
    let Some(request) = requested(&input, body) else {
        return None;
    };
    let ready = select(input, request, table);
    if let Some(ref mut host) = submitted {
        host.join(&ready, body, request.import);
    }
    Some((ready, submitted))
}
