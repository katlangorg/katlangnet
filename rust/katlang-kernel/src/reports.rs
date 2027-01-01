//! Ordered diagnostics at the [elaboration boundary][law]. The raw
//! parser owns its prefix. Later reports share the remaining capacity.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#bounded-diagnostic-lists

#![warn(clippy::arithmetic_side_effects)]

pub mod detection;
pub mod formation;
pub mod forwarded;
#[cfg(test)]
mod tests;
pub mod validation;
use crate::diagnostics::{Notices, Severity};
use crate::graph::{Graph, Site, Unit};
use crate::preflight::Rejection;
use crate::scope::{Index, Ingress, Inner, Scopes};
use crate::signature::{Key, Selection};

#[derive(Clone, Copy)]
pub enum Phase {
    Analysis,
    Detection,
    Selection,
    Rewrite,
    Validation,
    Exposure,
    Loading,
}

#[derive(Clone, Copy)]
pub enum Reason {
    Selection(usize, Key),
    StaticLimit,
    /// An equation whose final signature its callees do not confirm.
    Unconfirmed(usize),
    Structure(Rejection),
    AggregateRoot(usize, usize),
    Unavailable,
    Loading(crate::modules::Issue),
    Detection(detection::Issue),
    Invalid(validation::Problem),
    Formation(formation::Fault),
    Forward(usize, usize),
    Denied(crate::exposure::Denied),
    Forwarded(forwarded::Forwarded),
}

#[derive(Clone, Copy)]
pub struct Notice {
    pub phase: Phase,
    pub site: Option<Site>,
    pub reason: Reason,
    pub severity: Severity,
}

/// The root syntax decision never changes as new phases report errors.
/// A dropped error is still a blocking error.
pub struct Reports {
    pub syntax_errors: usize,
    pub errors: usize,
    pub count: usize,
    pub prefix: Vec<Notice>,
    pub dropped: Option<Severity>,
    /// Whether a signature selection without one answer was reported.
    /// The passes that read completed signatures then do not run.
    pub refused: bool,
    available: usize,
    /// Where each walk of the program met each module first.
    imports: Index<Site>,
}

/// The walks that enter bodies in an order of their own. The checks after
/// the rewrite use the order of the first of them.
fn tour(phase: Phase) -> usize {
    match phase {
        Phase::Detection => 1,
        Phase::Selection => 2,
        Phase::Rewrite => 3,
        Phase::Analysis | Phase::Validation | Phase::Exposure | Phase::Loading => 0,
    }
}

impl Reports {
    pub(crate) fn with_capacity(available: usize) -> Self {
        Self {
            syntax_errors: 0,
            errors: 0,
            count: 0,
            prefix: Vec::new(),
            dropped: None,
            refused: false,
            available,
            imports: Index::new(),
        }
    }

    pub(crate) fn new(raw: &Notices) -> Self {
        Self {
            syntax_errors: raw.errors,
            errors: raw.errors,
            count: raw.count,
            prefix: Vec::new(),
            dropped: raw.dropped,
            refused: false,
            available: raw.capacity.saturating_sub(raw.prefix.len()),
            imports: Index::new(),
        }
    }

    /// Remember where a walk meets an imported module. The text of a
    /// module has no place in the document, so its reports stand at the
    /// import. What a module imports stands where that module does.
    pub(crate) fn import(&mut self, phase: Phase, arena: &Graph, at: Inner) {
        if let Some(unit) = arena.body(at.body).module
            && let Some(edge) = at.site
        {
            let found = if edge.unit.0 == 0 {
                Some(edge)
            } else {
                self.place(phase, edge.unit)
            };
            if let Some(site) = found {
                self.imports.insert(unit.0, tour(phase), site);
            }
        }
    }

    /// A module that writes the selected clause stands where the document
    /// imports it, in every walk.
    pub(crate) fn anchor(&mut self, unit: Unit, site: Site) {
        let mut tour = 0usize;
        while tour < 4 {
            self.imports.insert(unit.0, tour, site);
            tour = tour.saturating_add(1);
        }
    }

    /// Where the reports of one phase show the text of a module.
    pub fn place(&self, phase: Phase, unit: Unit) -> Option<Site> {
        if let Some(&site) = self.imports.get(unit.0, tour(phase)) {
            return Some(site);
        }
        None
    }

    pub(crate) fn error(&mut self, phase: Phase, site: Option<Site>, reason: Reason) {
        self.record(phase, site, reason, Severity::Error);
    }

    pub(crate) fn structure(&mut self, refusal: Rejection) {
        let site = match refusal {
            Rejection::Depth(_, site) | Rejection::Cycle(site) => site,
        };
        self.error(Phase::Analysis, site, Reason::Structure(refusal));
    }

    pub(crate) fn denials(&mut self, arena: &Graph, list: &[crate::exposure::Denied]) {
        for &d in list.iter() {
            self.error(Phase::Exposure, arena.expr(d.read).site, Reason::Denied(d));
        }
    }

    pub(crate) fn record(
        &mut self,
        phase: Phase,
        site: Option<Site>,
        reason: Reason,
        severity: Severity,
    ) {
        if matches!(severity, Severity::Error) {
            self.errors = self.errors.saturating_add(1);
        }
        self.count = self.count.saturating_add(1);
        if self.prefix.len() < self.available {
            self.prefix.push(Notice {
                phase,
                site,
                reason,
                severity,
            });
        } else if self.dropped.is_none() || matches!(severity, Severity::Error) {
            self.dropped = Some(severity);
        }
    }

    fn rejected(
        &mut self,
        phase: Phase,
        arena: &Graph,
        scopes: &Scopes,
        choices: &Selection,
        i: usize,
        keys: &[Key],
    ) {
        // MOD-10 judges the refusal as a single decision. The message
        // names the entire group and a module can still change its cause.
        let mut fixed = true;
        for &k in keys {
            let id = choices.system.equation(k).owner;
            let level = scopes.level(id);
            if !scopes.independent(id) && (!level.fixed_list || level.reaches) {
                fixed = false;
            }
        }
        if !fixed {
            return;
        }
        for &k in keys {
            let id = choices.system.equation(k).owner;
            let site = match scopes.level(id).ingress {
                Some(Ingress::Member(m)) => arena.property(m).site,
                Some(Ingress::Inline(n) | Ingress::Block(n)) => arena.expr(n).extent,
                None
                | Some(Ingress::Root | Ingress::Arm(..) | Ingress::Math | Ingress::Prelude) => None,
            };
            self.refused = true;
            self.error(phase, site, Reason::Selection(i, k));
        }
    }

    /// The refusals of one unit that no module can change.
    fn refusals(
        &mut self,
        phase: Phase,
        arena: &Graph,
        scopes: &Scopes,
        choices: &Selection,
        unit: usize,
    ) {
        let (first, end) = choices.range(unit);
        let mut i = first;
        while i < end {
            if let Some(group) = choices.refusals.get(i) {
                self.rejected(phase, arena, scopes, choices, i, &group.equations);
            }
            i = i.saturating_add(1);
        }
    }

    pub(crate) fn selection(&mut self, arena: &Graph, scopes: &Scopes, choices: &Selection) {
        for &body in scopes.order.iter() {
            let site = match scopes.level(body).ingress {
                Some(Ingress::Member(m)) => arena.property(m).site,
                Some(Ingress::Inline(n) | Ingress::Block(n)) => arena.expr(n).site,
                None
                | Some(Ingress::Root | Ingress::Arm(..) | Ingress::Math | Ingress::Prelude) => None,
            };
            self.import(Phase::Selection, arena, Inner { body, site });
        }
        self.refusals(Phase::Selection, arena, scopes, choices, 0);
    }
}
