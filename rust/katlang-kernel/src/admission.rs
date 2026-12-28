//! Public admission follows [the one declaration rule][law], then
//! duplicate names, then the contextual validation walk. No step takes
//! evaluation state. A pending body is a promise to check when it joins.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache

#![warn(clippy::arithmetic_side_effects)]

mod aliases;
mod history;
pub mod joining;
pub(crate) use history::{History, classified};
mod declarations;
mod invariants;
mod order;
mod provenance;
mod regions;
#[cfg(test)]
mod tests;
mod validation;
mod written;

use crate::budget::Stop;
use crate::graph::{Definition, Graph, Instance, Member, Name, Node, Parent, Patterns, Site, Term};
use crate::host::{Access, Entry};
use crate::preflight::{self, Part, Profile, Rejection};
use crate::scope::Index;
use crate::walk::Pending;
use order::Order;

#[derive(Clone, Copy)]
pub enum Field {
    AliasTarget,
    AliasKind,
    AliasOpens,
    AliasDeclarations,
    Declarations,
    Opens,
    Kind,
    Parameters,
    Output,
    Branches,
}

impl Field {
    pub fn rank(self) -> usize {
        match self {
            Self::AliasTarget => 0,
            Self::AliasKind | Self::AliasOpens | Self::AliasDeclarations => 1,
            Self::Declarations => 2,
            Self::Opens => 3,
            Self::Kind | Self::Parameters | Self::Output | Self::Branches => 4,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Conflict {
    pub first: Instance,
    pub next: Instance,
    pub field: Field,
}

#[derive(Clone, Copy)]
pub enum Violation {
    HostMisplaced,
    HostIncoherent(usize),
    Declaration(Conflict),
    Duplicate(Member),
    SingletonSequence,
    MultipleCollecting,
    RepeatedCollecting,
    InvalidMeta,
    DirectCollector,
    MetaClause,
    MissingOutput,
    BranchArity(Option<Name>, usize, usize),
    BranchOutput(Option<Name>, usize, usize),
    InvalidAlias(Node),
    AliasCycle(Node),
}

#[derive(Clone, Copy)]
pub struct Failure {
    pub violation: Violation,
    pub site: Option<Site>,
}

#[derive(Clone, Copy)]
pub enum Verdict {
    Malformed,
    Structure(Rejection),
    Incoming(Violation),
    Refused(Failure),
    /// The validation needs more than its bound. Nothing was decided.
    Limit(Stop),
    Admitted,
}

/// Structured part of AdmissionViolation.toError. Rendering does not
/// select the violation or its payload.
#[derive(Clone, Copy)]
pub enum Error {
    Illegal(Violation),
    Duplicate(Name),
    MissingOutput,
    Arity(Option<Name>, usize, usize),
    Output(Option<Name>, usize, usize),
}

pub fn translate(g: &Graph, violation: Violation) -> Error {
    match violation {
        Violation::Duplicate(m) => Error::Duplicate(g.property(m).name),
        Violation::MissingOutput => Error::MissingOutput,
        Violation::BranchArity(name, count, actual) => Error::Arity(name, count, actual),
        Violation::BranchOutput(name, count, actual) => Error::Output(name, count, actual),
        Violation::HostMisplaced
        | Violation::HostIncoherent(_)
        | Violation::Declaration(_)
        | Violation::SingletonSequence
        | Violation::MultipleCollecting
        | Violation::RepeatedCollecting
        | Violation::InvalidMeta
        | Violation::DirectCollector
        | Violation::MetaClause
        | Violation::InvalidAlias(_)
        | Violation::AliasCycle(_) => Error::Illegal(violation),
    }
}

fn refuse(violation: Violation) -> Verdict {
    Verdict::Refused(Failure {
        violation,
        site: None,
    })
}

fn part(entry: Entry) -> Part {
    match entry {
        Entry::Algorithm(id) => Part::Body(id),
        Entry::Expression(n) => Part::Expr(n),
    }
}

fn identified(g: &Graph, access: &[Access], entry: Entry, parents: &[Parent]) -> Verdict {
    if let Some(bad) = provenance::verify(g, parents) {
        return refuse(bad);
    }
    let order = order::declarations(g, part(entry));
    if let Some(conflict) = declarations::conflict(g, access, &order) {
        let site = if conflict.field.rank() < 2
            && let Definition::Alias { target, .. } = g.body(conflict.next).kind
        {
            g.expr(target).site
        } else {
            None
        };
        return Verdict::Refused(Failure {
            violation: Violation::Declaration(conflict),
            site,
        });
    }
    if let Some(m) = order.duplicate {
        return Verdict::Refused(Failure {
            violation: Violation::Duplicate(m),
            site: g.property(m).site,
        });
    }
    validation::check(g, &order, part(entry))
}

/// A parsed program runs as one block expression. Its frame counts.
pub(crate) fn check_root(g: &mut Graph, root: Instance) -> Verdict {
    let program = g.expression(Term::Block(root), None);
    check_program(g, &[], Entry::Expression(program))
}

/// Judge the program again once a loaded clause body has joined it. What
/// has no place in the document stands at the import of the module that
/// writes the clause.
pub(crate) fn check_joined(
    g: &mut Graph,
    root: Instance,
    body: Instance,
    import: Option<Site>,
) -> Verdict {
    let program = g.expression(Term::Block(root), None);
    let verdict = check_program(g, &[], Entry::Expression(program));
    if let Verdict::Structure(_) = verdict
        && let Some(refusal) = preflight::joined(g, Part::Expr(program), body, import)
    {
        return Verdict::Structure(refusal);
    }
    if let Verdict::Refused(failure) = verdict
        && !matches!(failure.site, Some(site) if site.in_document())
    {
        return Verdict::Refused(Failure {
            site: import,
            ..failure
        });
    }
    verdict
}

pub(crate) fn check_program(g: &mut Graph, access: &[Access], entry: Entry) -> Verdict {
    if let Err(failure) =
        preflight::check(g, part(entry), preflight::MAX_DEPTH, Profile::Evaluation)
    {
        return Verdict::Structure(failure);
    }
    let parents = order::parents(g, part(entry));
    if provenance::incoming(g, &parents) {
        return Verdict::Incoming(Violation::HostMisplaced);
    }
    provenance::identify(g, &parents);
    identified(g, access, entry, &parents)
}
