//! Render the [selected signature diagnostics][law] at the public boundary.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#recursive-parameter-inference-x-04-plain-a-agree-r1-origins-owner-direction-2026-11-05

mod detection;
mod exposure;
mod formation;
mod forward;
mod forwarded;
mod limits;
mod loading;
#[cfg(test)]
#[path = "../tests/semantic/observer.rs"]
mod semantic_tests;
mod suggestions;
mod validation;

use crate::{DiagnosticCode as Code, Notice, Phase, Severity, diagnostic, frontend};
use katlang_kernel::{
    Analysis,
    budget::Stop,
    graph::{Name, Node, Spelling, Term, Unit},
    reports::{Reason, detection::Issue, validation::Problem},
    scope::Ingress,
    signature::{Key, Outcome},
    source::Limit,
};
use std::collections::BTreeSet;

fn lines(first: String, second: String) -> String {
    let separator = if cfg!(windows) { "\r\n" } else { "\n" };
    format!("{first}{separator}{second}")
}

fn word(a: &Analysis, n: Name) -> Result<String, Limit> {
    match a.program.names.words.get(n.0).ok_or(Limit::Invariant)? {
        Spelling::Text(s) => String::from_utf16(s).or(Err(Limit::Invariant)),
        Spelling::Holder(_, i) => Ok(format!("$deconstruct${i}")),
        Spelling::Hole(_, _) => Ok(String::new()),
    }
}

/// The full path to a failed member. The diagnostic determines which
/// parts of its description carry their own length limit.
fn path_name(a: &Analysis, mut at: Node, opening: bool) -> Result<String, Limit> {
    let mut parts = Vec::new();
    loop {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "a refused read is a path from a name or a block"
        )]
        match a.program.expr(at).term {
            Term::Read(name) | Term::Parameter(name) => {
                parts.push(word(a, name)?);
                break;
            }
            Term::Dot {
                receiver, member, ..
            } => {
                parts.push(word(a, member)?);
                at = receiver;
            }
            Term::Block(_) => {
                parts.push(if opening { "{ … }" } else { "{...}" }.to_owned());
                break;
            }
            _ => return Err(Limit::Invariant),
        }
    }
    parts.reverse();
    Ok(parts.join("."))
}

// Committed reports keep their own equation and refusal indices even
// when a later pending clause prevents publication of the selection.
fn name(a: &Analysis, k: Key) -> Result<String, Limit> {
    match a.scopes.level(a.selection.system.equation(k).owner).ingress {
        Some(Ingress::Member(m)) => word(a, a.program.property(m).name),
        Some(Ingress::Root) => Ok("<root>".to_owned()),
        _ => Ok("<anonymous>".to_owned()),
    }
}

fn quoted(names: &[String]) -> String {
    let mut list = String::new();
    for (i, n) in names.iter().enumerate() {
        if i != 0 {
            list.push_str(if names.len() == 2 {
                " and "
            } else if i.saturating_add(1) == names.len() {
                ", and "
            } else {
                ", "
            });
        }
        list.push('\'');
        list.push_str(n);
        list.push('\'');
        if list.len() > 2048 {
            break;
        }
    }
    detection::bounded(&list)
}

fn selection(a: &Analysis, index: usize, k: Key) -> Result<String, Limit> {
    let group = a.selection.refusals.get(index).ok_or(Limit::Invariant)?;
    let owner = detection::bounded(&name(a, k)?);
    let mut names = Vec::new();
    let mut seen = BTreeSet::new();
    for &body in &group.equations {
        let text = name(a, body)?;
        if seen.insert(text.clone()) {
            names.push(text);
        }
    }
    let mut links = Vec::new();
    seen.clear();
    for &body in &group.links {
        let text = name(a, body)?;
        if seen.insert(text.clone()) {
            links.push(text);
        }
    }
    let list = quoted(&names);
    let references = match links.len() {
        0 => format!("references among {list}"),
        1 => format!("reference {}", quoted(&links)),
        _ => format!("references {}", quoted(&links)),
    };
    let advice = "Declare the parameters explicitly or remove the circular dependency.";
    let why = match group.outcome {
        Outcome::NonSettling => {
            let (action, call) = if names.len() == 1 {
                (
                    "uses itself by name in a formula, and completing its",
                    "call with its",
                )
            } else {
                (
                    "use one another by name in formulas, and completing their",
                    "calls with their",
                )
            };
            format!(
                "they depend on themselves and recursive inference does not settle: {list} {action} parameters keeps returning to an earlier signature. Declare the parameters explicitly, or write the {call} arguments."
            )
        }
        Outcome::Ambiguous => format!(
            "the .Algorithm {references} can be read in more than one consistent way. {advice}"
        ),
        Outcome::UngroundedOnly => format!(
            "every consistent reading of the .Algorithm {references} supports only itself: it holds only because of the parameters it would give. {advice}"
        ),
        Outcome::Undetermined => format!(
            "deciding the .Algorithm {references} depends on a recursive inference that does not settle. {advice}"
        ),
        Outcome::Contradiction => {
            let (subject, object) = if links.len() == 1 {
                ("it is a calculation", "it")
            } else {
                ("they are calculations", "them")
            };
            format!(
                "no consistent reading of the .Algorithm {references} exists: whether {subject} depends on the parameters this inference would give {object}. {advice}"
            )
        }
    };
    Ok(format!(
        "Cannot infer parameters for '{owner}' because {why}"
    ))
}

/// The module that owns a reported body. An anonymous block has no
/// declaration site. Its enclosing expression still identifies the unit.
/// Only the import can supply a position in the caller's document.
fn loaded(a: &Analysis, reason: Reason) -> Option<Unit> {
    let id = if let Reason::Invalid(Problem::EmptyOutput(id))
    | Reason::Detection(Issue::Circular(id)) = reason
    {
        id
    } else if let Reason::Selection(_, k) = reason {
        a.selection.system.equation(k).owner
    } else {
        return None;
    };
    let unit = a.program.body(id).module.or_else(|| {
        let n = match a.scopes.level(id).ingress {
            Some(Ingress::Inline(n) | Ingress::Block(n)) => n,
            None
            | Some(
                Ingress::Root
                | Ingress::Arm(..)
                | Ingress::Member(_)
                | Ingress::Math
                | Ingress::Prelude,
            ) => return None,
        };
        a.program.expr(n).extent.map(|s| s.unit)
    });
    unit.filter(|unit| unit.0 != 0)
}

/// The module that writes the selected clause. A report about the clause
/// itself has no place in the text, so it stands at the import.
fn author(a: &Analysis, reason: Reason) -> Option<Unit> {
    if matches!(
        reason,
        Reason::Loading(_)
            | Reason::AggregateRoot(..)
            | Reason::Unavailable
            | Reason::Structure(_)
            | Reason::StaticLimit
            | Reason::Unconfirmed(_)
    ) {
        return None;
    }
    let Some(Ingress::Arm(family, i)) = a.scopes.level(a.clause?).ingress else {
        return None;
    };
    let head = a.program.body(family).arms.get(i)?.head?;
    Some(head.unit).filter(|unit| unit.0 != 0)
}

pub(crate) fn notices(a: &Analysis, text: &[u16]) -> Result<Vec<Notice>, Limit> {
    // A broken invariant comes before every notice, so that no full list
    // and no earlier limit can hide it.
    if matches!(a.meter.failure, Some(Stop::Unconfirmed(_))) {
        return Err(Limit::Invariant);
    }
    // A selection lists what it found itself. The syntax of the document
    // was reported before.
    let mut raw = Vec::new();
    let mut marker = None;
    if a.clause.is_none() {
        raw = frontend::present(text, &a.document)?;
        if a.document.diagnostics.dropped.is_some() {
            marker = raw.pop();
        }
    }
    let mut hints = suggestions::Suggestions::default();
    for d in &a.reports.prefix {
        let mut module = None;
        let (phase, code, mut message) = match d.reason {
            Reason::Loading(issue)=>{
                let (code,message)=loading::render(a,issue,&mut module)?;
                (Phase::Loading,code,message)
            }
            Reason::AggregateRoot(n,max)=>(Phase::Loading,Code::AggregateSourceLengthExceeded,loading::root(n,max)),
            Reason::Denied(issue)=>(Phase::Exposure,Code::LocalOnlyProperty,exposure::render(a,issue)?),
            Reason::Forwarded(issue) => (
                Phase::Exposure,
                Code::DeferredBranchForwardsEnclosingParameter,
                forwarded::render(a, issue)?,
            ),
            Reason::Unavailable => (Phase::Loading, Code::LoadElaborationUnavailable,
                "This program uses load, but module elaboration is unavailable in the current parser/run configuration. Provide a downloader/module loader, or remove load usage.".to_owned()),
            Reason::Formation(issue) => {
                let (code,message)=formation::render(a,text,issue)?;
                (Phase::Rewrite,code,message)
            }
            Reason::Invalid(issue) => {
                let (code,message)=validation::render(a,text,issue)?;
                (Phase::Validation,code,message)
            }
            Reason::Detection(issue) => {
                let (code,message)=detection::render(a,text,issue,&mut hints)?;
                (Phase::Detection,code,message)
            }
            Reason::Forward(i, position) => {
                let (code, message) = forward::render(a, i, position)?;
                (Phase::Rewrite, code, message)
            }
            Reason::Selection(i, k) => (
                Phase::Selection,
                Code::SelfDependentInferredParameters,
                selection(a, i, k)?,
            ),
            Reason::Structure(katlang_kernel::preflight::Rejection::Depth(limit,_)) => (
                Phase::Analysis,
                Code::AstDepthLimitExceeded,
                format!("Program structure is too deep to process safely: the structural AST depth \
                limit of {limit} nodes was exceeded. Reduce how deeply parentheses, brackets, \
                braces, calls, operators, and patterns nest inside one expression, or \
                split the program into smaller named properties."),
            ),
            Reason::Structure(katlang_kernel::preflight::Rejection::Cycle(_)) => (
                Phase::Analysis,
                Code::AstCycleDetected,
                "Program structure contains a reference cycle and cannot be processed safely. \
                 KatLang ASTs may share acyclic subtrees, but no node may reach itself through its own children.".to_owned(),
            ),
            Reason::Unconfirmed(_) => return Err(Limit::Invariant),
            Reason::StaticLimit => (
                Phase::Analysis,
                Code::StaticStructureLimitExceeded,
                limits::explain(&a.meter)?,
            ),
        };
        let mut site = d.site;
        let mut origin = loaded(a, d.reason);
        if let Some(s) = site
            && s.unit.0 != 0
        {
            origin = origin.or(Some(s.unit));
        }
        if site.is_none() {
            origin = origin.or(author(a, d.reason));
        }
        if let Some(unit) = origin {
            let record = a.modules.source(unit).ok_or(Limit::Invariant)?;
            site = a.reports.place(d.phase, unit).or(record.site);
            if module.is_none() {
                let url = word(a, record.url)?;
                message = format!("[while loading {}] {message}", loading::shown(&url));
                module = Some(crate::ModuleOrigin {
                    url,
                    span: None,
                    message: None,
                });
            }
        }
        let span = site.map(|s| diagnostic::span(text, s.span)).transpose()?;
        raw.push(Notice {
            module,
            phase,
            severity: frontend::severity(d.severity),
            code,
            span,
            message: frontend::retained(message),
        });
    }
    if let Some(level) = a.reports.dropped {
        let limit = a.document.diagnostics.capacity;
        let plural = if limit == 1 { "" } else { "s" };
        let mut last=marker.take().unwrap_or_else(||Notice{
            module:None,phase:Phase::Retention,severity:Severity::Error,code:Code::DiagnosticCountExceeded,span:None,
            message:format!("Diagnostic limit of {limit} diagnostic{plural} reached: later diagnostics were omitted."),
        });
        last.severity = frontend::severity(level);
        raw.push(last);
    }
    Ok(raw)
}
