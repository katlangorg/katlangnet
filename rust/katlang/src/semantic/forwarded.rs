//! Messages for a clause that would pass an [enclosing parameter][law] to
//! what its module provides. A message names the call as the program
//! writes it, and shows the same call with its arguments written out.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use super::{Analysis, Limit, forward, quoted, word};
use katlang_kernel::{
    graph::{Node, Rows, Term},
    reports::forwarded::Forwarded,
};

/// A callee that the program writes as a name or as a path from one.
fn callee(a: &Analysis, n: Node) -> Result<Option<String>, Limit> {
    let mut at = n;
    let mut steps = Vec::new();
    loop {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "no other head has a spelling to repeat"
        )]
        match a.program.expr(at).term {
            Term::Read(name) => {
                steps.push(word(a, name)?);
                break;
            }
            Term::Dot {
                receiver, member, ..
            } => {
                steps.push(word(a, member)?);
                at = receiver;
            }
            Term::Grace(inner, ..) => at = inner,
            _ => return Ok(None),
        }
    }
    steps.reverse();
    Ok(Some(steps.join(".")))
}

/// The call with its arguments. An argument that rebuilds a structure has
/// no simple spelling.
fn call(a: &Analysis, path: &str, arguments: Rows) -> Result<Option<String>, Limit> {
    let mut list = Vec::new();
    for &n in a.program.bundle_items(arguments) {
        let (inner, end) = if let Term::Spread(inner, _) = a.program.expr(n).term {
            (inner, "*")
        } else {
            (n, "")
        };
        let Term::Parameter(name) = a.program.expr(inner).term else {
            return Ok(None);
        };
        list.push(format!("{}{end}", word(a, name)?));
    }
    Ok(Some(format!("{path}({})", list.join(", "))))
}

/// Why the clause could not decide earlier what it passes on. None if only
/// a member of the module could make the difference.
fn undecided(a: &Analysis) -> Result<Option<String>, Limit> {
    let mut names = Vec::new();
    for &id in a.undecided().into_iter().flatten() {
        let name = forward::label(a, id)?;
        if !names.contains(&name) {
            names.push(name);
        }
    }
    if names.is_empty() {
        return Ok(None);
    }
    Ok(Some(format!(
        "This branch's implicit arguments could not be resolved before its module was loaded (the parameters of {} cannot be decided without it), so it passes enclosing parameters only explicitly: ",
        quoted(&names)
    )))
}

pub(super) fn render(a: &Analysis, issue: Forwarded) -> Result<String, Limit> {
    let parameter = word(a, issue.name)?;
    let why = undecided(a)?;
    let explicit = "A branch that loads its module on demand passes enclosing parameters to what its module provides only explicitly: ";
    let mut written = None;
    if let Some(i) = issue.call {
        let app = a.rewrites.applications.get(i).ok_or(Limit::Invariant)?;
        if let Some(path) = callee(a, app.demand.reference)? {
            let repair = match call(a, &path, app.arguments)? {
                Some(text) => format!("write {text}."),
                None => format!("pass '{parameter}' to '{path}' as a written argument."),
            };
            written = Some((path, repair));
        }
    }
    Ok(match (written, why) {
        (Some((path, repair)), None) => format!(
            "'{path}' would receive the enclosing parameter '{parameter}' implicitly through a module this branch loads on demand. {explicit}{repair}"
        ),
        (Some((path, repair)), Some(reason)) => format!(
            "'{path}' would receive the enclosing parameter '{parameter}' implicitly. {reason}{repair}"
        ),
        (None, None) => format!(
            "This branch would depend on the enclosing parameter '{parameter}' implicitly through a module it loads on demand. {explicit}pass '{parameter}' as a written argument where the branch uses what its module provides."
        ),
        (None, Some(reason)) => format!(
            "This branch would depend on the enclosing parameter '{parameter}' implicitly. {reason}pass '{parameter}' as a written argument where the branch needs it."
        ),
    })
}
