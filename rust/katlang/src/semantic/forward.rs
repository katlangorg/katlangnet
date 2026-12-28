//! [Bare forwarding][law] and formula diagnostics. Rendering consumes
//! the structured decision, including the missing pattern and owner.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#callable-aliases-and-bare-forwarding-forwarding-preserves-bindings-and-structural-kind-fwd-02-septemberoctober-2026

use super::{Analysis, Code, Ingress, Limit, detection::bounded, lines, word};
use katlang_kernel::{
    graph::{Instance, Mode, Node, Pattern, PatternKind, Term},
    rewrite::Problem,
    signature::InvalidFamily,
    structure::{Endpoint, Link},
};

pub(super) fn reference(a: &Analysis, n: Node) -> Result<String, Limit> {
    let mut at = n;
    let mut members = Vec::new();
    let mut shown = None;
    loop {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other head has no name to show"
        )]
        match a.program.expr(at).term {
            Term::Read(name) | Term::Parameter(name) => {
                shown = Some(word(a, name)?);
                break;
            }
            Term::Dot {
                receiver, member, ..
            } => {
                members.push(word(a, member)?);
                at = receiver;
            }
            Term::Grace(inner, ..) => at = inner,
            _ => break,
        }
    }
    // Every member is added to an already bounded path.
    for member in members.iter().rev() {
        shown = Some(bounded(&match shown {
            Some(path) => format!("{path}.{member}"),
            None => member.clone(),
        }));
    }
    Ok(shown.unwrap_or_default())
}

/// The algorithm that a call of this reference invokes.
pub(super) fn callee(a: &Analysis, n: Node) -> Option<Instance> {
    let body = a.program.property(a.declaration(n)?).body;
    match a.facts.summary(body).endpoint {
        Endpoint::Body(id) | Endpoint::Runtime(id) => Some(id),
        Endpoint::Refused => Some(body),
        Endpoint::Pending => None,
    }
}

/// The last written row between a reference and the algorithm it invokes.
fn through(a: &Analysis, n: Node) -> Option<Node> {
    let mut body = a.program.property(a.declaration(n)?).body;
    let mut last = None;
    for _ in &a.facts.summaries {
        let s = a.facts.summary(body);
        let (Link::Target(next), Some(row)) = (s.link, s.row) else {
            break;
        };
        if matches!(s.endpoint, Endpoint::Refused)
            || matches!(s.endpoint, Endpoint::Body(end) if end.0 == body.0)
        {
            break;
        }
        last = Some(row);
        body = next;
    }
    last
}

pub(super) fn label(a: &Analysis, id: Instance) -> Result<String, Limit> {
    match a.scopes.level(id).ingress {
        Some(Ingress::Member(m)) => word(a, a.program.property(m).name),
        Some(Ingress::Root) => Ok("<root>".to_owned()),
        _ => Ok("<anonymous>".to_owned()),
    }
}

pub(super) fn display(a: &Analysis, p: Pattern) -> Result<String, Limit> {
    enum Task {
        Pattern(Pattern),
        Text(&'static str),
    }
    let mut work = vec![Task::Pattern(p)];
    let mut text = String::new();
    while let Some(step) = work.pop() {
        match step {
            Task::Text(s) => text.push_str(s),
            Task::Pattern(pattern) => match pattern.kind {
                PatternKind::Bind(b) => {
                    match b.mode {
                        Mode::Normal => {}
                        Mode::Collecting => text.push('*'),
                        Mode::Meta => text.push_str("meta "),
                    }
                    text.push_str(&word(a, b.name)?);
                }
                PatternKind::List(parts)
                | PatternKind::Unpack(parts)
                | PatternKind::Sequence(parts) => {
                    let (open, close) = if matches!(pattern.kind, PatternKind::Sequence(_)) {
                        ("(", ")")
                    } else {
                        ("[", "]")
                    };
                    text.push_str(open);
                    work.push(Task::Text(close));
                    for (i, &item) in a.program.items(parts).iter().enumerate().rev() {
                        work.push(Task::Pattern(item));
                        if i != 0 {
                            work.push(Task::Text(", "));
                        }
                    }
                }
                PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {
                    return Err(Limit::Invariant);
                }
            },
        }
    }
    Ok(text)
}

fn absent(callee: &str, p: &str, bound: bool, branch: Option<&str>) -> String {
    match (branch, bound) {
        (Some(family), true) => lines(
            format!(
                "'{callee}' is forwarded by name here, but the pattern of conditional branch '{family}' does not bind its parameter '{p}' in that form."
            ),
            format!(
                "Bare forwarding reuses an existing binding only with the same pattern and never reshapes an argument. Bind '{p}' in the branch pattern, or call '{callee}' with explicit arguments."
            ),
        ),
        (Some(family), false) => lines(
            format!(
                "'{callee}' is forwarded by name here, but its parameter '{p}' is not bound by the pattern of conditional branch '{family}'."
            ),
            format!(
                "Bare forwarding reuses an existing binding only under its own name, and conditional branch patterns are closed, so '{p}' is neither renamed nor added. Bind '{p}' in the branch pattern, or call '{callee}' with explicit arguments."
            ),
        ),
        (None, true) => lines(
            format!(
                "'{callee}' is forwarded by name here, but the enclosing explicit parameter list does not declare its parameter '{p}' in that form."
            ),
            format!(
                "Bare forwarding reuses an existing parameter only with the same pattern and never reshapes an argument. Declare the parameter '{p}', or call '{callee}' with explicit arguments."
            ),
        ),
        (None, false) => lines(
            format!(
                "'{callee}' is forwarded by name here, but its parameter '{p}' is not a parameter of the enclosing explicit parameter list."
            ),
            format!(
                "Bare forwarding reuses an existing parameter only under its own name, and explicit parameter lists are closed, so '{p}' is neither renamed nor added. Declare '{p}' in the parameter list, or call '{callee}' with explicit arguments."
            ),
        ),
    }
}

fn explain(a: &Analysis, reason: InvalidFamily) -> Result<String, Limit> {
    Ok(match reason {
        InvalidFamily::Unnamed(i) => format!(
            "no clause binds argument position {} with a plain parameter",
            i.saturating_add(1)
        ),
        InvalidFamily::Disagreement(i, j) => {
            let votes = a
                .selection
                .system
                .conflicts
                .get(j)
                .ok_or(Limit::Invariant)?;
            let names = votes
                .iter()
                .map(|&name| word(a, name))
                .collect::<Result<Vec<_>, Limit>>()?;
            format!(
                "its clauses name argument position {} differently ({})",
                i.saturating_add(1),
                super::quoted(&names)
            )
        }
        InvalidFamily::Repeated(i, j, x) => format!(
            "argument positions {} and {} would both be named {}",
            i.saturating_add(1),
            j.saturating_add(1),
            super::quoted(&[word(a, x)?])
        ),
    })
}

pub(super) fn render(a: &Analysis, index: usize, position: usize) -> Result<(Code, String), Limit> {
    let issue = a.rewrites.issues.get(index).ok_or(Limit::Invariant)?;
    match issue.problem {
        Problem::Unsupplied(d, missing) => {
            if !(missing.first..missing.end).contains(&position) {
                return Err(Limit::Invariant);
            }
            let v = a
                .rewrites
                .omission(&a.scopes, issue.owner, position)
                .ok_or(Limit::Invariant)?;
            let (i, bound) = (v.parameter, v.bound);
            let p = *a.program.items(d.patterns).get(i).ok_or(Limit::Invariant)?;
            let family = if let Some(Ingress::Arm(id, _)) = a.scopes.level(issue.owner).ingress {
                Some(bounded(&label(a, id)?))
            } else {
                None
            };
            Ok((
                Code::UnforwardableParameter,
                absent(
                    &bounded(&reference(a, d.reference)?),
                    &bounded(&display(a, p)?),
                    bound,
                    family.as_deref(),
                ),
            ))
        }
        Problem::Family(n, _, why, closed) => {
            let written = reference(a, n)?;
            let name = match through(a, n) {
                Some(row) => reference(a, row)?,
                None => written.clone(),
            };
            let same = name == written;
            let written = bounded(&written);
            let name = bounded(&name);
            let subject = if same {
                format!("clause family '{name}'")
            } else {
                format!("'{written}', an alias of clause family '{name}',")
            };
            let reason = explain(a, why)?;
            if closed {
                Ok((
                    Code::UnforwardableCallable,
                    lines(
                        format!(
                            "'{written}' is forwarded by name here, but {subject} has no parameter names to forward by: {reason}."
                        ),
                        format!(
                            "Bare forwarding supplies a callable's parameters from existing bindings of the same names, and literal, structural and binderless clause patterns name nothing. Call '{written}' with explicit arguments."
                        ),
                    ),
                ))
            } else {
                Ok((
                    Code::UnliftableClauseFamily,
                    lines(
                        format!(
                            "'{written}' is used as a value here, but {subject} has no formula-lifting signature: {reason}."
                        ),
                        format!(
                            "Formula lifting forwards arguments by parameter name, and literal, structural and binderless clause patterns name nothing. Call '{written}' with explicit arguments, or bind that position with one plain parameter name in the clauses that bind it."
                        ),
                    ),
                ))
            }
        }
    }
}
