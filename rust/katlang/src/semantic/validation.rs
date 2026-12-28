//! Messages for [late validation][law]. The kernel supplies the selected
//! declaration or the first failed edge, with the original occurrence.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#static-open-target-validity-audit-8

use super::{
    Analysis, Code, Limit,
    detection::{bounded, written},
    diagnostic, forward, path_name, quoted, word,
};
use katlang_kernel::{
    graph::{Definition, Instance, Node, PatternKind},
    reports::validation::{Failure, Problem},
};

/// The names of a provider's parameters. At most 512 captures are read.
/// A written list is quoted from the program itself, so its recovery
/// binders and the declarations of an imported module have no name here.
/// A function of the prelude has no written list.
fn bindings(a: &Analysis, id: Instance) -> Result<String, Limit> {
    let b = a.program.body(id);
    let mut list = Vec::new();
    let mut seen = 0usize;
    if matches!(
        b.kind,
        Definition::Written | Definition::Inferred | Definition::Native(_)
    ) {
        let mut work = vec![(b.parameters, 0usize)];
        while seen < 512
            && let Some((ps, i)) = work.pop()
        {
            if let Some(p) = a.program.items(ps).get(i) {
                work.push((ps, i.saturating_add(1)));
                match p.kind {
                    PatternKind::Bind(c) => {
                        seen = seen.saturating_add(1);
                        let quoted = !matches!(b.kind, Definition::Written)
                            || matches!(p.written, Some(s) if s.unit.0 == a.region.unit.0);
                        if quoted && !c.hole {
                            list.push(word(a, c.name)?);
                        }
                    }
                    PatternKind::Sequence(v) | PatternKind::Unpack(v) | PatternKind::List(v) => {
                        work.push((v, 0))
                    }
                    PatternKind::Number(_) | PatternKind::Text(_) | PatternKind::Boolean(_) => {}
                }
            }
        }
    }
    Ok(bounded(&list.join(", ")))
}

fn open(a: &Analysis, text: &[u16], n: Node, problem: Failure) -> Result<(Code, String), Limit> {
    let target = written(a, text, n, false)?;
    let prefix = format!("'{target}' cannot be opened because");
    let illegal = Code::IllegalInOpen;
    let message = match problem {
        Failure::Builtin(head) => {
            let shown = written(a, text, head, false)?;
            return Ok((
                illegal,
                format!(
                    "'{shown}' cannot be opened because it is a builtin callable; open imports only an algorithm that needs no call."
                ),
            ));
        }
        Failure::Family => {
            return Ok((
                illegal,
                format!("{prefix} it is a clause family, not a namespace."),
            ));
        }
        Failure::Parameters(id) => {
            let names = bindings(a, id)?;
            let info = if names.is_empty() {
                String::new()
            } else {
                format!(" (found: {names})")
            };
            return Ok((
                illegal,
                format!(
                    "{prefix} open providers must have an empty effective parameter list{info}."
                ),
            ));
        }
        Failure::Unknown(name) => format!(
            "{prefix} no property named '{}' is visible here; the first name of an open target resolves through the enclosing declarations and the prelude, never through another open.",
            word(a, name)?
        ),
        Failure::Private(edge, name) => format!(
            "{prefix} property '{}' of '{}' is not public; an open path selects public members only.",
            word(a, name)?,
            path_name(a, edge, false)?
        ),
        Failure::Missing(edge, name) => format!(
            "{prefix} '{}' has no property named '{}'.",
            path_name(a, edge, false)?,
            word(a, name)?
        ),
        Failure::Branch(edge, name) => format!(
            "{prefix} '{}' is declared only inside a conditional branch of '{}', and a clause family exposes no members.",
            word(a, name)?,
            path_name(a, edge, false)?
        ),
        Failure::Reference(edge) => format!(
            "{prefix} '{}' refers to an algorithm that no enclosing declaration or prelude member provides; the reference of an open target resolves through the enclosing declarations and the prelude, never through another open.",
            path_name(a, edge, false)?
        ),
    };
    Ok((Code::UnresolvedOpenTarget, message))
}

fn empty(a: &Analysis, id: Instance) -> Result<String, Limit> {
    let ps = a.program.items(a.program.body(id).parameters);
    let mut names = Vec::new();
    for &p in ps.iter().take(3) {
        names.push(bounded(&forward::display(a, p)?));
    }
    let list = if ps.len() > 3 {
        let first = names
            .iter()
            .map(|name| format!("'{name}'"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{first}, and {} more", ps.len().saturating_sub(3))
    } else {
        quoted(&names)
    };
    let plural = if ps.len() == 1 { "" } else { "s" };
    Ok(format!(
        "This algorithm takes the implicit parameter{plural} {list} but does not define an output. Implicit parameters are inferred from what an algorithm's definition uses (a name that nothing in scope declares, or an argument that a callable it uses needs), and an algorithm with parameters must define an output. Define an algorithm output, or, if the algorithm is only a container, declare the names its definition uses and call the callables it uses with explicit arguments, so that it takes no parameters."
    ))
}

pub(super) fn render(a: &Analysis, text: &[u16], issue: Problem) -> Result<(Code, String), Limit> {
    match issue {
        Problem::Target(n, why) => open(a, text, n, why),
        Problem::Collision(m, _, parameter) => {
            let name = word(a, a.program.property(m).name)?;
            let mut s = format!(
                "Property '{name}' conflicts with parameter '{name}' in the same or an enclosing algorithm. Rename one of the declarations."
            );
            if let Some(p) = parameter
                && p.unit.0 == a.region.unit.0
            {
                let pos = diagnostic::span(text, p.span)?.start;
                s.push_str(&format!(
                    " The parameter is declared at line {}, column {}.",
                    pos.line, pos.column
                ));
            }
            Ok((Code::ParameterPropertyCollision, s))
        }
        Problem::EmptyOutput(id) => Ok((Code::ExplicitParametersRequireOutput, empty(a, id)?)),
    }
}
