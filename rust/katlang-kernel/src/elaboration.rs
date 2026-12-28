//! Resolve one closed [explicit signature][law] and its calls. The reference
//! in a body designates a parameter by position, even when it shadows the
//! declaration. Argument calls and the root call resolve in the root scope.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-owner-walk

use crate::binder::{Layout, LayoutError, PatternKind};
use crate::diagnostics::{Issue, Problem};
use crate::lexer::Kind;
use crate::raw::Document;
use crate::source::{Limit, Span, same, setting};
use crate::syntax::{Application, Argument, Literal, Parameter, Term, Worksheet, project};

pub enum Body {
    Constant(Literal),
    Parameter(usize),
}

pub struct Procedure {
    pub name: Span,
    pub parameters: Vec<Parameter>,
    pub collecting: bool,
    pub(crate) tags: Vec<PatternKind>,
    pub(crate) body: Body,
}

pub enum Diagnostic {
    UnexpectedToken(Span),
    InvalidCollectingBinding(Span),
    Source(Box<Document>),
}

pub(crate) enum Program {
    Literal(Literal),
    Call(Procedure, Span, Vec<Argument>),
}

fn tag(parameter: &Parameter) -> PatternKind {
    if parameter.collecting {
        PatternKind::Collecting
    } else {
        PatternKind::Normal
    }
}

fn lookup(text: &[u16], params: &[Parameter], id: &Span) -> Option<usize> {
    for (index, parameter) in params.iter().enumerate() {
        if same(text, &parameter.name, id) {
            return Some(index);
        }
    }
    None
}

fn signature(text: &[u16], params: &[Parameter]) -> Result<Vec<PatternKind>, Limit> {
    let mut tags = Vec::new();
    for (i, parameter) in params.iter().enumerate() {
        let Some(before) = params.get(0..i) else {
            return Err(Limit::Invariant);
        };
        if lookup(text, before, &parameter.name).is_some() {
            return Err(Limit::Repeated);
        }
        tags.push(tag(parameter));
    }
    Ok(tags)
}

fn resolve(text: &[u16], params: &[Parameter], term: Term) -> Result<Body, Limit> {
    match term {
        Term::Literal(literal) => Ok(Body::Constant(literal)),
        Term::Reference(id) => match lookup(text, params, &id) {
            Some(position) => Ok(Body::Parameter(position)),
            None => Err(Limit::Binding),
        },
        Term::Nullary(_) => Err(Limit::Syntax),
    }
}

fn check_calls(text: &[u16], name: &Span, args: &[Argument]) -> bool {
    for arg in args {
        match &arg.expression.term {
            Term::Literal(_) => {}
            Term::Reference(_) => return false,
            Term::Nullary(id) => {
                if !same(text, name, id) {
                    return false;
                }
            }
        }
    }
    true
}

fn application(text: &[u16], tree: Application) -> Result<Program, Limit> {
    let Application {
        name,
        parameters,
        body,
        callee,
        site,
        arguments,
    } = tree;
    if setting(text, &name) || !same(text, &name, &callee) || !check_calls(text, &name, &arguments)
    {
        return Err(Limit::Binding);
    }
    let tags = supported!(signature(text, &parameters));
    let resolved = supported!(resolve(text, &parameters, body.term));
    let layout = match Layout::new(&tags) {
        Ok(value) => value,
        Err(LayoutError::MultipleCollectors) => return Err(Limit::Invariant),
    };
    let collecting = layout.minimum() != parameters.len();
    let procedure = Procedure {
        name,
        parameters,
        collecting,
        tags,
        body: resolved,
    };
    Ok(Program::Call(procedure, site, arguments))
}

/// Preserve the original compact single-error interface for its two
/// diagnosed forms. Every other refusal keeps the full ordered record.
pub fn refusal(document: Document) -> Diagnostic {
    #[expect(
        clippy::get_first,
        reason = "the pinned extraction models slice.get, not slice.first"
    )]
    if document.diagnostics.dropped.is_none()
        && document.diagnostics.prefix.len() == 1
        && let Some(d) = document.diagnostics.prefix.get(0)
        && let Some(span) = d.location
    {
        if matches!(d.issue, Issue::Syntax(Problem::Unexpected(Kind::RParen))) {
            return Diagnostic::UnexpectedToken(span);
        }
        if matches!(d.issue, Issue::Syntax(Problem::MultipleCollectors)) {
            return Diagnostic::InvalidCollectingBinding(span);
        }
    }
    Diagnostic::Source(Box::new(document))
}

/// The body to execute reads the parameter that the analysis resolved.
fn agrees(program: &Program, resolved: Option<usize>) -> bool {
    let Program::Call(procedure, _, _) = program else {
        return true;
    };
    match (&procedure.body, resolved) {
        (Body::Constant(_), None) => true,
        (Body::Parameter(position), Some(i)) => *position == i,
        (Body::Constant(_), Some(_)) | (Body::Parameter(_), None) => false,
    }
}

/// The grammar limits the existing execution fragment. Every accepted
/// call is assembled from the actual admitted body and resolved slots.
pub(crate) fn elaborate(
    text: &[u16],
    analysis: &crate::Analysis,
    id: crate::graph::Instance,
) -> Result<Program, Limit> {
    if text.len() > 4096 {
        return Err(Limit::Length);
    }
    let shape = supported!(project(&analysis.document));
    let worksheet = supported!(crate::projection::published(analysis, id, &shape));
    let program = match worksheet {
        Worksheet::Literal(literal) => Program::Literal(literal),
        Worksheet::Application(tree) => supported!(application(text, tree)),
    };
    if agrees(&program, crate::projection::binding(&analysis.program, id)) {
        Ok(program)
    } else {
        Err(Limit::Binding)
    }
}
