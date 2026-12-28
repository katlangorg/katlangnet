//! Project the [admitted worksheet][law] to the existing one-row executor.
//! The raw projection supplies the written fragment boundary and identifier
//! spans (a group's extent can surround the name). Values, references,
//! signatures, spreads and the sequence of slots come from the published
//! graph. The selected member and parameter owner must agree at each use.
//! conformance: empty-literal, fixed-empty-spread-zero-items.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-owner-walk

#![warn(clippy::arithmetic_side_effects)]

use crate::Analysis;
use crate::graph::{
    Definition, Graph, Instance, Member, Mode, Node, PatternKind, Rows, Site, Term,
};
use crate::source::{Limit, Span};
use crate::structure::Resolution;
use crate::syntax::{
    Application, Argument, Expression, Literal, Parameter, Term as Written, Worksheet,
};

fn same(site: Option<Site>, span: Span) -> bool {
    if let Some(s) = site {
        return s.in_document() && s.span.start.0 == span.start.0 && s.span.end.0 == span.end.0;
    }
    false
}

fn member(a: &Analysis, callee: Node, expected: Member) -> bool {
    if let Term::Read(name) = a.program.expr(callee).term
        && let Some(n) = a.map.source(callee)
        && let Resolution::Direct(selected) = a.facts.reference(n).resolution
    {
        return selected.0 == expected.0 && a.program.property(selected).name.0 == name.0;
    }
    false
}

fn constant(t: Term, literal: &Literal) -> Result<Literal, Limit> {
    match (t, literal) {
        (Term::Empty, Literal::Empty) => Ok(Literal::Empty),
        (Term::Boolean(value), Literal::Boolean(other)) if value == *other => {
            Ok(Literal::Boolean(value))
        }
        _ => Err(Limit::Syntax),
    }
}

fn expression(
    a: &Analysis,
    m: Member,
    n: Node,
    w: &Expression,
    argument: bool,
) -> Result<Expression, Limit> {
    let e = a.program.expr(n);
    let Some(extent) = e.extent else {
        return Err(Limit::Syntax);
    };
    if !same(e.extent, w.span) {
        return Err(Limit::Syntax);
    }
    let term = match w.term {
        Written::Literal(ref v) => Written::Literal(supported!(constant(e.term, v))),
        Written::Reference(span) => {
            if argument {
                return Err(Limit::Binding);
            }
            let owner = a.program.property(m).body;
            let Term::Parameter(name) = e.term else {
                return Err(Limit::Binding);
            };
            let Some(written) = a.map.source(n) else {
                return Err(Limit::Binding);
            };
            let Resolution::Parameter(selected) = a.facts.reference(written).resolution else {
                return Err(Limit::Binding);
            };
            let Term::Read(original) = a.program.expr(written).term else {
                return Err(Limit::Binding);
            };
            if selected.0 != owner.0
                || original.0 != name.0
                || a.scopes.completed(&a.program, owner, name).is_none()
            {
                return Err(Limit::Binding);
            }
            Written::Reference(span)
        }
        Written::Nullary(span) => {
            if !argument {
                return Err(Limit::BodyCall);
            }
            let Term::Call(target, args) = e.term else {
                return Err(Limit::Syntax);
            };
            if !member(a, target, m) {
                return Err(Limit::Binding);
            }
            if !a.program.bundle_items(args).is_empty() {
                return Err(Limit::NestedCall);
            }
            Written::Nullary(span)
        }
    };
    Ok(Expression {
        term,
        span: extent.span,
    })
}

fn slot(a: &Analysis, m: Member, n: Node, w: &Argument) -> Result<Argument, Limit> {
    let (inner, spread) = if let Term::Spread(child, Some(_)) = a.program.expr(n).term {
        (child, true)
    } else {
        (n, false)
    };
    if spread != w.spread {
        return Err(Limit::Syntax);
    }
    let expression = supported!(expression(a, m, inner, &w.expression, true));
    Ok(Argument { expression, spread })
}

fn supply(a: &Analysis, m: Member, rows: Rows, w: &[Argument]) -> Result<Vec<Argument>, Limit> {
    let mut args = Vec::new();
    let values = a.program.bundle_items(rows);
    if values.len() != w.len() {
        return Err(Limit::Syntax);
    }
    let mut failure = None;
    for (i, &n) in values.iter().enumerate() {
        if failure.is_none() {
            if let Some(arg) = w.get(i) {
                match slot(a, m, n, arg) {
                    Ok(item) => args.push(item),
                    Err(error) => failure = Some(error),
                }
            } else {
                failure = Some(Limit::Invariant);
            }
        }
    }
    if let Some(e) = failure {
        Err(e)
    } else {
        Ok(args)
    }
}

fn parameter(p: crate::graph::Pattern, original: &Parameter) -> Result<Parameter, Limit> {
    let (PatternKind::Bind(b), Some(site)) = (p.kind, p.written) else {
        return Err(Limit::Syntax);
    };
    let collecting = match b.mode {
        Mode::Normal => false,
        Mode::Collecting => true,
        Mode::Meta => return Err(Limit::Syntax),
    };
    if !same(p.written, original.name) || collecting != original.collecting {
        return Err(Limit::Syntax);
    }
    Ok(Parameter {
        name: site.span,
        collecting,
    })
}

fn parameters(g: &Graph, owner: Instance, w: &[Parameter]) -> Result<Vec<Parameter>, Limit> {
    let mut result = Vec::new();
    let actual = g.items(g.body(owner).parameters);
    if actual.len() != w.len() {
        return Err(Limit::Syntax);
    }
    let mut failure = None;
    for (i, &p) in actual.iter().enumerate() {
        if failure.is_none() {
            if let Some(original) = w.get(i) {
                match parameter(p, original) {
                    Ok(item) => result.push(item),
                    Err(error) => failure = Some(error),
                }
            } else {
                failure = Some(Limit::Invariant);
            }
        }
    }
    if let Some(e) = failure {
        Err(e)
    } else {
        Ok(result)
    }
}

fn application(a: &Analysis, m: Member, row: Node, w: &Application) -> Result<Worksheet, Limit> {
    let arena = &a.program;
    let decl = arena.property(m);
    let proc = arena.body(decl.body);
    let Some(name) = decl.site else {
        return Err(Limit::Syntax);
    };
    if !same(decl.site, w.name)
        || !matches!(proc.kind, Definition::Written)
        || proc.pending
        || proc.block
        || !proc.properties.is_empty()
        || !arena.bundle_items(proc.opens).is_empty()
        || decl.marker.is_some()
        || proc.module.is_some()
    {
        return Err(Limit::Syntax);
    }
    let Some(item) = arena.only(proc.output) else {
        return Err(Limit::Syntax);
    };
    let root = arena.expr(row);
    let (Term::Call(callee, args), Some(site)) = (root.term, root.site) else {
        return Err(Limit::Syntax);
    };
    if !same(root.site, w.site) || !member(a, callee, m) {
        return Err(Limit::Binding);
    }
    let head = supported!(parameters(arena, decl.body, &w.parameters));
    let body = supported!(expression(a, m, item, &w.body, false));
    let arguments = supported!(supply(a, m, args, &w.arguments));
    Ok(Worksheet::Application(Application {
        name: name.span,
        parameters: head,
        body,
        callee: w.callee,
        site: site.span,
        arguments,
    }))
}

/// The position of the parameter that the admitted body reads. Its name in
/// the graph decides, not the text of the occurrence.
#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
#[expect(
    clippy::question_mark,
    reason = "K2: propagation stays explicit for the extraction"
)]
pub(crate) fn binding(g: &Graph, id: Instance) -> Option<usize> {
    let Some(&m) = g.body(id).properties.get(0) else {
        return None;
    };
    let owner = g.body(g.property(m).body);
    let Some(row) = g.only(owner.output) else {
        return None;
    };
    let Term::Parameter(name) = g.expr(row).term else {
        return None;
    };
    for (i, p) in g.items(owner.parameters).iter().enumerate() {
        if matches!(p.kind, PatternKind::Bind(b) if b.name.0 == name.0) {
            return Some(i);
        }
    }
    None
}

#[expect(clippy::get_first, reason = "K2: pinned extraction models slice.get")]
pub(crate) fn published(a: &Analysis, id: Instance, shape: &Worksheet) -> Result<Worksheet, Limit> {
    let g = &a.program;
    let root = g.body(id);
    if root.pending
        || !g.bundle_items(root.opens).is_empty()
        || !g.items(root.parameters).is_empty()
    {
        return Err(Limit::Binding);
    }
    let Some(row) = g.only(root.output) else {
        return Err(Limit::Syntax);
    };
    match shape {
        Worksheet::Literal(v) if root.properties.is_empty() => {
            let atom = supported!(constant(g.expr(row).term, v));
            Ok(Worksheet::Literal(atom))
        }
        Worksheet::Application(w) if root.properties.len() == 1 => {
            let Some(&m) = root.properties.get(0) else {
                return Err(Limit::Invariant);
            };
            application(a, m, row, w)
        }
        Worksheet::Literal(_) | Worksheet::Application(_) => Err(Limit::Syntax),
    }
}

#[cfg(test)]
mod tests;
