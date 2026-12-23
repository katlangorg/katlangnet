//! Project the [verified execution fragment][law] from clean raw syntax.
//! This traversal never consumes tokens or reinterprets the source. It
//! stops at the first construct needing a later elaborator or evaluator.
//! conformance: empty-literal, fixed-empty-spread-zero-items.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-owner-walk

use crate::raw::{
    Binder, Bundle, Declaration, Document, Form, Grouping, Node, Pattern, Patterns, Tree,
};
use crate::source::{Limit, Span};

pub enum Literal {
    Boolean(bool),
    Empty,
}

pub enum Term {
    Literal(Literal),
    Reference(Span),
    Nullary(Span),
}

pub struct Expression {
    pub term: Term,
    pub span: Span,
}

pub struct Parameter {
    pub name: Span,
    pub collecting: bool,
}

pub struct Argument {
    pub expression: Expression,
    pub spread: bool,
}

pub struct Application {
    pub name: Span,
    pub parameters: Vec<Parameter>,
    pub body: Expression,
    pub callee: Span,
    pub site: Span,
    pub arguments: Vec<Argument>,
}

pub enum Worksheet {
    Literal(Literal),
    Application(Application),
}

fn expression(tree: &Tree, node: Node, argument: bool) -> Result<Expression, Limit> {
    let expr = tree.expr(node);
    let Some(span) = expr.written else {
        return Err(Limit::Syntax);
    };
    let term = match expr.form {
        Form::Boolean(b) => Term::Literal(Literal::Boolean(b)),
        Form::Empty => Term::Literal(Literal::Empty),
        Form::Resolve(name) => {
            if argument {
                return Err(Limit::Binding);
            }
            Term::Reference(name)
        }
        Form::Call(callee, bundle) => {
            if !argument {
                return Err(Limit::BodyCall);
            }
            if tree.size(bundle) != 0 {
                return Err(Limit::NestedCall);
            }
            let Form::Resolve(name) = tree.expr(callee).form else {
                return Err(Limit::Binding);
            };
            Term::Nullary(name)
        }
        Form::Number(_)
        | Form::Text { .. }
        | Form::Load
        | Form::Placeholder
        | Form::Grace(..)
        | Form::Block(_)
        | Form::Capture(_)
        | Form::List(_)
        | Form::Dot { .. }
        | Form::Select(..)
        | Form::Spread(..)
        | Form::Unary(..)
        | Form::Binary(..)
        | Form::Comparison(..) => return Err(Limit::Syntax),
    };
    Ok(Expression { term, span })
}

fn parameters(tree: &Tree, id: Patterns) -> Result<Vec<Parameter>, Limit> {
    let mut result = Vec::new();
    for p in tree.pattern_list(id) {
        let Pattern::Bind(b) = p else {
            return Err(Limit::Syntax);
        };
        let collecting = match b.binder {
            Binder::Meta => return Err(Limit::Syntax),
            Binder::Fixed => false,
            Binder::Collect(_) => true,
        };
        result.push(Parameter {
            name: b.name,
            collecting,
        });
    }
    Ok(result)
}

fn arguments(tree: &Tree, bundle: Bundle) -> Result<Vec<Argument>, Limit> {
    let mut result = Vec::new();
    let mut i = 0usize;
    loop {
        let Some(n) = tree.item(bundle, i) else {
            return Ok(result);
        };
        let (node, spread) = if let Form::Spread(child, _) = tree.expr(n).form {
            (child, true)
        } else {
            (n, false)
        };
        let expression = supported!(expression(tree, node, true));
        result.push(Argument { expression, spread });
        i = i.saturating_add(1);
    }
}

fn application(tree: &Tree, decl: Declaration, call: Node) -> Result<Worksheet, Limit> {
    let Declaration::Clauses(id) = decl else {
        return Err(Limit::Syntax);
    };
    let Some(group) = tree.groups.get(id.0) else {
        return Err(Limit::Invariant);
    };
    if !matches!(group.grouping, Grouping::Ordinary) || group.marker.is_some() {
        return Err(Limit::Syntax);
    }
    #[expect(
        clippy::get_first,
        reason = "the pinned extraction models slice.get, not slice.first"
    )]
    let Some(branch) = group.branches.get(0) else {
        return Err(Limit::Invariant);
    };
    let body = tree.scope(branch.body);
    if body.written_block || tree.declares(branch.body) {
        return Err(Limit::Syntax);
    }
    let Some(item) = tree.only(body.output) else {
        return Err(Limit::Syntax);
    };
    let expr = tree.expr(call);
    let (Form::Call(callee_node, bundle), Some(site)) = (expr.form, expr.span) else {
        return Err(Limit::Syntax);
    };
    let Form::Resolve(callee) = tree.expr(callee_node).form else {
        return Err(Limit::Binding);
    };
    let name = branch.name;
    let parameters = supported!(parameters(tree, branch.parameters));
    let body = supported!(expression(tree, item, false));
    let arguments = supported!(arguments(tree, bundle));
    Ok(Worksheet::Application(Application {
        name,
        parameters,
        body,
        callee,
        site,
        arguments,
    }))
}

pub(crate) fn project(document: &Document) -> Result<Worksheet, Limit> {
    let tree = &document.tree;
    let Some(root) = document.root else {
        return Err(Limit::Invariant);
    };
    let scope = tree.scope(root);
    if tree.size(scope.opens) != 0 || scope.declarations.len() > 1 {
        return Err(Limit::Syntax);
    }
    let Some(row) = tree.only(scope.output) else {
        return Err(Limit::Syntax);
    };
    #[expect(
        clippy::get_first,
        reason = "the pinned extraction models slice.get, not slice.first"
    )]
    if let Some(&declaration) = scope.declarations.get(0) {
        return application(tree, declaration, row);
    }
    match tree.expr(row).form {
        Form::Empty => Ok(Worksheet::Literal(Literal::Empty)),
        Form::Boolean(b) => Ok(Worksheet::Literal(Literal::Boolean(b))),
        Form::Number(_)
        | Form::Text { .. }
        | Form::Resolve(_)
        | Form::Call(..)
        | Form::Load
        | Form::Placeholder
        | Form::Grace(..)
        | Form::Block(_)
        | Form::Capture(_)
        | Form::List(_)
        | Form::Dot { .. }
        | Form::Select(..)
        | Form::Spread(..)
        | Form::Unary(..)
        | Form::Binary(..)
        | Form::Comparison(..) => Err(Limit::Syntax),
    }
}
