//! [Raw structural budget][law]. This is the fully recursive reference
//! profile. Each block and expression has weight one, except captures,
//! calls and argument-bearing dot calls, which have weight two. Output
//! bundles have weight zero. Retain the nearest enclosing source span.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets

#![warn(clippy::arithmetic_side_effects)]

use super::Parser;
use crate::diagnostics::{Issue, Problem, Severity};
use crate::raw::{Body, Bundle, Declaration, Form, Group, Grouping, Node, Pattern, Patterns, Tree};
use crate::source::Span;

#[derive(Clone, Copy)]
enum Part {
    Body(Body),
    Group(Group),
    Expression(Node),
    Parameters(Patterns),
    ConditionalHead(Patterns),
    /// Every generated deconstruction helper shares one nonempty
    /// unpacking pattern. The deepest path through it costs seven.
    Projections,
}

#[derive(Clone, Copy)]
struct Path {
    depth: usize,
    nearest: Option<Span>,
}

impl Path {
    fn plus(self, cost: usize) -> Self {
        Self {
            depth: self.depth.saturating_add(cost),
            nearest: self.nearest,
        }
    }
}

struct Work {
    tasks: Vec<(Path, Part)>,
    pending: usize,
    height: usize,
    missing: Vec<Span>,
}

impl Work {
    fn push(&mut self, path: Path, part: Part) {
        if let Some(slot) = self.tasks.get_mut(self.pending) {
            *slot = (path, part);
        } else {
            self.tasks.push((path, part));
        }
        self.pending = self.pending.saturating_add(1);
    }

    fn pop(&mut self) -> Option<(Path, Part)> {
        if self.pending == 0 {
            return None;
        }
        self.pending = self.pending.saturating_sub(1);
        let Some(&v) = self.tasks.get(self.pending) else {
            unreachable!("invariant: the traversal visits a scheduled child")
        };
        Some(v)
    }

    fn rows(&mut self, tree: &Tree, path: Path, items: Bundle) {
        let mut i = tree.size(items);
        while i > 0 {
            i = i.saturating_sub(1);
            if let Some(n) = tree.item(items, i) {
                self.push(path, Part::Expression(n));
            }
        }
    }

    fn body(&mut self, tree: &Tree, path: Path, body: Body) {
        let scope = tree.scope(body);
        self.rows(tree, path, scope.output);
        let mut i = scope.declarations.len();
        while i != 0 {
            i = i.saturating_sub(1);
            let Some(&declaration) = scope.declarations.get(i) else {
                unreachable!("invariant: a declaration of this scope")
            };
            match declaration {
                Declaration::Property { body: inner, .. } => self.push(path, Part::Body(inner)),
                Declaration::Assignment { body: source, .. } => {
                    self.push(path, Part::Projections);
                    self.push(path, Part::Body(source));
                }
                Declaration::Clauses(id) => self.push(path, Part::Group(id)),
            }
        }
        self.rows(tree, path, scope.opens);
    }

    fn group(&mut self, machine: &Parser, path: Path, id: Group) {
        let tree = &machine.tree;
        let group = tree.clauses(id);
        match group.grouping {
            Grouping::Ordinary => {
                let b = tree.branch(id, 0);
                if tree.arity(b.parameters) > 0 && tree.size(tree.scope(b.body).output) == 0 {
                    self.missing.push(machine.declarations.anchor(id, b.name));
                }
                self.push(path, Part::Parameters(b.parameters));
                self.body(tree, path, b.body);
            }
            Grouping::Conditional => {
                let mut i = group.branches.len();
                while i != 0 {
                    i = i.saturating_sub(1);
                    let b = tree.branch(id, i);
                    self.push(path, Part::Body(b.body));
                    self.push(path, Part::ConditionalHead(b.parameters));
                }
            }
        }
    }

    fn parameters(&mut self, tree: &Tree, path: Path, items: Patterns) {
        let mut i = tree.arity(items);
        while i > 0 {
            i = i.saturating_sub(1);
            if let Pattern::List(inner, _) | Pattern::Sequence(inner, _) = tree.pattern(items, i) {
                self.push(path, Part::Parameters(inner));
            }
        }
    }

    fn expression(&mut self, tree: &Tree, path: Path, n: Node) {
        match tree.expr(n).form {
            Form::Block(body) => self.push(path, Part::Body(body)),
            Form::Grace(inner, _) | Form::Unary(_, inner) | Form::Spread(inner, _) => {
                self.push(path, Part::Expression(inner))
            }
            Form::Binary(_, left, right) => {
                self.push(path, Part::Expression(right));
                self.push(path, Part::Expression(left));
            }
            Form::Comparison(first, id) => {
                let Some(links) = tree.links.get(id.0) else {
                    unreachable!("invariant: a comparison retains its links")
                };
                let mut i = links.len();
                while i > 0 {
                    i = i.saturating_sub(1);
                    if let Some(link) = links.get(i) {
                        self.push(path, Part::Expression(link.operand));
                    }
                }
                self.push(path, Part::Expression(first));
            }
            Form::Select(target, items) | Form::Call(target, items) => {
                self.rows(tree, path, items);
                self.push(path, Part::Expression(target));
            }
            Form::List(items) | Form::Capture(items) => self.rows(tree, path, items),
            Form::Dot {
                receiver,
                fallback,
                arguments,
                member: _,
            } => {
                if let Some(items) = arguments {
                    self.rows(tree, path, items);
                }
                self.push(path, Part::Expression(fallback));
                self.push(path, Part::Expression(receiver));
            }
            Form::Number(_)
            | Form::Boolean(_)
            | Form::Text { .. }
            | Form::Resolve(_)
            | Form::Load
            | Form::Empty
            | Form::Placeholder => {}
        }
    }

    fn children(&mut self, machine: &Parser, path: Path, part: Part) {
        let tree = &machine.tree;
        match part {
            Part::Body(body) => self.body(tree, path, body),
            Part::Group(id) => self.group(machine, path, id),
            Part::Expression(n) => self.expression(tree, path, n),
            Part::Parameters(items) => self.parameters(tree, path, items),
            Part::ConditionalHead(items) => self.push(path, Part::Parameters(items)),
            Part::Projections => {}
        }
    }
}

fn descend(tree: &Tree, mut path: Path, part: Part) -> Path {
    match part {
        Part::Expression(n) => {
            let expr = tree.expr(n);
            if expr.span.is_some() {
                path.nearest = expr.span;
            }
            if matches!(
                expr.form,
                Form::Capture(_)
                    | Form::Call(..)
                    | Form::Dot {
                        arguments: Some(_),
                        ..
                    }
            ) {
                path.plus(2)
            } else {
                path.plus(1)
            }
        }
        Part::Body(_) | Part::Group(_) => path.plus(1),
        Part::Parameters(items) => {
            if tree.arity(items) == 0 {
                path
            } else {
                path.plus(1)
            }
        }
        Part::ConditionalHead(items) => {
            if tree.arity(items) == 1
                && !matches!(
                    tree.pattern(items, 0),
                    Pattern::Sequence(..) | Pattern::List(..)
                )
            {
                path
            } else {
                path.plus(1)
            }
        }
        Part::Projections => path.plus(7),
    }
}

impl Parser {
    pub(super) fn preflight(&mut self, root: Body) -> Option<usize> {
        let mut work = Work {
            tasks: Vec::new(),
            pending: 0,
            height: 0,
            missing: Vec::new(),
        };
        work.push(
            Path {
                depth: 0,
                nearest: None,
            },
            Part::Body(root),
        );
        loop {
            let Some((parent, part)) = work.pop() else {
                for &span in work.missing.iter() {
                    self.input.error(Problem::MissingOutput, span);
                }
                return Some(work.height);
            };
            let path = descend(&self.tree, parent, part);
            if path.depth > 640 {
                self.input.notes.report(
                    Issue::Syntax(Problem::Structure),
                    Severity::Error,
                    path.nearest,
                );
                return None;
            }
            if path.depth > work.height {
                work.height = path.depth;
            }
            work.children(self, path, part);
        }
    }
}
