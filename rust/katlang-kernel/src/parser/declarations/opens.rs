//! [Open targets][law]. A target starts with an atom. The comma, not a
//! plain newline, can continue the list. Normalize every target before
//! checking the innermost receivers. A recovered URL stays a recovered
//! literal even inside the implicit call and cannot request a module.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#the-open-declaration

use super::{BodyStep, Parser, Place, ScopeState, Step};
use crate::diagnostics::Problem;
use crate::layout::{self, Head};
use crate::lexer::Kind;
use crate::parser::grammar::text_form;
use crate::raw::{Bundle, Form, Node};
use crate::source::Span;

#[derive(Clone, Copy)]
pub(in crate::parser) struct OpenList {
    scope: ScopeState,
    start: Span,
    items: Bundle,
}

impl Parser {
    fn starts_target(&self, first: bool) -> bool {
        layout::starts(self.input.current().kind)
            && (!self.input.declares() || (first && matches!(self.input.head(), Head::Binding)))
    }

    fn late_open(&self, scope: ScopeState) -> bool {
        let body = self.tree.scope(scope.body);
        !body.declarations.is_empty()
            || self.tree.size(body.output) != 0
            || !self.declarations.table(scope.table).order.is_empty()
    }

    pub(super) fn begin_open(&mut self, mut scope: ScopeState) {
        if scope.open {
            self.input.here(Problem::DuplicateOpen);
        }
        if self.late_open(scope) {
            self.input.here(Problem::LateOpen);
        }
        scope.open = true;
        self.body(BodyStep::Scope(scope));
        let t = self.input.advance();
        if !self.input.same_line() || !self.starts_target(true) {
            if self.input.stand_in(Some(t.line)).is_none() {
                self.input.error(Problem::MissingOpenTarget, t.span);
            }
            if matches!(scope.place, Place::Parentheses) {
                self.input.error(Problem::OpenInGroup, t.span);
            }
            return;
        }
        let items = self.tree.bundle();
        self.body(BodyStep::Target(OpenList {
            scope,
            start: t.span,
            items,
        }));
    }

    pub(super) fn open_target(&mut self, list: OpenList) {
        self.body(BodyStep::More(list));
        if self.input.is(Kind::StringLiteral) {
            let t = self.input.advance();
            let url = self.tree.emit(text_form(t), Some(t.span), 0);
            let arguments = self.tree.bundle();
            self.tree.put(arguments, url);
            let callee = self.tree.emit(Form::Load, None, 0);
            self.yield_node(Form::Call(callee, arguments), t.span, 0);
        } else {
            self.expression(Step::Expression(0));
        }
    }

    pub(super) fn more_targets(&mut self, text: &[u16], list: OpenList) {
        let n = self.last();
        self.tree.put(list.items, n);
        let t = self.input.current();
        if t.is(Kind::Comma) {
            self.input.advance();
            if self.starts_target(false) {
                self.body(BodyStep::Target(list));
                return;
            }
            if self.input.stand_in(None).is_none() {
                self.input.error(Problem::MissingOpenItem, t.span);
            }
            self.input.own();
        } else if self.input.same_line() && !t.is(Kind::EndOfFile) && !layout::closer(t.kind) {
            if t.is(Kind::Semicolon) {
                self.input.here(Problem::OpenSemicolon);
                self.input.advance();
            } else {
                if self.input.stand_in(None).is_none() {
                    self.input.here(Problem::UnseparatedOpen);
                }
                while self.input.is(Kind::Star) {
                    self.input.advance();
                }
            }
            self.input.own();
        }
        let dest = self.tree.scope(list.scope.body).opens;
        let begin = self.tree.size(dest);
        let mut i = 0usize;
        while let Some(node) = self.tree.item(list.items, i) {
            let target = self.normalize_open(node);
            self.tree.put(dest, target);
            i = i.saturating_add(1);
        }
        let mut j = begin;
        while let Some(node) = self.tree.item(dest, j) {
            self.check_target(text, node);
            j = j.saturating_add(1);
        }
        if matches!(list.scope.place, Place::Parentheses) {
            let span = self.input.from(list.start);
            self.input.error(Problem::OpenInGroup, span);
        }
    }

    fn open_error(&mut self, reason: Problem, node: Node) {
        match self.tree.expr(node).span {
            Some(span) => self.input.error(reason, span),
            None => self.input.here(reason),
        }
    }

    fn ungrace(&mut self, node: Node) -> Node {
        if let Form::Grace(inner, _) = self.tree.expr(node).form {
            self.open_error(Problem::GraceOpen, node);
            return inner;
        }
        node
    }

    fn normalize_open(&mut self, node: Node) -> Node {
        let mut path = Vec::new();
        let mut root = node;
        while let Form::Dot {
            receiver,
            arguments,
            member,
            fallback: _,
        } = self.tree.expr(root).form
        {
            if arguments.is_some() {
                self.open_error(Problem::CallOpen(member), root);
            }
            path.push(root);
            root = receiver;
        }
        let mut target = self.ungrace(root);
        let mut i = path.len();
        while i != 0 {
            i = i.saturating_sub(1);
            let Some(&next) = path.get(i) else {
                unreachable!("invariant: the reverse traversal visits only recorded steps")
            };
            let expr = self.tree.expr(next);
            let Form::Dot {
                receiver: _,
                member,
                arguments: _,
                fallback,
            } = expr.form
            else {
                unreachable!("invariant: only dot steps enter the open path")
            };
            let stripped = self.ungrace(fallback);
            let recovered = Form::Dot {
                receiver: target,
                member,
                arguments: None,
                fallback: stripped,
            };
            // An earlier diagnostic can still quote the written call or
            // Grace markers. Rebuild the recovered path without editing it.
            target = self.tree.emit(recovered, expr.span, expr.chain);
        }
        target
    }

    fn check_target(&mut self, text: &[u16], mut node: Node) {
        while let Form::Dot {
            receiver,
            arguments: None,
            ..
        } = self.tree.expr(node).form
        {
            node = receiver;
        }
        let form = self.tree.expr(node).form;
        if matches!(form, Form::Capture(_)) {
            self.open_error(Problem::CapturedOpen, node);
        } else if !matches!(form, Form::Resolve(_) | Form::Block(_)) && !self.load(text, node) {
            self.open_error(Problem::BadOpen(node), node);
        }
    }
}
