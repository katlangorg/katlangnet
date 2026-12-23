//! [Written deconstruction][law]. The holder gets its serial when the
//! entire RHS has been parsed. Each projection keeps a shared receiver,
//! its target index and the exact spans of the name and any collect marker.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#provable-deconstruction-count-mismatches

use super::{BodyStep, Lines, Parser, Place, ScopeState, Step};
use crate::catalog::{Catalog, Key};
use crate::diagnostics::Problem;
use crate::lexer::{self, Kind};
use crate::raw::{Binder, Binding, Bundle, Declaration, Pattern, Patterns, Tree};
use crate::reader::through;
use crate::source::{Offset, Span};

#[derive(Clone, Copy)]
pub(in crate::parser) struct Assignment {
    scope: ScopeState,
    targets: Patterns,
    rows: Bundle,
    begins: bool,
    errors: usize,
    fill: Option<Offset>,
    literals: usize,
}

fn same_fill(a: Option<Offset>, b: Option<Offset>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(l), Some(r)) => l.0 == r.0,
        (None, Some(_)) | (Some(_), None) => false,
    }
}

impl Tree {
    fn binding_at(&self, targets: Patterns, index: usize) -> Binding {
        let Pattern::Bind(b) = self.pattern(targets, index) else {
            unreachable!("invariant: deconstruction declares only binding targets")
        };
        b
    }

    fn target_span(&self, targets: Patterns) -> Span {
        let first = self.binding_at(targets, 0);
        let last = self.binding_at(targets, self.arity(targets).saturating_sub(1));
        let start = match first.binder {
            Binder::Collect(star) => star,
            Binder::Fixed | Binder::Meta => first.name,
        };
        through(start, last.name)
    }
}

impl Parser {
    fn assignment_target(&mut self, text: &[u16]) -> Binding {
        let start = self.input.at;
        let first = self.input.current();
        while self.input.is(Kind::Star) {
            self.input.advance();
        }
        let count = self.input.at.0.saturating_sub(start.0);
        let t = self.input.advance();
        let name = t.span;
        let mut binder = Binder::Fixed;
        if count == 1 {
            if lexer::attached(&first, &t) {
                binder = Binder::Collect(first.span);
            } else {
                self.input
                    .error(Problem::DetachedCollect(name), through(first.span, name));
            }
        } else if count > 1 {
            self.input
                .error(Problem::RepeatedCollect(name), through(first.span, name));
        }
        self.input.binding(text, name);
        if self.input.is(Kind::Star) {
            let marker = self.input.advance();
            while self.input.is(Kind::Star) {
                self.input.advance();
            }
            let span = self.input.from(marker.span);
            self.input.error(Problem::MarkedTarget(name), span);
        }
        Binding { name, binder }
    }

    pub(super) fn assignment(&mut self, text: &[u16], scope: ScopeState) {
        let begins =
            self.input.at.0 == 0 || !self.input.same_line() || self.input.prev().is(Kind::LBrace);
        let errors = self.input.recovery_errors();
        let fill = self.input.fill;
        let targets = self.tree.parameters();
        let first = self.assignment_target(text);
        self.tree.push_pattern(targets, Pattern::Bind(first));
        while self.input.is(Kind::Comma) {
            self.input.advance();
            let b = self.assignment_target(text);
            self.tree.push_pattern(targets, Pattern::Bind(b));
        }
        if matches!(scope.place, Place::Parentheses) {
            let span = self.tree.target_span(targets);
            self.input.error(Problem::DeclarationInGroup, span);
        }
        self.input.expect(Kind::Equals);
        let literals = self.input.recovered_literals;
        let rows = self.tree.bundle();
        self.body(BodyStep::Assignment(Assignment {
            scope,
            targets,
            rows,
            begins,
            errors,
            fill,
            literals,
        }));
        self.expression(Step::List(rows, Lines::One));
    }

    fn recover_targets(&mut self, targets: Patterns) -> bool {
        let count = self.tree.arity(targets);
        let mut first = None;
        let mut excess = false;
        let mut i = 0usize;
        while i < count {
            let mut item = self.tree.binding_at(targets, i);
            if let Binder::Collect(marker) = item.binder {
                if first.is_some() {
                    excess = true;
                    item.binder = Binder::Fixed;
                    self.tree.rebind(targets, i, item);
                } else {
                    first = Some(through(marker, item.name));
                }
            }
            i = i.saturating_add(1);
        }
        if excess && let Some(span) = first {
            self.input
                .error(Problem::MultipleAssignmentCollectors, span);
        }
        first.is_some()
    }

    fn add_targets(&mut self, text: &[u16], table: usize, targets: Patterns) -> bool {
        let mut seen = Catalog::new();
        let mut distinct = true;
        let mut i = 0usize;
        while i < self.tree.arity(targets) {
            let name = self.tree.binding_at(targets, i).name;
            let (_, fresh) = seen.intern(Key::name(text, name));
            distinct &= fresh;
            let id = self.declarations.symbol(table, Key::name(text, name));
            let slot = self.declarations.slot(table, id);
            if slot.property || slot.group.is_some() {
                self.input.error(Problem::Duplicate(name), name);
            }
            slot.property = true;
            i = i.saturating_add(1);
        }
        distinct
    }

    fn as_written(&self, a: Assignment) -> bool {
        let next = self.input.current();
        a.begins
            && a.errors == self.input.recovery_errors()
            && same_fill(a.fill, self.input.fill)
            && a.literals == self.input.recovered_literals
            && (next.is(Kind::EndOfFile)
                || !self.input.same_line()
                || self.input.owed.owns(next.kind))
    }

    pub(super) fn finish_assignment(&mut self, text: &[u16], a: Assignment) {
        let targets = a.targets;
        let collects = self.recover_targets(targets);
        let written = self.as_written(a);
        let distinct = self.add_targets(text, a.scope.table, targets);
        let serial = self.declarations.assignments;
        self.declarations.assignments = serial.saturating_add(1);
        let written_row = self.tree.size(self.tree.scope(a.scope.body).output);
        let body = self.tree.body(a.rows, false);
        self.tree.declare(
            a.scope.body,
            Declaration::Assignment {
                serial,
                written_row,
                targets,
                body,
            },
        );
        if written
            && distinct
            && let Some(actual) = self.tree.captured_count(a.rows)
        {
            let n = self.tree.arity(targets);
            let fixed = if collects { n.saturating_sub(1) } else { n };
            if actual < fixed || (!collects && actual > fixed) {
                let span = self.tree.target_span(targets);
                self.input.warn(
                    Problem::AssignmentCount {
                        targets,
                        fixed,
                        collects,
                        actual,
                    },
                    span,
                );
            }
        }
    }
}
