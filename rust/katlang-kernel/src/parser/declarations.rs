//! [Declaration heads and output lines][law]. Each algorithm body owns
//! its table of declarations. A closing delimiter belongs to its caller.
//! Plain properties precede the families, each in first occurrence order.
//! conformance: owed-closer-recovery-keeps-later-declarations.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#line-rules-and-declaration-heads

#![warn(clippy::arithmetic_side_effects)]

use super::Parser;
use super::expression::{Lines, Step};
use crate::catalog::{Catalog, Key};
use crate::diagnostics::Problem;
use crate::layout::{self, Head, Index};
use crate::lexer::{self, Kind};
use crate::raw::{Body, Bundle, Declaration, Form, Group, Node};
use crate::reader::{spells, through};
use crate::source::Span;

mod assignments;
mod groups;
mod opens;

use assignments::Assignment;
use groups::{Family, HeadStart, Pending};
use opens::OpenList;

#[derive(Clone, Copy)]
enum Place {
    Root,
    Block,
    Parentheses,
}

#[derive(Clone, Copy)]
pub(super) struct ScopeState {
    body: Body,
    table: usize,
    place: Place,
    items: bool,
    open: bool,
}

#[derive(Clone, Copy)]
pub(super) enum BodyStep {
    Scope(ScopeState),
    Property(Body, Span, bool, Option<Span>, Bundle),
    Head(HeadStart),
    Clause(Pending),
    Assignment(Assignment),
    Target(OpenList),
    More(OpenList),
}

struct Symbol {
    property: bool,
    group: Option<Group>,
}

struct Table {
    names: Catalog,
    symbols: Vec<Symbol>,
    order: Vec<Group>,
}

pub(super) struct Declarations {
    tables: Vec<Table>,
    families: Vec<Family>,
    pub(super) holes: usize,
    assignments: usize,
}

impl Declarations {
    pub(super) fn new() -> Self {
        Self {
            tables: Vec::new(),
            families: Vec::new(),
            holes: 0,
            assignments: 0,
        }
    }

    fn table(&self, id: usize) -> &Table {
        let Some(t) = self.tables.get(id) else {
            unreachable!("invariant: the current scope owns its symbol table")
        };
        t
    }

    fn table_mut(&mut self, id: usize) -> &mut Table {
        let Some(t) = self.tables.get_mut(id) else {
            unreachable!("invariant: a declaration's scope was entered before the name")
        };
        t
    }

    fn symbol(&mut self, table: usize, name: Key) -> usize {
        let data = self.table_mut(table);
        let (id, fresh) = data.names.intern(name);
        if fresh {
            data.symbols.push(Symbol {
                property: false,
                group: None,
            });
        }
        id
    }

    fn slot(&mut self, table: usize, id: usize) -> &mut Symbol {
        let Some(s) = self.table_mut(table).symbols.get_mut(id) else {
            unreachable!("invariant: every interned name occupies a slot")
        };
        s
    }
}

impl Parser {
    pub(super) fn start_root(&mut self, body: Body) {
        self.scope(body, Place::Root);
    }

    pub(super) fn start_block(&mut self, body: Body) {
        self.scope(body, Place::Block);
    }

    pub(super) fn start_parentheses(&mut self, body: Body) {
        self.scope(body, Place::Parentheses);
    }

    fn scope(&mut self, body: Body, place: Place) {
        let table = self.declarations.tables.len();
        self.declarations.tables.push(Table {
            names: Catalog::new(),
            symbols: Vec::new(),
            order: Vec::new(),
        });
        self.body(BodyStep::Scope(ScopeState {
            body,
            table,
            place,
            items: false,
            open: false,
        }));
    }

    pub(super) fn parse_body(&mut self, text: &[u16], step: BodyStep) {
        match step {
            BodyStep::Scope(state) => self.row(text, state),
            BodyStep::Property(scope, name, public, marker, rows) => {
                self.property(text, scope, name, public, marker, rows)
            }
            BodyStep::Head(start) => self.finish_head(text, start),
            BodyStep::Clause(pending) => self.finish_clause(pending),
            BodyStep::Assignment(a) => self.finish_assignment(text, a),
            BodyStep::Target(open) => self.open_target(open),
            BodyStep::More(open) => self.more_targets(text, open),
        }
    }

    fn row(&mut self, text: &[u16], mut scope: ScopeState) {
        let t = self.input.current();
        if t.is(Kind::EndOfFile) || (layout::closer(t.kind) && !matches!(scope.place, Place::Root))
        {
            self.complete_groups(scope);
            return;
        }
        if layout::closer(t.kind) {
            self.input.error(Problem::StrayCloser(t.kind), t.span);
            self.input.skip();
            self.body(BodyStep::Scope(scope));
            return;
        }
        if scope.items
            && self.input.same_line()
            && (layout::starts(t.kind) || self.input.declares())
        {
            self.input.unseparated(t, Problem::Unseparated);
        }
        scope.items = true;
        if matches!(self.input.head(), Head::GracedProperty) {
            self.input.advance();
            self.consume_postfix(Kind::Tilde);
            let extent = self.input.from(t.span);
            self.input.error(Problem::GraceOnProperty, extent);
        }
        let h = self.input.head();
        if matches!(h, Head::Open) {
            self.begin_open(scope);
            return;
        }
        self.body(BodyStep::Scope(scope));
        match h {
            Head::Open | Head::GracedProperty => {
                unreachable!("invariant: open and prefix marker runs were consumed")
            }
            Head::PublicOpen => {
                self.input.here(Problem::PublicOpen);
                self.input.skip();
            }
            Head::Property | Head::PublicProperty => {
                let public = matches!(h, Head::PublicProperty);
                self.named(text, scope, public, None);
            }
            Head::Clause(end) | Head::PublicClause(end) => {
                let public = matches!(h, Head::PublicClause(_));
                self.named(text, scope, public, Some(end));
            }
            Head::Reserved(end) => self.reserved_literal(end),
            Head::Binding => self.assignment(text, scope),
            Head::None => {
                let output = self.tree.scope(scope.body).output;
                self.expression(Step::List(output, Lines::Many));
            }
        }
    }

    fn reserved_literal(&mut self, end: Index) {
        if self.input.is(Kind::KeywordPublic) {
            self.input.advance();
        }
        let literal = self.input.current().kind;
        self.input.here(Problem::ReservedBoolean(literal));
        while self.input.at.0 <= end.0 {
            self.input.advance();
        }
        while self.input.is(Kind::Star) {
            self.input.advance();
        }
        if self.input.is(Kind::Equals) {
            self.input.advance();
        }
        self.input.own();
    }

    fn named(&mut self, text: &[u16], scope: ScopeState, public: bool, close: Option<Index>) {
        if public {
            self.input.advance();
        }
        let start = self.input.at;
        let name = self.input.current().span;
        self.input.binding(text, name);
        let id = self.declarations.symbol(scope.table, Key::name(text, name));
        let slot = self.declarations.slot(scope.table, id);
        let duplicate = slot.property || (close.is_none() && slot.group.is_some());
        if close.is_none() {
            slot.property = true;
        }
        if duplicate {
            self.input.error(Problem::Duplicate(name), name);
        }
        if matches!(scope.place, Place::Parentheses) {
            self.input.error(Problem::DeclarationInGroup, name);
        }
        self.input.advance();
        if let Some(end) = close {
            self.begin_head(scope.table, id, start, end, public);
            return;
        }
        let marker = self.output_marker(name, false);
        self.input.advance();
        let rows = self.tree.bundle();
        self.body(BodyStep::Property(scope.body, name, public, marker, rows));
        self.expression(Step::List(rows, Lines::One));
    }

    fn output_marker(&mut self, name: Span, clause: bool) -> Option<Span> {
        if !self.input.is(Kind::Star) {
            return None;
        }
        let anchor = self.input.prev();
        let first = self.input.advance();
        if !lexer::attached(&anchor, &first) {
            self.input
                .error(Problem::DetachedOutput { name, clause }, first.span);
        }
        if self.input.is(Kind::Star) {
            while self.input.is(Kind::Star) {
                self.input.advance();
            }
            let extent = through(first.span, self.input.prev().span);
            self.input
                .error(Problem::RepeatedOutput { name, clause }, extent);
        }
        Some(first.span)
    }

    fn output_body(&mut self, rows: Bundle) -> Body {
        if let Some(n) = self.tree.only(rows)
            && let Form::Block(inner) = self.tree.expr(n).form
        {
            return inner;
        }
        self.tree.body(rows, false)
    }

    fn load(&self, text: &[u16], row: Node) -> bool {
        if let Form::Call(callee, _) = self.tree.expr(row).form {
            let form = self.tree.expr(callee).form;
            if let Form::Resolve(name) = form {
                return spells(text, name, b"load");
            }
            return matches!(form, Form::Load);
        }
        false
    }

    fn property(
        &mut self,
        text: &[u16],
        scope: Body,
        name: Span,
        public: bool,
        mut marker: Option<Span>,
        rows: Bundle,
    ) {
        let body = self.output_body(rows);
        if let Some(star) = marker
            && !self.tree.declares(body)
            && let Some(n) = self.tree.only(self.tree.scope(body).output)
            && self.load(text, n)
        {
            self.input.error(Problem::MarkedModule(name), star);
            marker = None;
        }
        self.tree.declare(
            scope,
            Declaration::Property {
                name,
                body,
                public,
                marker,
            },
        );
    }
}
