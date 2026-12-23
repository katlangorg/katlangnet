//! [Clause families][law]. Duplicate detection sees all intact heads.
//! Reachability and arity use the first intact head's input arity.
//! Visibility and grouping retain even the recovered branches.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#unreachable-clauses-after-a-catch-all

use super::super::signatures::Facts;
use super::{BodyStep, Declarations, Lines, Parser, ScopeState, Step};
use crate::catalog::Catalog;
use crate::diagnostics::Problem;
use crate::layout::Index;
use crate::lexer::Kind;
use crate::raw::{Bundle, Clause, Clauses, Declaration, Group, Grouping, Patterns, Tree};
use crate::reader::through;
use crate::source::Span;

#[derive(Clone, Copy)]
pub(in crate::parser) struct HeadStart {
    table: usize,
    slot: usize,
    first: Index,
    close: Index,
    public: bool,
    errors: usize,
    parameters: Patterns,
}

#[derive(Clone, Copy)]
pub(in crate::parser) struct Pending {
    start: HeadStart,
    marker: Option<Span>,
    group: Group,
    recovered: bool,
    fresh: bool,
    facts: Facts,
    rows: Bundle,
}

pub(super) struct Family {
    keys: Catalog,
    facts: Vec<Facts>,
    reference: Option<usize>,
    catch: Option<(Patterns, usize)>,
}

impl Family {
    fn new() -> Self {
        Self {
            keys: Catalog::new(),
            facts: Vec::new(),
            reference: None,
            catch: None,
        }
    }

    fn facts(&self, i: usize) -> Facts {
        let Some(&v) = self.facts.get(i) else {
            unreachable!("invariant: one classification is recorded per clause")
        };
        v
    }
}

impl Declarations {
    fn family_mut(&mut self, group: Group) -> &mut Family {
        let Some(f) = self.families.get_mut(group.0) else {
            unreachable!("invariant: a group was entered into the current table")
        };
        f
    }

    fn family(&self, group: Group) -> &Family {
        let Some(f) = self.families.get(group.0) else {
            unreachable!("invariant: every stored group has a corresponding family")
        };
        f
    }

    pub(in crate::parser) fn anchor(&self, id: Group, fallback: Span) -> Span {
        match self.family(id).facts(0).first_binding {
            Some(first) => first,
            None => fallback,
        }
    }

    fn ordered(&self, scope: ScopeState, i: usize) -> Group {
        let Some(&id) = self.table(scope.table).order.get(i) else {
            unreachable!("invariant: only declarations in this scope are finalized")
        };
        id
    }
}

impl Tree {
    pub(in crate::parser) fn clauses(&self, id: Group) -> &Clauses {
        let Some(group) = self.groups.get(id.0) else {
            unreachable!("invariant: a family entry exists before a clause joins it")
        };
        group
    }

    fn clauses_mut(&mut self, id: Group) -> &mut Clauses {
        let Some(group) = self.groups.get_mut(id.0) else {
            unreachable!("invariant: group allocation precedes clause construction")
        };
        group
    }

    pub(in crate::parser) fn branch(&self, id: Group, i: usize) -> Clause {
        let Some(&branch) = self.clauses(id).branches.get(i) else {
            unreachable!("invariant: only branches of this family are compared")
        };
        branch
    }
}

impl Parser {
    pub(super) fn begin_head(
        &mut self,
        table: usize,
        slot: usize,
        first: Index,
        close: Index,
        public: bool,
    ) {
        let parameters = self.tree.parameters();
        let errors = self.input.recovery_errors();
        self.input.expect(Kind::LParen);
        let start = HeadStart {
            table,
            slot,
            first,
            close,
            public,
            errors,
            parameters,
        };
        self.body(BodyStep::Head(start));
        if !self.input.is(Kind::RParen) {
            self.pattern_item(parameters);
        }
    }

    fn find_family(&mut self, start: HeadStart) -> Group {
        let slot = self.declarations.slot(start.table, start.slot);
        if let Some(id) = slot.group {
            return id;
        }
        let id = Group(self.tree.groups.len());
        slot.group = Some(id);
        self.tree.groups.push(Clauses {
            branches: Vec::new(),
            grouping: Grouping::Conditional,
            marker: None,
            public: start.public,
        });
        self.declarations.families.push(Family::new());
        self.declarations.table_mut(start.table).order.push(id);
        id
    }

    pub(super) fn finish_head(&mut self, text: &[u16], start: HeadStart) {
        if self.input.at.0 < start.close.0 {
            if self.input.recovery_errors() == start.errors {
                let found = self.input.current().kind;
                self.input.here(Problem::Expected(Kind::RParen, found));
            }
            while self.input.at.0 < start.close.0 {
                self.input.advance();
            }
        }
        self.input.expect(Kind::RParen);
        let name = self.input.tape.at(start.first).span;
        let (facts, shape) = self.signature(text, start.parameters, name);
        let marker = self.output_marker(name, true);
        self.input.expect(Kind::Equals);
        let recovered = start.errors != self.input.recovery_errors()
            || self.input.tape.faulty(start.first, start.close);
        let group = self.find_family(start);
        let fresh = recovered || self.declarations.family_mut(group).keys.intern(shape).1;
        let rows = self.tree.bundle();
        self.body(BodyStep::Clause(Pending {
            start,
            marker,
            group,
            recovered,
            fresh,
            facts,
            rows,
        }));
        self.expression(Step::List(rows, Lines::One));
    }

    pub(super) fn finish_clause(&mut self, pending: Pending) {
        let start = pending.start;
        let first = self.input.tape.at(start.first);
        let name = first.span;
        let group = pending.group;
        let body = self.output_body(pending.rows);
        let extent = self.input.from(name);
        let head = through(name, self.input.tape.at(start.close).span);
        if self.tree.clauses(group).public != start.public {
            self.input.error(Problem::Visibility(name), name);
        }
        let branch = Clause {
            name,
            head,
            extent,
            parameters: start.parameters,
            body,
            public: start.public,
            marker: pending.marker,
            recovered: pending.recovered,
        };
        let clauses = self.tree.clauses_mut(group);
        let index = clauses.branches.len();
        if clauses.marker.is_none() {
            clauses.marker = pending.marker;
        }
        clauses.branches.push(branch);
        let family = self.declarations.family_mut(group);
        family.facts.push(pending.facts);
        if pending.recovered {
            return;
        }
        let reference = match family.reference {
            Some(i) => i,
            None => {
                family.reference = Some(index);
                index
            }
        };
        if !pending.fresh {
            self.input.error(Problem::DuplicateBranch(name), extent);
            return;
        }
        let previous = self.tree.branch(group, reference);
        if self.tree.arity(previous.parameters) != self.tree.arity(start.parameters) {
            return;
        }
        if let Some((parameters, line)) = family.catch {
            let declaration = self.tree.branch(group, 0).name;
            self.input.warn(
                Problem::Unreachable {
                    name: declaration,
                    parameters,
                    line,
                },
                head,
            );
        } else if pending.facts.catch_all {
            family.catch = Some((start.parameters, first.line.0));
        }
    }

    pub(super) fn complete_groups(&mut self, scope: ScopeState) {
        let n = self.declarations.table(scope.table).order.len();
        let mut i = 0usize;
        while i < n {
            let id = self.declarations.ordered(scope, i);
            self.complete_group(id);
            self.tree.declare(scope.body, Declaration::Clauses(id));
            i = i.saturating_add(1);
        }
    }

    fn complete_group(&mut self, id: Group) {
        let count = self.tree.clauses(id).branches.len();
        if count == 1 && self.declarations.family(id).facts(0).ordinary {
            self.tree.clauses_mut(id).grouping = Grouping::Ordinary;
            return;
        }
        let first = self.tree.branch(id, 0);
        if let Some(span) = self.first_mixed(id, first) {
            self.input.error(Problem::MixedMarkers(first.name), span);
        }
        let mut i = 0usize;
        while i < count {
            let f = self.declarations.family(id).facts(i);
            let extent = self.tree.branch(id, i).extent;
            if f.direct_collector {
                self.input
                    .error(Problem::DirectCollector(first.name), extent);
            }
            if f.meta {
                self.input.error(Problem::FamilyMeta(first.name), extent);
            }
            i = i.saturating_add(1);
        }
        if let Some(reference) = self.declarations.family(id).reference {
            self.check_arities(id, reference, false);
            self.check_arities(id, reference, true);
        }
    }

    fn first_mixed(&self, id: Group, first: Clause) -> Option<Span> {
        let mut i = 1usize;
        loop {
            if i >= self.tree.clauses(id).branches.len() {
                return None;
            }
            let branch = self.tree.branch(id, i);
            if branch.marker.is_some() != first.marker.is_some() {
                return Some(branch.extent);
            }
            i = i.saturating_add(1);
        }
    }

    fn branch_count(&self, clause: Clause, output: bool) -> usize {
        if output {
            self.tree.size(self.tree.scope(clause.body).output)
        } else {
            self.tree.arity(clause.parameters)
        }
    }

    fn check_arities(&mut self, id: Group, reference: usize, output: bool) {
        let name = self.tree.branch(id, 0).name;
        let expected = self.branch_count(self.tree.branch(id, reference), output);
        let mut branch = reference.saturating_add(1);
        while branch < self.tree.clauses(id).branches.len() {
            let clause = self.tree.branch(id, branch);
            let actual = self.branch_count(clause, output);
            if !clause.recovered && expected != actual {
                self.input.error(
                    Problem::BranchArity {
                        name,
                        reference,
                        expected,
                        branch,
                        actual,
                        output,
                    },
                    clause.extent,
                );
            }
            branch = branch.saturating_add(1);
        }
    }
}
