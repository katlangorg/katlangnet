//! Heap-based cursors for the [shared-DAG guarantee][law].
//! Traverse the written edge of a dot between its receiver and arguments.
//! The fallback edge is a reference occurrence and never an extra argument.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee

#![warn(clippy::arithmetic_side_effects)]

use crate::graph::{Graph, Node, Pattern, PatternKind, Patterns, Rows, Term};

/// Reuse storage as the frontier contracts. Returning a reference keeps the
/// implementation independent of any element trait or destructor.
pub(crate) struct Pending<T> {
    slots: Vec<T>,
    cursor: usize,
}

impl<T> Pending<T> {
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::new(),
            cursor: 0,
        }
    }

    pub(crate) fn push(&mut self, value: T) {
        if let Some(slot) = self.slots.get_mut(self.cursor) {
            *slot = value;
        } else {
            self.slots.push(value);
        }
        self.cursor = self.cursor.saturating_add(1);
    }

    pub(crate) fn pop(&mut self) -> Option<&T> {
        if self.cursor == 0 {
            return None;
        }
        self.cursor = self.cursor.saturating_sub(1);
        self.slots.get(self.cursor)
    }
}

/// One step into the written expression. Indexes describe source positions
/// before spread. The root row and an ordinary output row share the same
/// representation, so a consumer has to consult the owning declaration.
#[derive(Clone, Copy)]
pub enum Position {
    Open,
    Output(usize),
    Assignment,
    Grace,
    Callee,
    Argument(usize),
    Receiver,
    Fallback,
    Selected,
    Selector,
    Item,
    Operand,
    Expanded,
}

fn at(arena: &Graph, rows: Rows, index: usize, pos: Position) -> Option<(Node, Position)> {
    if let Some(&n) = arena.bundle_items(rows).get(index) {
        return Some((n, pos));
    }
    None
}

fn unary(n: Node, index: usize, pos: Position) -> Option<(Node, Position)> {
    if index == 0 { Some((n, pos)) } else { None }
}

pub(crate) fn child(arena: &Graph, term: Term, index: usize) -> Option<(Node, Position)> {
    match term {
        Term::Number(_)
        | Term::Boolean(_)
        | Term::Text(_, _)
        | Term::Empty
        | Term::Read(_)
        | Term::Parameter(_)
        | Term::Hole
        | Term::Block(_) => None,
        Term::Grace(n, _, _) => unary(n, index, Position::Grace),
        Term::Capture(rows) | Term::List(rows) => at(arena, rows, index, Position::Item),
        Term::Call(n, args) => {
            if index == 0 {
                Some((n, Position::Callee))
            } else {
                let i = index.saturating_sub(1);
                at(arena, args, i, Position::Argument(i))
            }
        }
        Term::Dot {
            receiver,
            fallback,
            arguments,
            ..
        } => {
            if index == 0 {
                Some((receiver, Position::Receiver))
            } else if index == 1 {
                Some((fallback, Position::Fallback))
            } else if let Some(rows) = arguments {
                let i = index.saturating_sub(2);
                at(arena, rows, i, Position::Argument(i))
            } else {
                None
            }
        }
        Term::Select(n, rows) => {
            if index == 0 {
                Some((n, Position::Selected))
            } else {
                at(arena, rows, index.saturating_sub(1), Position::Selector)
            }
        }
        Term::Spread(n, _) => unary(n, index, Position::Expanded),
        Term::Unary(_, n) => unary(n, index, Position::Operand),
        Term::Binary(_, a, b) => {
            if index == 0 {
                Some((a, Position::Operand))
            } else {
                unary(b, index.saturating_sub(1), Position::Operand)
            }
        }
        Term::Comparison(n, tail) => {
            if index == 0 {
                Some((n, Position::Operand))
            } else if let Some(links) = arena.links.get(tail.0)
                && let Some(link) = links.get(index.saturating_sub(1))
            {
                Some((link.operand, Position::Operand))
            } else {
                None
            }
        }
    }
}

/// Parent before children, each sibling group in written order.
pub(crate) struct PatternWalk {
    work: Pending<(Patterns, usize)>,
}

impl PatternWalk {
    pub(crate) fn start(list: Patterns) -> Self {
        let mut work = Pending::new();
        work.push((list, 0));
        Self { work }
    }

    #[expect(clippy::manual_map, reason = "K5: avoid closures in the kernel")]
    pub(crate) fn next(&mut self, arena: &Graph) -> Option<Pattern> {
        match self.located(arena) {
            Some((_, _, p)) => Some(p),
            None => None,
        }
    }

    pub(crate) fn located(&mut self, arena: &Graph) -> Option<(Patterns, usize, Pattern)> {
        while let Some(&(list, i)) = self.work.pop() {
            if let Some(&p) = arena.items(list).get(i) {
                self.work.push((list, i.saturating_add(1)));
                match p.kind {
                    PatternKind::Bind(_)
                    | PatternKind::Number(_)
                    | PatternKind::Text(_)
                    | PatternKind::Boolean(_) => {}
                    PatternKind::Sequence(items)
                    | PatternKind::List(items)
                    | PatternKind::Unpack(items) => self.work.push((items, 0)),
                }
                return Some((list, i, p));
            }
        }
        None
    }
}
