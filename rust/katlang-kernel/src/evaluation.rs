//! Evaluate one row by [call-by-need][need]. A leaf cannot supply a
//! nonempty list, and a body observes at most one binding. Each cell has
//! one possible consumer. No recursive evaluation or mutable cell store.
//!
//! [need]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/call-by-need.md#production-implementation-map

use crate::binder::{CallContext, Decision, LayoutError, Source, Supplied, plan_level};
use crate::elaboration::{Body, Diagnostic, Procedure, Program};
use crate::source::{Limit, Offset, Span};
use crate::syntax::{Argument, Literal, Term};

#[cfg(test)]
mod tests;

/// Values reachable from a leaf, including a zero-supply collector.
#[derive(Clone, Copy)]
pub enum Item {
    Boolean(bool),
    EmptySequence,
    EmptyList,
}

pub enum Value {
    Single(Item),
    List(Vec<Item>),
}

/// Which call owns an arity refusal. The fragment permits one nested level.
pub enum CallLevel {
    Root,
    Nested,
}

pub struct Arity {
    pub minimum: usize,
    pub actual: usize,
    pub site: Span,
    pub level: CallLevel,
}

pub enum Answer {
    Value { value: Value, emitted: usize },
    ArityMismatch(Arity),
    Malformed(Diagnostic),
}

/// The engine projects only the publication. Kernel tests inspect the
/// event sequence to distinguish demand order from coincident outputs.
pub enum Event {
    Spread(Offset),
    Body(Offset),
    Demand(Offset),
}

pub struct State {
    pub publication: Option<Item>,
    pub events: Vec<Event>,
}

impl State {
    pub(crate) fn empty() -> Self {
        Self {
            publication: None,
            events: Vec::new(),
        }
    }
}

pub struct Report {
    pub procedure: Option<Procedure>,
    pub state: State,
    pub answer: Answer,
}

enum Fault {
    Arity(Arity),
    InvalidLayout,
    Invariant,
}

enum Computation {
    Literal(Item),
    Call(Span),
    Ready(bool),
}

/// The expression's first offset identifies this written position in the
/// only nonempty supply of the run. Opening a leaf adds at most one cell.
struct Cell {
    identity: Offset,
    computation: Computation,
}

enum Selection<'a> {
    Constant(Item),
    One(&'a Cell),
    Many(&'a [Cell]),
}

fn literal(value: &Literal) -> Item {
    match value {
        Literal::Boolean(b) => Item::Boolean(*b),
        Literal::Empty => Item::EmptySequence,
    }
}

// conformance: collecting-parameters/collecting-minimum-arity
// O1. A plan never leaves this function. No independent count, second
// supply, mutable view or source index is an input to its consumer.
fn enter<'a>(
    procedure: &Procedure,
    supply: &'a [Cell],
    site: Span,
    level: CallLevel,
) -> Result<Selection<'a>, Fault> {
    let count = Supplied(supply.len());
    let plan = match plan_level(&procedure.tags, count, CallContext::Ordinary) {
        Ok(Decision::Accepted(plan)) => plan,
        Ok(Decision::ArityMismatch { minimum, actual }) => {
            return Err(Fault::Arity(Arity {
                minimum,
                actual,
                site,
                level,
            }));
        }
        Ok(Decision::NoMatch) => return Err(Fault::Invariant),
        Err(LayoutError::MultipleCollectors) => return Err(Fault::InvalidLayout),
    };
    let position = match &procedure.body {
        Body::Constant(value) => return Ok(Selection::Constant(literal(value))),
        Body::Parameter(index) => *index,
    };
    match plan.source(position) {
        None => Err(Fault::Invariant),
        Some(Source::Cell(index)) => match supply.get(index) {
            Some(cell) => Ok(Selection::One(cell)),
            None => Err(Fault::Invariant),
        },
        Some(Source::Collector { start, end }) => match supply.get(start..end) {
            Some(cells) => Ok(Selection::Many(cells)),
            None => Err(Fault::Invariant),
        },
    }
}

// A call's zero-supply result is always a literal or the empty list.
// Each invocation still runs. Only the first successful one publishes.
fn empty_call(
    procedure: &Procedure,
    supply: &[Cell],
    site: Span,
    level: CallLevel,
    state: &mut State,
) -> Result<Item, Fault> {
    let selected = supported!(enter(procedure, supply, site, level));
    state.events.push(Event::Body(site.start));
    let value = match selected {
        Selection::Constant(item) => item,
        Selection::Many(cells) => {
            if !cells.is_empty() {
                return Err(Fault::Invariant);
            }
            Item::EmptyList
        }
        Selection::One(_) => return Err(Fault::Invariant),
    };
    if state.publication.is_none() {
        state.publication = Some(value);
    }
    Ok(value)
}

fn suspend(arg: &Argument) -> Result<Computation, Fault> {
    match &arg.expression.term {
        Term::Literal(value) => Ok(Computation::Literal(literal(value))),
        Term::Nullary(_) => Ok(Computation::Call(arg.expression.span)),
        Term::Reference(_) => Err(Fault::Invariant),
    }
}

fn evaluate(
    procedure: &Procedure,
    computation: &Computation,
    state: &mut State,
) -> Result<Item, Fault> {
    match computation {
        Computation::Literal(item) => Ok(*item),
        Computation::Call(site) => empty_call(procedure, &[], *site, CallLevel::Nested, state),
        Computation::Ready(b) => Ok(Item::Boolean(*b)),
    }
}

// conformance: call-by-need/need-explicit-spread-precedes-arity
// conformance: spread-and-empty-values/fixed-empty-spread-zero-items
fn form(procedure: &Procedure, args: &[Argument], state: &mut State) -> Result<Vec<Cell>, Fault> {
    let mut supply = Vec::new();
    for arg in args {
        let identity = arg.expression.span.start;
        let computation = supported!(suspend(arg));
        if arg.spread {
            state.events.push(Event::Spread(identity));
            match supported!(evaluate(procedure, &computation, state)) {
                Item::EmptySequence | Item::EmptyList => {}
                Item::Boolean(b) => supply.push(Cell {
                    identity,
                    computation: Computation::Ready(b),
                }),
            }
        } else {
            supply.push(Cell {
                identity,
                computation,
            });
        }
    }
    Ok(supply)
}

fn demand(procedure: &Procedure, cell: &Cell, state: &mut State) -> Result<Item, Fault> {
    if !matches!(cell.computation, Computation::Ready(_)) {
        state.events.push(Event::Demand(cell.identity));
    }
    evaluate(procedure, &cell.computation, state)
}

fn collect(procedure: &Procedure, cells: &[Cell], state: &mut State) -> Result<Value, Fault> {
    let mut items = Vec::new();
    for cell in cells {
        items.push(supported!(demand(procedure, cell, state)));
    }
    Ok(Value::List(items))
}

// conformance: call-by-need/need-wrong-arity-precedes-cell-demand
// conformance: call-by-need/need-unused-ordinary-argument
fn call(
    procedure: &Procedure,
    site: Span,
    args: &[Argument],
    state: &mut State,
) -> Result<Value, Fault> {
    let supply = supported!(form(procedure, args, state));
    if supply.is_empty() {
        return Ok(Value::Single(supported!(empty_call(
            procedure,
            &supply,
            site,
            CallLevel::Root,
            state
        ))));
    }
    let selected = supported!(enter(procedure, &supply, site, CallLevel::Root));
    state.events.push(Event::Body(site.start));
    match selected {
        Selection::Constant(item) => Ok(Value::Single(item)),
        Selection::One(cell) => Ok(Value::Single(supported!(demand(procedure, cell, state)))),
        Selection::Many(cells) => collect(procedure, cells, state),
    }
}

pub(crate) fn execute(program: Program) -> Result<Report, Limit> {
    let mut state = State::empty();
    let (procedure, answer) = match program {
        Program::Literal(atom) => (
            None,
            Answer::Value {
                value: Value::Single(literal(&atom)),
                emitted: 1,
            },
        ),
        Program::Call(procedure, site, args) => {
            let answer = match call(&procedure, site, &args, &mut state) {
                Ok(value) => Answer::Value { value, emitted: 1 },
                Err(Fault::Arity(error)) => Answer::ArityMismatch(error),
                Err(Fault::InvalidLayout) | Err(Fault::Invariant) => return Err(Limit::Invariant),
            };
            (Some(procedure), answer)
        }
    };
    Ok(Report {
        procedure,
        state,
        answer,
    })
}
