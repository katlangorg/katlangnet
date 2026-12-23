//! A single explicit-stack [syntax parser][law]. Each frame is the
//! continuation of one grammar production. A completed inner expression
//! leaves exactly one node, and an owed closer stays at the cursor.
//! conformance: first-program, same-line-slots-need-comma.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md

#![warn(clippy::arithmetic_side_effects)]

use crate::decimal::Magnitude;
use crate::diagnostics::Problem;
use crate::layout::Tape;
use crate::lexer::{self, Kind};
use crate::raw::{Body, Document, Node, Tree};
use crate::reader::{Profile, Reader};

mod counts;
mod declarations;
mod expression;
mod grammar;
mod measure;
mod patterns;
mod signatures;

use declarations::{BodyStep, Declarations};
use expression::Step;
use patterns::Task;

#[derive(Clone, Copy)]
enum Action {
    Expr(Step),
    Pattern(Task),
    Body(BodyStep),
    Exit,
}

/// Frames are reusable. The logical top can decrease independently
/// of the allocated vector, just like the delimiter obligations.
struct Stack {
    slots: Vec<Action>,
    depth: usize,
}

impl Stack {
    fn push(&mut self, step: Action) {
        if let Some(slot) = self.slots.get_mut(self.depth) {
            *slot = step;
        } else {
            self.slots.push(step);
        }
        self.depth = self.depth.saturating_add(1);
    }

    fn pop(&mut self) -> Option<Action> {
        if self.depth == 0 {
            return None;
        }
        self.depth = self.depth.saturating_sub(1);
        let Some(&step) = self.slots.get(self.depth) else {
            unreachable!("invariant: the frame stack only pops scheduled frames")
        };
        Some(step)
    }
}

struct Parser {
    input: Reader,
    tree: Tree,
    numbers: Vec<Magnitude>,
    declarations: Declarations,
    stack: Stack,
    result: Option<Node>,
}

impl Parser {
    fn expression(&mut self, step: Step) {
        self.stack.push(Action::Expr(step));
    }

    fn body(&mut self, step: BodyStep) {
        self.stack.push(Action::Body(step));
    }

    fn last(&self) -> Node {
        let Some(n) = self.result else {
            unreachable!("invariant: completing an expression supplies its node")
        };
        n
    }

    fn drive(&mut self, text: &[u16]) {
        loop {
            if self.input.stopped {
                return;
            }
            let Some(frame) = self.stack.pop() else {
                return;
            };
            match frame {
                Action::Expr(step) => self.parse_expression(step),
                Action::Pattern(task) => self.parse_pattern(text, task),
                Action::Body(step) => self.parse_body(text, step),
                Action::Exit => self.input.exit(1),
            }
        }
    }

    fn complete(mut self, text: &[u16], root: Body) -> Document {
        self.drive(text);
        if !self.input.stopped && !self.input.is(Kind::EndOfFile) {
            let t = self.input.current();
            self.input.here(Problem::Expected(Kind::EndOfFile, t.kind));
        }
        let height = if self.input.stopped {
            None
        } else {
            self.preflight(root)
        };
        let final_root = if height.is_some() { Some(root) } else { None };
        Document {
            tree: self.tree,
            tokens: self.input.tape.tokens,
            numbers: self.numbers,
            diagnostics: self.input.notes,
            root: final_root,
            first_reserved: self.input.first_reserved,
            height,
        }
    }
}

/// Parse all units using the requested host budget, with at most
/// MAX_NOTICES diagnostics plus a possible unlocated truncation marker.
/// No name resolution, loading, execution or callbacks. Infallible on
/// source inputs under the native allocation assumption.
pub fn parse(text: &[u16], capacity: usize, profile: Profile) -> Document {
    let lexed = lexer::tokenize(text, capacity);
    let mut tree = Tree::new();
    if lexed.items.is_empty() {
        return Document {
            tokens: lexed.items,
            numbers: lexed.numbers,
            tree,
            root: None,
            diagnostics: lexed.diagnostics,
            first_reserved: None,
            height: None,
        };
    }
    let input = Reader::new(Tape::new(lexed.items), lexed.diagnostics, profile);
    let output = tree.bundle();
    let root = tree.body(output, false);
    let mut machine = Parser {
        input,
        tree,
        numbers: lexed.numbers,
        declarations: Declarations::new(),
        stack: Stack {
            slots: Vec::new(),
            depth: 0,
        },
        result: None,
    };
    machine.start_root(root);
    machine.complete(text, root)
}
