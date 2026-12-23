//! [Head invariants][law] are checked only after the complete head is known.
//! The lists of one head are consecutive in allocation order. This gives
//! a deterministic traversal of every binding position without recursion.
//! A name's class is its first position among distinct names in that order.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns

#![warn(clippy::arithmetic_side_effects)]

use super::Parser;
use crate::catalog::{Catalog, Key};
use crate::decimal::{self, Magnitude};
use crate::diagnostics::Problem;
use crate::raw::{Binder, Binding, Pattern, Patterns, Tree};
use crate::source::Span;

#[derive(Clone, Copy)]
pub(super) struct Facts {
    pub(super) ordinary: bool,
    pub(super) direct_collector: bool,
    pub(super) meta: bool,
    pub(super) catch_all: bool,
    pub(super) first_binding: Option<Span>,
}

struct Head {
    root: Patterns,
    facts: Facts,
    shape: Key,
    names: Catalog,
    first: Vec<Binder>,
    excess: bool,
    repeated_collector: bool,
    bad_meta: bool,
}

impl Head {
    fn new(root: Patterns, arity: usize) -> Self {
        Self {
            root,
            facts: Facts {
                ordinary: true,
                direct_collector: false,
                meta: false,
                catch_all: arity != 0,
                first_binding: None,
            },
            shape: Key::new(),
            names: Catalog::new(),
            first: Vec::new(),
            excess: false,
            repeated_collector: false,
            bad_meta: false,
        }
    }

    fn bind(&mut self, text: &[u16], b: Binding, outer: bool) {
        if match self.facts.first_binding {
            Some(first) => b.name.start.0 < first.start.0,
            None => true,
        } {
            self.facts.first_binding = Some(b.name);
        }
        let (id, fresh) = self.names.intern(Key::name(text, b.name));
        let collects = matches!(b.binder, Binder::Collect(_));
        let meta = matches!(b.binder, Binder::Meta);
        if fresh {
            self.first.push(b.binder);
        } else {
            let Some(first) = self.first.get(id) else {
                unreachable!("invariant: the first occurrence of this name was recorded")
            };
            self.repeated_collector |= collects || matches!(first, Binder::Collect(_));
            self.bad_meta |= meta || matches!(first, Binder::Meta);
        }
        self.facts.direct_collector |= outer && collects;
        self.facts.meta |= meta;
        self.facts.catch_all &= fresh && !meta && !collects;
        self.bad_meta |= meta && !outer;
        self.shape.symbols.push(if collects { 1 } else { 0 });
        self.shape.symbols.push(id);
    }

    fn item(&mut self, text: &[u16], numbers: &[Magnitude], p: Pattern, outer: bool) {
        if !matches!(p, Pattern::Bind(_)) {
            self.facts.catch_all = false;
        }
        match p {
            Pattern::Bind(b) => self.bind(text, b, outer),
            Pattern::Hole(id) => {
                self.shape.symbols.push(2);
                self.shape.symbols.push(id);
            }
            Pattern::Number {
                index,
                negative,
                extent: _,
            } => {
                self.facts.ordinary = false;
                let Some(&v) = numbers.get(index.0) else {
                    unreachable!("invariant: a numeric pattern retains its token index")
                };
                let n = decimal::reduced(v);
                self.shape
                    .symbols
                    .push(if negative && n.coefficient != 0 { 3 } else { 4 });
                self.shape.symbols.push(n.quantum);
                self.shape.coefficients.push(n.coefficient);
            }
            Pattern::Text { content, extent: _ } => {
                self.facts.ordinary = false;
                self.shape.symbols.push(5);
                self.shape.text(text, content);
            }
            Pattern::Boolean(value, _) => {
                self.facts.ordinary = false;
                self.shape.symbols.push(if value { 6 } else { 7 });
            }
            Pattern::Sequence(list, _) => {
                self.shape.symbols.push(8);
                self.shape.symbols.push(list.0.saturating_sub(self.root.0));
            }
            Pattern::List(list, _) => {
                self.shape.symbols.push(9);
                self.shape.symbols.push(list.0.saturating_sub(self.root.0));
            }
        }
    }

    fn level(&mut self, text: &[u16], numbers: &[Magnitude], tree: &mut Tree, items: Patterns) {
        let count = tree.arity(items);
        self.shape.symbols.push(count);
        let mut i = 0usize;
        let mut collector = false;
        while i < count {
            if let Pattern::Bind(mut b) = tree.pattern(items, i)
                && matches!(b.binder, Binder::Collect(_))
            {
                if collector {
                    b.binder = Binder::Fixed;
                    tree.rebind(items, i, b);
                    self.excess = true;
                }
                collector = true;
            }
            self.item(
                text,
                numbers,
                tree.pattern(items, i),
                items.0 == self.root.0,
            );
            i = i.saturating_add(1);
        }
    }
}

fn remove_level_meta(tree: &mut Tree, level: Patterns) {
    let mut i = 0usize;
    while i < tree.arity(level) {
        if let Pattern::Bind(mut b) = tree.pattern(level, i)
            && matches!(b.binder, Binder::Meta)
        {
            b.binder = Binder::Fixed;
            tree.rebind(level, i, b);
        }
        i = i.saturating_add(1);
    }
}

impl Parser {
    pub(super) fn signature(&mut self, text: &[u16], root: Patterns, name: Span) -> (Facts, Key) {
        let mut head = Head::new(root, self.tree.arity(root));
        let mut level = root.0;
        while level < self.tree.patterns.len() {
            head.level(text, &self.numbers, &mut self.tree, Patterns(level));
            level = level.saturating_add(1);
        }
        if head.excess {
            self.input.error(Problem::MultipleCollectors, name);
        } else if head.repeated_collector {
            self.input.error(Problem::RepeatedCollectorName, name);
        }
        if head.bad_meta && head.facts.ordinary {
            self.input.error(Problem::InvalidMeta, name);
            let mut j = root.0;
            while j < self.tree.patterns.len() {
                remove_level_meta(&mut self.tree, Patterns(j));
                j = j.saturating_add(1);
            }
            head.facts.meta = false;
        }
        (head.facts, head.shape)
    }
}
