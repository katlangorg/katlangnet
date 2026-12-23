//! [VAR-06][law]. Count only rows whose completion is certain. Chains of
//! singleton lists retain one layer per list. A scalar opens to itself.
//! The work list holds pending rows, never recursively nested values.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#provable-deconstruction-count-mismatches

use crate::lexer::Kind;
use crate::raw::{Bundle, Form, Node, Tree};

#[derive(Clone, Copy)]
struct View {
    base: usize,
    lists: usize,
}

impl View {
    fn count(self) -> usize {
        if self.lists > 0 { 1 } else { self.base }
    }

    fn item(self) -> Self {
        Self {
            base: self.base,
            lists: self.lists.saturating_sub(1),
        }
    }
}

#[derive(Clone, Copy)]
struct Rows {
    bundle: Bundle,
    index: usize,
    list: bool,
    total: usize,
    only: View,
}

impl Rows {
    fn new(bundle: Bundle, list: bool) -> Self {
        Self {
            bundle,
            index: 0,
            list,
            total: 0,
            only: View { base: 0, lists: 0 },
        }
    }

    fn include(&mut self, view: View, spread: bool) {
        if spread {
            let count = view.count();
            self.total = self.total.saturating_add(count);
            if count == 1 {
                self.only = view.item();
            }
        } else {
            self.total = self.total.saturating_add(1);
            self.only = view;
        }
    }

    fn finish(self) -> View {
        if self.total != 1 {
            return View {
                base: self.total,
                lists: 0,
            };
        }
        let mut v = self.only;
        if self.list {
            v.lists = v.lists.saturating_add(1);
        }
        v
    }
}

enum Item {
    Done(View),
    Rows(Rows),
    Unknown,
}

#[derive(Clone, Copy)]
struct Parent {
    previous: Option<usize>,
    rows: Rows,
    spread: bool,
}

impl Tree {
    fn count_item(&self, n: Node) -> Item {
        let scalar = Item::Done(View { base: 1, lists: 0 });
        match self.expr(n).form {
            Form::Number(_) | Form::Boolean(_) | Form::Text { .. } | Form::Placeholder => scalar,
            Form::Empty => Item::Done(View { base: 0, lists: 0 }),
            Form::Unary(kind, child) => {
                if matches!(kind, Kind::Minus)
                    && matches!(self.expr(child).form, Form::Number(_) | Form::Placeholder)
                {
                    scalar
                } else {
                    Item::Unknown
                }
            }
            Form::List(items) => Item::Rows(Rows::new(items, true)),
            Form::Capture(items) => Item::Rows(Rows::new(items, false)),
            Form::Block(body) => {
                let output = self.scope(body).output;
                if self.declares(body) || self.size(output) == 0 {
                    Item::Unknown
                } else {
                    Item::Rows(Rows::new(output, false))
                }
            }
            Form::Binary(..)
            | Form::Comparison(..)
            | Form::Resolve(_)
            | Form::Grace(..)
            | Form::Load
            | Form::Spread(..)
            | Form::Call(..)
            | Form::Dot { .. }
            | Form::Select(..) => Item::Unknown,
        }
    }

    pub(super) fn captured_count(&self, bundle: Bundle) -> Option<usize> {
        let mut rows = Rows::new(bundle, false);
        let mut parents: Vec<Parent> = Vec::new();
        let mut top = None;
        loop {
            if let Some(n) = self.item(rows.bundle, rows.index) {
                rows.index = rows.index.saturating_add(1);
                let (node, spread) = if let Form::Spread(inner, _) = self.expr(n).form {
                    (inner, true)
                } else {
                    (n, false)
                };
                match self.count_item(node) {
                    Item::Unknown => return None,
                    Item::Done(v) => rows.include(v, spread),
                    Item::Rows(child) => {
                        let previous = top;
                        top = Some(parents.len());
                        parents.push(Parent {
                            previous,
                            rows,
                            spread,
                        });
                        rows = child;
                    }
                }
            } else {
                let view = rows.finish();
                let Some(i) = top else {
                    return Some(view.count());
                };
                let Some(&parent) = parents.get(i) else {
                    unreachable!("invariant: the suspended row is in this traversal")
                };
                rows = parent.rows;
                rows.include(view, parent.spread);
                top = parent.previous;
            }
        }
    }
}
