//! [Value boundaries][law] and rendering. Only the engine constructs
//! values. A collector can contain empty lists, but no deeper list.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#value-boundaries

use katlang_kernel as kernel;
use std::fmt;

/// One completed KatLang value. Reading it never calls the evaluator.
#[derive(Debug, PartialEq, Eq)]
pub struct Value(Shape);

#[derive(Debug, PartialEq, Eq)]
enum Shape {
    Boolean(bool),
    EmptySequence,
    List(Vec<Value>),
}

/// A borrowed, structural observation. Even an empty list keeps its boundary.
#[derive(Debug, PartialEq, Eq)]
pub enum View<'a> {
    Boolean(bool),
    EmptySequence,
    List(&'a [Value]),
}

#[derive(Clone, Copy)]
enum Format {
    Portable,
    Display,
}

impl Value {
    pub(crate) fn item(item: kernel::Item) -> Self {
        Self(match item {
            kernel::Item::Boolean(b) => Shape::Boolean(b),
            kernel::Item::EmptySequence => Shape::EmptySequence,
            kernel::Item::EmptyList => Shape::List(Vec::new()),
        })
    }

    pub(crate) fn completed(value: kernel::Value) -> Self {
        match value {
            kernel::Value::Single(item) => Self::item(item),
            kernel::Value::List(items) => {
                Self(Shape::List(items.into_iter().map(Self::item).collect()))
            }
        }
    }

    /// Inspect without copying. Infallible and panic-free.
    pub fn view(&self) -> View<'_> {
        match &self.0 {
            Shape::Boolean(b) => View::Boolean(*b),
            Shape::EmptySequence => View::EmptySequence,
            Shape::List(items) => View::List(items),
        }
    }

    /// Render the portable conformance encoding. Infallible and panic-free.
    pub fn raw(&self) -> String {
        self.render(Format::Portable)
    }

    fn render(&self, format: Format) -> String {
        let (empty, list) = match format {
            Format::Portable => ("S[]", "L["),
            Format::Display => ("()", "["),
        };
        match self.view() {
            View::Boolean(b) => b.to_string(),
            View::EmptySequence => empty.to_owned(),
            View::List(items) => {
                let mut text = list.to_owned();
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        text.push_str(", ");
                    }
                    text.push_str(&item.render(format));
                }
                text.push(']');
                text
            }
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.render(Format::Display))
    }
}
