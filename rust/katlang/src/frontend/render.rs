//! Bounded [diagnostic names][law]. Fixed-point rendering here is only
//! for a source literal in a detached spread marker suggestion.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/dotnet/src/KatLang/ExprNameRenderer.cs

#![warn(clippy::arithmetic_side_effects)]

use super::message::describe;
use katlang_kernel::{
    decimal::Magnitude,
    lexer::Kind,
    raw::{Binder, Bundle, Chain, Document, Form, Node, Pattern, Patterns},
    source::{Limit, Span},
};

const MAX: usize = 512;
const WORK: usize = 4096;

/// How tightly an infix operator binds in a diagnostic name.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "every other infix operator multiplies or divides"
)]
fn infix(op: Kind) -> u8 {
    match op {
        Kind::KeywordOr => 1,
        Kind::KeywordXor => 2,
        Kind::KeywordAnd => 3,
        Kind::Plus | Kind::Minus => 6,
        Kind::Caret => 9,
        _ => 7,
    }
}

#[derive(Clone, Default)]
struct Prefix {
    units: Vec<u16>,
    cut: bool,
}

impl Prefix {
    fn append_units(&mut self, units: &[u16]) {
        if self.units.len().saturating_add(units.len()) > MAX {
            self.cut = true;
        } else if !self.cut {
            self.units.extend_from_slice(units);
        }
    }

    fn append(&mut self, item: char) {
        self.append_units(item.encode_utf16(&mut [0; 2]));
    }

    fn emit(&mut self, s: &str) {
        for c in s.chars() {
            self.append(c);
            if self.cut {
                return;
            }
        }
    }

    fn spelling(&mut self, text: &[u16], s: Span) -> Result<(), Limit> {
        let units = text.get(s.start.0..s.end.0).ok_or(Limit::Invariant)?;
        for c in char::decode_utf16(units.iter().copied()) {
            // The public adapter receives a Rust str. The unit-slice
            // observer must also preserve a lone surrogate inside quotes.
            // Never split a pair when the last scalar crosses the bound.
            match c {
                Ok(ch) => self.append(ch),
                Err(e) => self.append_units(&[e.unpaired_surrogate()]),
            }
            if self.cut {
                break;
            }
        }
        Ok(())
    }

    fn finish(mut self) -> Vec<u16> {
        if self.cut {
            self.units.push(0x2026);
        }
        self.units
    }

    fn identifier_text(self) -> Result<String, Limit> {
        String::from_utf16(&self.finish()).map_err(|_invalid_utf16| Limit::Invariant)
    }
}

pub(crate) fn bound(text: &[u16], s: Span) -> Result<String, Limit> {
    let mut prefix = Prefix::default();
    prefix.spelling(text, s)?;
    prefix.identifier_text()
}

pub(super) fn bindings(text: &[u16], doc: &Document, list: Patterns) -> Result<String, Limit> {
    let mut prefix = Prefix::default();
    let items = doc.tree.patterns.get(list.0).ok_or(Limit::Invariant)?;
    for (i, p) in items.iter().enumerate() {
        let Pattern::Bind(b) = p else {
            return Err(Limit::Invariant);
        };
        if i > 0 {
            prefix.emit(", ");
        }
        if matches!(b.binder, Binder::Collect(_)) {
            prefix.append('*');
        }
        prefix.spelling(text, b.name)?;
        if prefix.cut {
            break;
        }
    }
    prefix.identifier_text()
}

pub(crate) fn decimal(n: &Magnitude) -> Result<String, Limit> {
    let digits = n.coefficient.to_string();
    let mut out = String::new();
    if n.quantum >= 6176 {
        out.push_str(&digits);
        if n.coefficient != 0 {
            out.extend(std::iter::repeat_n('0', n.quantum.saturating_sub(6176)));
        }
    } else {
        let fraction = 6176usize.saturating_sub(n.quantum);
        if fraction >= digits.len() {
            out.push_str("0.");
            out.extend(std::iter::repeat_n(
                '0',
                fraction.saturating_sub(digits.len()),
            ));
            out.push_str(&digits);
        } else {
            let index = digits.len().checked_sub(fraction).ok_or(Limit::Invariant)?;
            let (whole, rest) = digits.split_at_checked(index).ok_or(Limit::Invariant)?;
            out.push_str(whole);
            out.push('.');
            out.push_str(rest);
        }
    }
    Ok(out)
}

/// One document with the program index of its first node.
#[derive(Clone, Copy)]
pub(crate) struct Place<'a> {
    pub(crate) text: &'a [u16],
    pub(crate) doc: &'a Document,
    pub(crate) first: usize,
}

/// The module that loading put in the place of a written import.
pub(crate) type Imports<'a> = dyn Fn(usize) -> Option<Place<'a>> + 'a;

enum Piece<'a> {
    Text(String),
    Node(Node, Mode),
    Slots(Bundle, usize),
    Links(Chain, usize),
    DiagnosticRows(Bundle, usize),
    DiagnosticLinks(Chain, usize),
    /// The pieces that follow belong to this document.
    Enter(Place<'a>),
}

#[derive(Clone, Copy)]
enum Mode {
    Diagnostic(u8),
    Open,
    Unary,
    Spread,
    Selector,
}

struct Display<'a> {
    text: &'a [u16],
    doc: &'a Document,
    first: usize,
    imports: &'a Imports<'a>,
    pending: Vec<Piece<'a>>,
    prefix: Prefix,
    /// Whether the text shows Grace markers.
    markers: bool,
}

fn parentheses(form: Form, mode: Mode) -> bool {
    match mode {
        Mode::Open | Mode::Diagnostic(_) => false,
        Mode::Unary => !matches!(
            form,
            Form::Resolve(_)
                | Form::Load
                | Form::Number(_)
                | Form::Placeholder
                | Form::Text { .. }
                | Form::Boolean(_)
                | Form::Dot { .. }
                | Form::Select(..)
        ),
        Mode::Spread => matches!(form, Form::Unary(..)),
        Mode::Selector => matches!(form, Form::Spread(..) | Form::Unary(..)),
    }
}

impl<'a> Display<'a> {
    fn form(&self, n: Node) -> Result<Form, Limit> {
        Ok(self.doc.tree.nodes.get(n.0).ok_or(Limit::Invariant)?.form)
    }

    fn enter(&mut self, at: Place<'a>) {
        self.text = at.text;
        self.doc = at.doc;
        self.first = at.first;
    }

    fn module(&self, n: Node) -> Result<Option<Place<'a>>, Limit> {
        if matches!(self.form(n)?, Form::Call(..)) {
            return Ok((self.imports)(self.first.saturating_add(n.0)));
        }
        Ok(None)
    }

    // A loaded module is an algorithm literal. A diagnostic name shows the
    // rows of a module that has nothing else, like those of a block.
    fn import(&mut self, n: Node, mode: Mode, module: Place<'a>) -> Result<(), Limit> {
        if matches!(mode, Mode::Unary) {
            self.wrap(n);
            return Ok(());
        }
        let root = module.doc.root.ok_or(Limit::Invariant)?;
        let body = module.doc.tree.bodies.get(root.0).ok_or(Limit::Invariant)?;
        let opens = module.doc.tree.bundles.get(body.opens.0);
        if matches!(mode, Mode::Diagnostic(_))
            && body.declarations.is_empty()
            && opens.is_some_and(Vec::is_empty)
        {
            self.push(")");
            self.pending.push(Piece::Enter(Place {
                text: self.text,
                doc: self.doc,
                first: self.first,
            }));
            self.pending.push(Piece::DiagnosticRows(body.output, 0));
            self.pending.push(Piece::Enter(module));
            self.push("(");
        } else {
            self.prefix.emit("{...}");
        }
        Ok(())
    }

    fn push(&mut self, s: &str) {
        self.pending.push(Piece::Text(s.to_owned()));
    }

    fn wrap(&mut self, n: Node) {
        self.push(")");
        self.pending.push(Piece::Node(n, Mode::Open));
        self.push("(");
    }

    fn operator(&mut self, k: Kind) {
        let token = describe(k, false).trim_matches('\'');
        self.push(&format!(" {token} "));
    }

    fn child(&mut self, n: Node, tier: u8) -> Result<(), Limit> {
        // Binary and comparison renderings already carry parentheses.
        let form = self.form(n)?;
        let weight = if matches!(form, Form::Unary(Kind::KeywordNot, _)) {
            4
        } else if matches!(form, Form::Unary(..)) {
            8
        } else {
            10
        };
        if weight < tier {
            self.wrap(n);
        } else {
            self.pending.push(Piece::Node(n, Mode::Open));
        }
        Ok(())
    }

    fn slots(&mut self, b: Bundle, i: usize) -> Result<(), Limit> {
        let items = self.doc.tree.bundles.get(b.0).ok_or(Limit::Invariant)?;
        if let Some(&next) = items.get(i) {
            self.pending.push(Piece::Slots(b, i.saturating_add(1)));
            self.pending.push(Piece::Node(next, Mode::Open));
            if i > 0 {
                self.push(", ");
            }
        }
        Ok(())
    }

    fn links(&mut self, c: Chain, i: usize) -> Result<(), Limit> {
        let chain = self.doc.tree.links.get(c.0).ok_or(Limit::Invariant)?;
        if let Some(&next) = chain.get(i) {
            self.pending.push(Piece::Links(c, i.saturating_add(1)));
            self.child(next.operand, 6)?;
            self.operator(next.operator);
        }
        Ok(())
    }

    fn binary(&mut self, op: Kind, left: Node, right: Node) -> Result<(), Limit> {
        let (l, r) = if matches!(op, Kind::Caret) {
            (10, 8)
        } else if matches!(op, Kind::KeywordAnd | Kind::KeywordOr | Kind::KeywordXor) {
            (3, 4)
        } else {
            (6, 8)
        };
        self.push(")");
        self.child(right, r)?;
        self.operator(op);
        self.child(left, l)?;
        self.push("(");
        Ok(())
    }

    fn diagnostic(&mut self, n: Node, tier: u8) -> Result<(), Limit> {
        let form = self.form(n)?;
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form is written without parentheses"
        )]
        let weight = match form {
            Form::Binary(op, ..) => infix(op),
            Form::Comparison(..) => 5,
            Form::Unary(Kind::KeywordNot, _) => 4,
            Form::Unary(..) => 8,
            _ => 10,
        };
        if weight < tier {
            self.push(")");
            self.pending.push(Piece::Node(n, Mode::Diagnostic(0)));
            self.push("(");
            return Ok(());
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form has one spelling"
        )]
        match form {
            Form::Binary(op, l, r) => {
                let (left, right) = if matches!(op, Kind::Caret) {
                    (10, 8)
                } else {
                    (weight, weight.saturating_add(1))
                };
                self.pending.push(Piece::Node(r, Mode::Diagnostic(right)));
                self.operator(op);
                self.pending.push(Piece::Node(l, Mode::Diagnostic(left)));
            }
            Form::Unary(op, v) => {
                let negative = matches!(op, Kind::Minus);
                self.pending.push(Piece::Node(
                    v,
                    Mode::Diagnostic(if negative { 9 } else { 4 }),
                ));
                self.push(if negative { "-" } else { "not " });
            }
            Form::Comparison(first, chain) => {
                self.pending.push(Piece::DiagnosticLinks(chain, 0));
                self.pending.push(Piece::Node(first, Mode::Diagnostic(6)));
            }
            Form::Capture(rows) => {
                self.push(")");
                self.pending.push(Piece::DiagnosticRows(rows, 0));
                self.push("(");
            }
            Form::Block(id) => {
                let body = self.doc.tree.bodies.get(id.0).ok_or(Limit::Invariant)?;
                if body.declarations.is_empty()
                    && self
                        .doc
                        .tree
                        .bundles
                        .get(body.opens.0)
                        .is_some_and(Vec::is_empty)
                {
                    self.push(")");
                    self.pending.push(Piece::DiagnosticRows(body.output, 0));
                    self.push("(");
                } else {
                    self.push("{...}");
                }
            }
            Form::Select(target, rows) => {
                self.push("]");
                self.pending.push(Piece::DiagnosticRows(rows, 0));
                self.push("[");
                if matches!(self.form(target)?, Form::Spread(..)) {
                    self.wrap(target);
                } else {
                    self.pending.push(Piece::Node(target, Mode::Diagnostic(10)));
                }
            }
            _ => self.pending.push(Piece::Node(n, Mode::Open)),
        }
        Ok(())
    }

    fn emit(&mut self, n: Node, mode: Mode) -> Result<(), Limit> {
        if let Some(module) = self.module(n)? {
            return self.import(n, mode, module);
        }
        if let Mode::Diagnostic(tier) = mode {
            return self.diagnostic(n, tier);
        }
        let form = self.form(n)?;
        if parentheses(form, mode) {
            self.wrap(n);
            return Ok(());
        }
        match form {
            Form::Resolve(name) => self.prefix.spelling(self.text, name)?,
            Form::Load => self.prefix.emit("load"),
            Form::Number(index) => {
                let v = self.doc.numbers.get(index.0).ok_or(Limit::Invariant)?;
                self.prefix.emit(&decimal(v)?);
            }
            Form::Placeholder => self.prefix.emit("0"),
            Form::Text { content, .. } => {
                self.prefix.append('\'');
                self.prefix.spelling(self.text, content)?;
                self.prefix.append('\'');
            }
            Form::Boolean(b) => self.prefix.emit(if b { "true" } else { "false" }),
            Form::Empty => self.prefix.emit("()"),
            Form::Unary(kind, child) => {
                self.pending.push(Piece::Node(child, Mode::Unary));
                self.push(if matches!(kind, Kind::Minus) {
                    "-"
                } else {
                    "not "
                });
            }
            Form::Binary(op, l, r) => self.binary(op, l, r)?,
            Form::Comparison(first, c) => {
                self.push(")");
                self.pending.push(Piece::Links(c, 0));
                self.child(first, 6)?;
                self.push("(");
            }
            Form::Select(target, items) => {
                self.push("]");
                self.pending.push(Piece::Slots(items, 0));
                self.push("[");
                self.pending.push(Piece::Node(target, Mode::Selector));
            }
            Form::Dot {
                receiver,
                arguments,
                fallback,
                member: _,
            } => {
                if arguments.is_some() {
                    self.push("(...)");
                }
                self.pending.push(Piece::Node(fallback, Mode::Open));
                self.push(".");
                self.child(receiver, 10)?;
            }
            Form::Call(callee, _) => {
                self.push("(...)");
                if matches!(
                    self.form(callee)?,
                    Form::Dot {
                        arguments: None,
                        ..
                    }
                ) {
                    self.wrap(callee);
                } else {
                    self.child(callee, 10)?;
                }
            }
            Form::Grace(inner, _) if !self.markers => {
                self.pending.push(Piece::Node(inner, Mode::Open));
            }
            Form::Grace(inner, g) => {
                let markers = "~".repeat(g.prefix.abs_diff(g.suffix).clamp(1, 513));
                if g.suffix >= g.prefix {
                    self.push(&markers);
                }
                self.pending.push(Piece::Node(inner, Mode::Open));
                if g.prefix >= g.suffix {
                    self.push(&markers);
                }
            }
            Form::Block(_) => self.prefix.emit("{...}"),
            Form::Capture(items) | Form::List(items) => {
                let list = matches!(form, Form::List(_));
                self.push(if list { "]" } else { ")" });
                self.pending.push(Piece::Slots(items, 0));
                self.push(if list { "[" } else { "(" });
            }
            Form::Spread(child, _) => {
                self.push("*");
                self.pending.push(Piece::Node(child, Mode::Spread));
            }
        }
        Ok(())
    }
}

pub(super) fn operand(text: &[u16], doc: &Document, n: Node) -> Result<Vec<u16>, Limit> {
    let at = Place {
        text,
        doc,
        first: 0,
    };
    display(at, &|_| None, n, Mode::Spread, true).map(Prefix::finish)
}

/// The receiver and the full dot edge each use the same original
/// spelling. An ellipsis added to one can never be input to the other.
pub(crate) fn dot_names<'a>(
    at: Place<'a>,
    imports: &'a Imports<'a>,
    n: Node,
    member: &str,
    call: bool,
) -> Result<(String, String), Limit> {
    let mut path = display(at, imports, n, Mode::Spread, true)?;
    let target = String::from_utf16(&path.clone().finish()).or(Err(Limit::Invariant))?;
    path.emit(".");
    path.emit(member);
    if call {
        path.emit("(...)");
    }
    let edge = String::from_utf16(&path.finish()).or(Err(Limit::Invariant))?;
    Ok((target, edge))
}

/// A name or path as detection leaves it, without its Grace markers.
pub(crate) fn reference<'a>(
    at: Place<'a>,
    imports: &'a Imports<'a>,
    n: Node,
) -> Result<String, Limit> {
    String::from_utf16(&display(at, imports, n, Mode::Open, false)?.finish())
        .or(Err(Limit::Invariant))
}

/// Use the same bounded stack for semantic diagnostics on written nodes.
pub(crate) fn expression<'a>(
    at: Place<'a>,
    imports: &'a Imports<'a>,
    n: Node,
    diagnostic: bool,
) -> Result<String, Limit> {
    let mode = if diagnostic {
        Mode::Diagnostic(0)
    } else {
        Mode::Open
    };
    String::from_utf16(&display(at, imports, n, mode, true)?.finish()).or(Err(Limit::Invariant))
}

fn display<'a>(
    at: Place<'a>,
    imports: &'a Imports<'a>,
    n: Node,
    mode: Mode,
    markers: bool,
) -> Result<Prefix, Limit> {
    let mut display = Display {
        text: at.text,
        doc: at.doc,
        first: at.first,
        imports,
        pending: vec![Piece::Node(n, mode)],
        prefix: Prefix::default(),
        markers,
    };
    for _ in 0..WORK {
        let mut piece = display.pending.pop();
        while let Some(Piece::Enter(place)) = piece {
            display.enter(place);
            piece = display.pending.pop();
        }
        let Some(next) = piece else {
            return Ok(display.prefix);
        };
        match next {
            Piece::Enter(place) => display.enter(place),
            Piece::Text(t) => display.prefix.emit(&t),
            Piece::Node(node, mode) => display.emit(node, mode)?,
            Piece::Slots(b, i) => display.slots(b, i)?,
            Piece::Links(c, i) => display.links(c, i)?,
            Piece::DiagnosticRows(b, i) => {
                let items = display.doc.tree.bundles.get(b.0).ok_or(Limit::Invariant)?;
                if let Some(&next) = items.get(i) {
                    display
                        .pending
                        .push(Piece::DiagnosticRows(b, i.saturating_add(1)));
                    display.pending.push(Piece::Node(next, Mode::Diagnostic(0)));
                    if i > 0 {
                        display.push(", ");
                    }
                }
            }
            Piece::DiagnosticLinks(c, i) => {
                let items = display.doc.tree.links.get(c.0).ok_or(Limit::Invariant)?;
                if let Some(next) = items.get(i) {
                    display
                        .pending
                        .push(Piece::DiagnosticLinks(c, i.saturating_add(1)));
                    display
                        .pending
                        .push(Piece::Node(next.operand, Mode::Diagnostic(6)));
                    display.operator(next.operator);
                }
            }
        }
        if display.prefix.cut {
            break;
        }
    }
    display.prefix.cut |= !display.pending.is_empty();
    Ok(display.prefix)
}
