//! Structural differential against the test-only [raw observer][reference].
//! JSON is a flat, tagged, counted prefix stream. All traversals have
//! already passed the 640 weighted-node check. No recursive data drops.
//!
//! [reference]: ../../../scripts/syntax/Reference/Program.cs

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "assert each compared structure and fail closed on missing test data"
)]

use katlang_kernel::{
    Profile,
    lexer::{Kind, Payload},
    raw::{
        Binder, Body, Bundle, Declaration, Document, Form, Group, Grouping, Node, Pattern, Patterns,
    },
};
use katlang_kernel::{
    lexer::NumberId,
    source::{Offset, Span},
};
use serde_json::{Value as Json, json};
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};

/// Only the paired reader sees a whole document, including recovery data.
struct Syntax {
    text: Vec<u16>,
    document: Document,
}

impl Syntax {
    fn raw(&self) -> &Document {
        &self.document
    }

    fn blocked(&self) -> bool {
        self.document.diagnostics.blocked()
    }

    fn spelling(&self, range: Span) -> Option<String> {
        String::from_utf16(self.text.get(range.start.0..range.end.0)?).ok()
    }
}

fn tag(k: Kind) -> &'static str {
    match k {
        Kind::Number => "Number",
        Kind::Identifier => "Identifier",
        Kind::StringLiteral => "StringLiteral",
        Kind::Plus => "Plus",
        Kind::Minus => "Minus",
        Kind::Star => "Star",
        Kind::Slash => "Slash",
        Kind::Caret => "Caret",
        Kind::LessThan => "LessThan",
        Kind::GreaterThan => "GreaterThan",
        Kind::LessEqual => "LessEqual",
        Kind::GreaterEqual => "GreaterEqual",
        Kind::EqualEqual => "EqualEqual",
        Kind::BangEqual => "BangEqual",
        Kind::KeywordDiv => "KeywordDiv",
        Kind::KeywordMod => "KeywordMod",
        Kind::KeywordAnd => "KeywordAnd",
        Kind::KeywordOr => "KeywordOr",
        Kind::KeywordXor => "KeywordXor",
        Kind::KeywordNot => "KeywordNot",
        Kind::KeywordPublic => "KeywordPublic",
        Kind::KeywordOpen => "KeywordOpen",
        Kind::KeywordTrue => "KeywordTrue",
        Kind::KeywordFalse => "KeywordFalse",
        Kind::LParen => "LParen",
        Kind::RParen => "RParen",
        Kind::LBrace => "LBrace",
        Kind::RBrace => "RBrace",
        Kind::LBracket => "LBracket",
        Kind::RBracket => "RBracket",
        Kind::Comma => "Comma",
        Kind::Semicolon => "Semicolon",
        Kind::Equals => "Equals",
        Kind::Colon => "Colon",
        Kind::Dot => "Dot",
        Kind::Tilde => "Tilde",
        Kind::Comment => "Comment",
        Kind::EndOfFile => "EndOfFile",
        Kind::Bad => "Bad",
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "non-operators cannot enter the comparison tape"
)]
fn operation(k: Kind) -> &'static str {
    match k {
        Kind::Plus => "Add",
        Kind::Minus => "Sub",
        Kind::Star => "Mul",
        Kind::Slash => "Div",
        Kind::KeywordDiv => "IDiv",
        Kind::KeywordMod => "Mod",
        Kind::Caret => "Pow",
        Kind::KeywordAnd => "And",
        Kind::KeywordOr => "Or",
        Kind::KeywordXor => "Xor",
        Kind::LessThan => "Lt",
        Kind::LessEqual => "Le",
        Kind::GreaterThan => "Gt",
        Kind::GreaterEqual => "Ge",
        Kind::EqualEqual => "Eq",
        Kind::BangEqual => "Ne",
        _ => panic!("a non-operator entered an operation"),
    }
}

struct Tape<'a> {
    syntax: &'a Syntax,
    sites: Vec<[usize; 2]>,
    json: Vec<Json>,
    groups: usize,
}

impl<'a> Tape<'a> {
    fn new(syntax: &'a Syntax) -> Self {
        let (mut line, mut column) = (1usize, 1usize);
        let mut sites = vec![[line, column]];
        for &u in &syntax.text {
            if u == 10 {
                line = line.checked_add(1).unwrap();
                column = 1;
            } else if u != 13 {
                column = column.checked_add(1).unwrap();
            }
            sites.push([line, column]);
        }
        Self {
            syntax,
            sites,
            json: Vec::new(),
            groups: 0,
        }
    }

    fn pos(&self, at: Offset) -> [usize; 2] {
        self.sites[at.0]
    }

    fn site(&self, span: Option<Span>) -> Option<[usize; 4]> {
        span.map(|s| {
            assert!(s.start.0 <= s.end.0);
            let [l, c] = self.pos(s.start);
            let [l2, c2] = self.pos(s.end);
            [l, c, l2, c2]
        })
    }

    fn name(&self, s: Span) -> String {
        self.syntax
            .spelling(s)
            .expect("a spelling has valid scalar boundaries")
    }

    fn value(&self, span: Span) -> Json {
        let units = &self.syntax.text[span.start.0..span.end.0];
        Self::exact(units)
    }

    fn exact(units: &[u16]) -> Json {
        match String::from_utf16(units) {
            Ok(s) => json!(s),
            Err(_) => json!({"units":units}),
        }
    }

    fn number(&self, id: NumberId, negative: bool) -> Json {
        let m = &self.syntax.raw().numbers[id.0];
        json!([
            negative,
            m.coefficient.to_string(),
            i64::try_from(m.quantum).unwrap().checked_sub(6176).unwrap()
        ])
    }

    fn tokens(&self) -> Vec<Json> {
        let mut output = Vec::new();
        let mut previous = 0;
        for t in &self.syntax.raw().tokens {
            assert!(t.span.start.0 >= previous);
            previous = t.span.end.0;
            assert_eq!(self.pos(t.span.start), [t.line.0, t.column.0]);
            let payload = match t.payload {
                Payload::Plain if matches!(t.kind, Kind::Identifier) => json!(self.name(t.span)),
                Payload::Plain => Json::Null,
                Payload::Number(id) => self.number(id, false),
                Payload::Content(span) => self.value(span),
            };
            output.push(json!([
                tag(t.kind),
                t.span.start.0,
                t.span.end.0,
                t.line.0,
                t.column.0,
                payload,
                t.fault.is_some()
            ]));
        }
        if let Some(t) = self.syntax.raw().tokens.last() {
            assert!(matches!(t.kind, Kind::EndOfFile));
            assert_eq!(previous.checked_add(1).unwrap(), self.sites.len());
        } else {
            assert!(self.syntax.blocked());
        }
        output
    }

    fn bundle(&mut self, b: Bundle) {
        for &n in &self.syntax.raw().tree.bundles[b.0] {
            self.expr(n);
        }
    }

    // C# stores only the signed weight, normalized placeholder and user
    // declaration. Check the additional Rust information against the source
    // before comparing each common observation.
    fn token(&self, offset: Offset) -> &katlang_kernel::lexer::Token {
        let tokens = &self.syntax.raw().tokens;
        let token = &tokens[tokens.partition_point(|t| t.span.start.0 < offset.0)];
        assert_eq!(token.span.start.0, offset.0);
        token
    }

    fn extent(&self, span: Span) -> &[u16] {
        &self.syntax.text[span.start.0..span.end.0]
    }

    fn branch_extent(&self, b: &katlang_kernel::raw::Clause) {
        assert_eq!(b.name.start.0, b.head.start.0);
        assert_eq!(b.name.start.0, b.extent.start.0);
        assert!(b.name.end.0 < b.head.end.0 && b.head.end.0 < b.extent.end.0);
        assert_eq!(self.extent(b.head).last(), Some(&u16::from(b')')));
        assert!(self.syntax.text[b.head.end.0..b.extent.end.0].contains(&u16::from(b'=')));
        let head = self.token(b.name.start);
        assert!(matches!(head.kind, Kind::Identifier));
        assert_eq!(head.span.end.0, b.name.end.0);
        if let Some(marker) = b.marker {
            assert!(marker.start.0 >= b.head.end.0 && marker.end.0 < b.extent.end.0);
            assert_eq!(self.extent(marker), [u16::from(b'*')]);
        }
        if b.recovered {
            assert!(self.syntax.blocked());
        }
    }

    fn expression_details(&self, n: Node) {
        let tree = &self.syntax.raw().tree;
        let e = tree.nodes[n.0];
        let depth = |id: Node| tree.nodes[id.0].chain;
        let expect = match e.form {
            Form::Binary(_, x, y) => depth(x).max(depth(y)).checked_add(1).unwrap(),
            Form::Spread(x, _) | Form::Select(x, _) | Form::Dot { receiver: x, .. } => {
                depth(x).checked_add(1).unwrap()
            }
            Form::Call(target, args) => {
                let callee = tree.nodes[target.0];
                if matches!(callee.form, Form::Load) {
                    assert_eq!(tree.bundles[args.0].len(), 1);
                    assert!(matches!(
                        tree.nodes[tree.bundles[args.0][0].0].form,
                        Form::Text { .. }
                    ));
                    0
                } else {
                    // A*.B is represented by B(A*). The receiver is written
                    // before the callee and determines chain depth.
                    let source = tree.bundles[args.0].first().copied().filter(|x| {
                        matches!(tree.nodes[x.0].form, Form::Spread(_,s)
                            if s.start.0<callee.span.unwrap().start.0)
                    });
                    depth(source.unwrap_or(target)).checked_add(1).unwrap()
                }
            }
            Form::Comparison(x, c) => tree.links[c.0]
                .iter()
                .fold(depth(x), |d, link| d.max(depth(link.operand)))
                .checked_add(1)
                .unwrap(),
            Form::Grace(inner, g) => {
                let Form::Resolve(name) = tree.nodes[inner.0].form else {
                    panic!("Grace lost its name")
                };
                let s = e.span.unwrap();
                assert!(g.prefix != 0 || g.suffix != 0);
                assert_eq!(s.start.0.checked_add(g.prefix).unwrap(), name.start.0);
                assert_eq!(name.end.0.checked_add(g.suffix).unwrap(), s.end.0);
                assert!(
                    self.syntax.text[s.start.0..name.start.0]
                        .iter()
                        .chain(&self.syntax.text[name.end.0..s.end.0])
                        .all(|&u| u == 126)
                );
                0
            }
            Form::Placeholder => {
                assert!(self.syntax.blocked(), "placeholder in clean syntax");
                0
            }
            Form::Text { recovered, .. } => {
                if recovered {
                    assert!(self.syntax.blocked());
                }
                0
            }
            Form::Block(_)
            | Form::Unary(..)
            | Form::Capture(_)
            | Form::List(_)
            | Form::Number(_)
            | Form::Resolve(_)
            | Form::Load
            | Form::Empty
            | Form::Boolean(_) => 0,
        };
        assert_eq!(e.chain, expect, "node {}", n.0);
        assert!(e.chain <= 256);
        match (e.span, e.written) {
            (None, None) => assert!(matches!(e.form, Form::Load)),
            (Some(s), Some(w)) => {
                self.site(Some(w));
                if (w.start.0, w.end.0) != (s.start.0, s.end.0) {
                    assert!(matches!(e.form, Form::Resolve(_) | Form::Grace(..)));
                    assert!(w.start.0 < s.start.0 && s.end.0 <= w.end.0);
                    assert!(matches!(self.token(w.start).kind, Kind::LParen));
                    if !self.syntax.blocked() {
                        assert_eq!(self.extent(w).last(), Some(&41));
                    }
                }
            }
            _ => panic!("written span lost"),
        }
    }

    fn expr(&mut self, n: Node) {
        self.expression_details(n);
        let tree = &self.syntax.raw().tree;
        let e = tree.nodes[n.0];
        let s = self.site(e.span);
        match e.form {
            Form::Boolean(b) => self.json.push(json!(["Bool", s, b])),
            Form::Empty => self.json.push(json!(["Empty", s])),
            Form::Placeholder => self.json.push(json!(["Num", s, [false, "0", 0]])),
            Form::Number(index) => self.json.push(json!(["Num", s, self.number(index, false)])),
            Form::Text { content, recovered } => {
                self.json
                    .push(json!(["String", s, self.value(content), recovered]))
            }
            Form::Resolve(name) => {
                assert_eq!(self.site(Some(name)), s);
                self.json.push(json!(["Resolve", s, self.name(name)]));
            }
            Form::Load => {
                assert!(s.is_none());
                self.json.push(json!(["Resolve", null, "load"]));
            }
            Form::Spread(inner, marker) => {
                self.json
                    .push(json!(["Spread", s, self.site(Some(marker))]));
                self.expr(inner);
            }
            Form::Grace(inner, g) => {
                let weight = i64::try_from(g.suffix)
                    .unwrap()
                    .checked_sub(i64::try_from(g.prefix).unwrap())
                    .unwrap();
                self.json.push(json!(["Grace", s, weight]));
                self.expr(inner);
            }
            Form::Block(body) => {
                self.json.push(json!(["Block", s]));
                self.body(body, None, None, None);
            }
            Form::Capture(b) | Form::List(b) => {
                let kind = if matches!(e.form, Form::Capture(_)) {
                    "Capture"
                } else {
                    "List"
                };
                self.json.push(json!([kind, s, tree.bundles[b.0].len()]));
                self.bundle(b);
            }
            Form::Unary(kind, child) => {
                let op = if matches!(kind, Kind::Minus) {
                    "Minus"
                } else {
                    assert!(matches!(kind, Kind::KeywordNot));
                    "Not"
                };
                self.json.push(json!(["Unary", s, op]));
                self.expr(child);
            }
            Form::Binary(kind, left, right) => {
                self.json.push(json!(["Binary", s, operation(kind)]));
                self.expr(left);
                self.expr(right);
            }
            Form::Comparison(first, chain) => {
                let links = &tree.links[chain.0];
                assert!(!links.is_empty());
                self.json.push(json!(["Comparison", s, links.len()]));
                self.expr(first);
                for link in links {
                    self.json.push(json!(["Link", operation(link.operator)]));
                    self.expr(link.operand);
                }
            }
            Form::Call(target, items) | Form::Select(target, items) => {
                let kind = if matches!(e.form, Form::Call(..)) {
                    "Call"
                } else {
                    "Select"
                };
                self.json
                    .push(json!([kind, s, tree.bundles[items.0].len()]));
                self.expr(target);
                self.bundle(items);
            }
            Form::Dot {
                receiver,
                member,
                arguments,
                fallback,
            } => {
                let len = arguments.map(|b| tree.bundles[b.0].len());
                self.json.push(json!([
                    "Dot",
                    s,
                    self.name(member),
                    self.site(Some(member)),
                    len,
                    true
                ]));
                self.expr(receiver);
                self.expr(fallback);
                if let Some(b) = arguments {
                    self.bundle(b);
                }
            }
        }
    }

    fn pattern(&mut self, p: Pattern, projection: bool) {
        match p {
            Pattern::Bind(b) => {
                let (kind, marker) = match b.binder {
                    Binder::Collect(marker) => ("Collecting", Some(marker)),
                    Binder::Fixed => ("Normal", None),
                    Binder::Meta => ("Meta", None),
                };
                let site = if projection { None } else { Some(b.name) };
                self.json.push(json!([
                    "Bind",
                    self.name(b.name),
                    kind,
                    self.site(site),
                    self.site(marker),
                    false
                ]));
            }
            Pattern::Hole(id) => {
                assert!(self.syntax.blocked());
                self.json.push(json!([
                    "Bind",
                    format!("$recovery${id}"),
                    "Normal",
                    null,
                    null,
                    true
                ]));
            }
            Pattern::Number {
                index,
                negative,
                extent,
            } => {
                let offset = Offset(extent.start.0.checked_add(usize::from(negative)).unwrap());
                if negative {
                    assert_eq!(self.extent(extent).first(), Some(&45));
                }
                let token = self.token(offset);
                assert!(matches!(token.payload,Payload::Number(i) if i.0==index.0));
                assert_eq!(token.span.end.0, extent.end.0);
                self.json
                    .push(json!(["Number", self.number(index, negative)]));
            }
            Pattern::Text { content, extent } => {
                let token = self.token(extent.start);
                assert_eq!(token.span.end.0, extent.end.0);
                assert!(
                    matches!(token.payload,Payload::Content(c) if c.start.0==content.start.0 && c.end.0==content.end.0)
                );
                self.json.push(json!(["Text", self.value(content)]));
            }
            Pattern::Boolean(b, span) => {
                let token = self.token(span.start);
                assert_eq!(token.span.end.0, span.end.0);
                assert!(matches!(token.kind, Kind::KeywordTrue | Kind::KeywordFalse));
                assert_eq!(matches!(token.kind, Kind::KeywordTrue), b);
                self.json.push(json!(["Boolean", b]));
            }
            Pattern::List(list, s) | Pattern::Sequence(list, s) => {
                let kind = if matches!(p, Pattern::List(..)) {
                    "List"
                } else {
                    "Sequence"
                };
                let items = &self.syntax.raw().tree.patterns[list.0];
                self.json.push(json!([kind, items.len(), self.site(s)]));
                for &item in items {
                    self.pattern(item, false);
                }
            }
        }
    }

    fn assignment(&mut self, serial: usize, written_row: usize, targets: Patterns, body: Body) {
        let holder = format!("$deconstruct${serial}");
        self.json.push(json!(["Property", holder, false, []]));
        self.body(body, None, Some(written_row), None);
        // An identity is observed first on the first projection, after
        // the holder's complete body (which can itself unpack a value).
        let group = self.groups;
        self.groups = self.groups.checked_add(1).unwrap();
        let bindings = &self.syntax.raw().tree.patterns[targets.0];
        assert!(!bindings.is_empty());
        for (index, target) in bindings.iter().enumerate() {
            let Pattern::Bind(b) = target else {
                panic!("binding target")
            };
            let name = self.name(b.name);
            self.json
                .push(json!(["Property", name, false, [self.site(Some(b.name))]]));
            self.json.push(json!([
                "User", false, false, null, null, null, 0, 0, 0, 1, null, null
            ]));
            self.json.push(json!(["Call", null, 1]));
            self.json.push(json!(["Block", null]));
            self.json.push(json!([
                "User", false, true, null, group, index, 1, 0, 0, 1, null, null
            ]));
            if index == 0 {
                self.json.push(json!(["Unpack", bindings.len()]));
                for &p in bindings {
                    self.pattern(p, true);
                }
            }
            self.json.push(json!(["Resolve", null, name]));
            self.json.push(json!(["Resolve", null, holder]));
        }
    }

    fn group(&mut self, g: Group) {
        let tree = &self.syntax.raw().tree;
        let family = &tree.groups[g.0];
        let first = family.branches[0];
        let name = self.name(first.name);
        assert_eq!(family.public, first.public);
        assert_eq!(
            self.site(family.marker),
            self.site(family.branches.iter().find_map(|b| b.marker))
        );
        let spans = family
            .branches
            .iter()
            .map(|b| {
                self.branch_extent(b);
                assert_eq!(name, self.name(b.name));
                self.site(Some(b.name))
            })
            .collect::<Vec<_>>();
        self.json
            .push(json!(["Property", name, family.public, spans]));
        let marker = family.marker.map(|s| (first.name, s));
        match family.grouping {
            Grouping::Ordinary => {
                assert_eq!(family.branches.len(), 1);
                self.body(first.body, Some(first.parameters), None, marker);
            }
            Grouping::Conditional => {
                self.json.push(json!([
                    "Family",
                    family.branches.len(),
                    marker.map(|_| name),
                    self.site(family.marker)
                ]));
                for branch in &family.branches {
                    self.json.push(json!(["Branch", branch.recovered]));
                    let head = &tree.patterns[branch.parameters.0];
                    if head.len() != 1
                        || matches!(head[0], Pattern::List(..) | Pattern::Sequence(..))
                    {
                        self.json.push(json!(["Sequence", head.len(), null]));
                    }
                    for &p in head {
                        self.pattern(p, false);
                    }
                    self.body(branch.body, None, None, None);
                }
            }
        }
    }

    fn body(
        &mut self,
        id: Body,
        params: Option<Patterns>,
        row: Option<usize>,
        marker: Option<(Span, Span)>,
    ) {
        let tree = &self.syntax.raw().tree;
        let scope = &tree.bodies[id.0];
        let count = scope
            .declarations
            .iter()
            .map(|d| match d {
                Declaration::Assignment { targets, .. } => {
                    tree.patterns[targets.0].len().checked_add(1).unwrap()
                }
                Declaration::Property { .. } | Declaration::Clauses(_) => 1,
            })
            .sum::<usize>();
        let binders = params.map_or(0, |p| tree.patterns[p.0].len());
        self.json.push(json!([
            "User",
            scope.written_block,
            params.is_some(),
            row,
            null,
            null,
            binders,
            tree.bundles[scope.opens.0].len(),
            count,
            tree.bundles[scope.output.0].len(),
            marker.map(|(name, _)| self.name(name)),
            self.site(marker.map(|(_, span)| span))
        ]));
        if let Some(ps) = params {
            for &p in &tree.patterns[ps.0] {
                self.pattern(p, false);
            }
        }
        self.bundle(scope.opens);
        for &d in &scope.declarations {
            match d {
                Declaration::Property {
                    name,
                    body,
                    public,
                    marker,
                } => {
                    self.json.push(json!([
                        "Property",
                        self.name(name),
                        public,
                        [self.site(Some(name))]
                    ]));
                    self.body(body, None, None, marker.map(|s| (name, s)));
                }
                Declaration::Assignment {
                    serial,
                    written_row,
                    targets,
                    body,
                } => self.assignment(serial, written_row, targets, body),
                Declaration::Clauses(group) => self.group(group),
            }
        }
        self.bundle(scope.output);
    }

    fn complete(mut self, id: &Json) -> Json {
        let doc = self.syntax.raw();
        let tokens = self.tokens();
        let flags = doc.diagnostics.limits;
        let limits = [flags.source, flags.nesting, flags.chain, flags.structure];
        assert_eq!(
            limits.iter().filter(|&&b| b).count(),
            usize::from(doc.root.is_none()),
            "one host refusal must account for each missing root"
        );
        assert_eq!(tokens.is_empty(), flags.source);
        let height = if let Some(root) = doc.root {
            self.body(root, None, None, None);
            i64::try_from(doc.height.expect("retained height")).unwrap()
        } else {
            assert!(self.syntax.blocked());
            assert!(doc.height.is_none());
            // C# substitutes an empty user on terminal refusal. Its
            // preflight runs on that empty root only after a parser limit.
            self.json.push(json!([
                "User", false, false, null, null, null, 0, 0, 0, 0, null, null
            ]));
            if flags.source || flags.structure {
                -1
            } else {
                1
            }
        };
        let diagnostics = super::reports(
            &self.syntax.text,
            doc,
            |phase, severity, code, span, message| {
                let site = span.map(|s| {
                    assert_eq!(self.sites[s.start.offset], [s.start.line, s.start.column]);
                    assert_eq!(self.sites[s.end.offset], [s.end.line, s.end.column]);
                    [s.start.line, s.start.column, s.end.line, s.end.column]
                });
                let text = match message {
                    super::Message::Text(s) => json!(s),
                    super::Message::Units(units) => Self::exact(&units),
                };
                Ok(json!([
                    format!("{phase:?}"),
                    format!("{code:?}"),
                    code as u32,
                    format!("{severity:?}"),
                    site,
                    text
                ]))
            },
        )
        .unwrap_or_else(|_| panic!("presentation failed for {id}"));
        json!({"id":id,"tokens":tokens,"diagnostics":diagnostics,"blocked":self.syntax.blocked(),
            "errors":doc.diagnostics.errors,"reserved":doc.first_reserved.map(|o|self.pos(o)),
            "limits":limits,"height":height,"tree":self.json})
    }
}

fn write_observations() {
    let input =
        BufReader::new(File::open(env::var_os("KATLANG_RAW_INPUT").expect("input")).unwrap());
    let mut output = BufWriter::new(
        File::create_new(env::var_os("KATLANG_RAW_OUTPUT").expect("output")).unwrap(),
    );
    let mut count = 0usize;
    for line in input.lines() {
        let case: Json = serde_json::from_str(&line.unwrap()).unwrap();
        let cap = case["limit"]
            .as_u64()
            .map_or(1000, |n| usize::try_from(n).unwrap());
        let source = case["source"].as_str();
        let text = if let Some(value) = source {
            assert!(case.get("units").is_none());
            super::units(value)
        } else {
            let text: Vec<u16> = serde_json::from_value(case["units"].clone()).unwrap();
            assert!(String::from_utf16(&text).is_err());
            text
        };
        let mut document = katlang_kernel::parse(&text, cap, Profile::Reference);
        if let Some(value) = source {
            super::complete_length(value, &mut document);
        }
        let syntax = Syntax { text, document };
        let result = Tape::new(&syntax).complete(&case["id"]);
        serde_json::to_writer(&mut output, &result).unwrap();
        writeln!(output).unwrap();
        count = count.checked_add(1).unwrap();
    }
    output.flush().unwrap();
    assert!(count > 0);
    println!("Exported {count} raw syntax observations");
}

#[test]
#[ignore = "Paired with the raw C# reader by scripts/syntax/Compare.py"]
fn export() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(write_observations)
        .unwrap()
        .join()
        .unwrap();
}
