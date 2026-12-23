//! Structural observations outside the [portable schema](../../../conformance/README.md).
//! The corpus comparison additionally checks every diagnostic and token.

#![allow(
    clippy::indexing_slicing,
    clippy::panic,
    reason = "assert precise saved shapes and positions"
)]

use katlang_kernel::{
    Profile,
    diagnostics::{Issue, Problem, Severity},
    lexer::{Kind, MAX_NOTICES},
    parse,
    raw::{Binder, Binding, Declaration, Document, Form, Grouping, Node, Pattern, Scope},
};

fn read(text: &str) -> Document {
    parse(
        &text.encode_utf16().collect::<Vec<_>>(),
        MAX_NOTICES,
        Profile::Reference,
    )
}

fn clean(text: &str) -> Document {
    let doc = read(text);
    assert!(!doc.diagnostics.blocked(), "{text:?}");
    doc
}

fn root(doc: &Document) -> &Scope {
    &doc.tree.bodies[doc.root.expect("expected a retained root").0]
}

fn rows(doc: &Document) -> &[Node] {
    &doc.tree.bundles[root(doc).output.0]
}

fn form(doc: &Document, n: Node) -> Form {
    doc.tree.nodes[n.0].form
}

fn only(doc: &Document) -> Form {
    assert_eq!(rows(doc).len(), 1);
    form(doc, rows(doc)[0])
}

fn issue(doc: &Document, i: usize) -> Problem {
    let Issue::Syntax(p) = doc.diagnostics.prefix[i].issue else {
        panic!("expected syntax diagnostic")
    };
    p
}

#[test]
fn arithmetic_and_comparisons_retain_structure() {
    let doc = clean("2 + 3 * 4");
    let Form::Binary(Kind::Plus, _, rhs) = only(&doc) else {
        panic!("missing addition")
    };
    assert!(matches!(form(&doc, rhs), Form::Binary(Kind::Star, ..)));
    let doc = clean("a < b <= c");
    let Form::Comparison(_, chain) = only(&doc) else {
        panic!("missing chain")
    };
    assert_eq!(doc.tree.links[chain.0].len(), 2);
    let doc = clean("(a < b) <= c");
    let Form::Comparison(lhs, chain) = only(&doc) else {
        panic!("missing comparison")
    };
    assert_eq!(doc.tree.links[chain.0].len(), 1);
    assert!(matches!(form(&doc, lhs), Form::Comparison(..)));
    let doc = clean("not x > 3");
    let Form::Unary(Kind::KeywordNot, test) = only(&doc) else {
        panic!("prefix not")
    };
    assert!(matches!(form(&doc, test), Form::Comparison(..)));
    let doc = clean("-2 ^ 3 ^ -2");
    let Form::Unary(Kind::Minus, power) = only(&doc) else {
        panic!("prefix minus")
    };
    let Form::Binary(Kind::Caret, _, rhs) = form(&doc, power) else {
        panic!("power")
    };
    assert!(matches!(form(&doc, rhs), Form::Binary(Kind::Caret, ..)));
}

#[test]
fn physical_lines_and_separators() {
    let doc = clean("A*\nB");
    assert_eq!(rows(&doc).len(), 2);
    assert!(matches!(form(&doc, rows(&doc)[0]), Form::Spread(..)));
    assert!(matches!(
        only(&clean("A *\nB")),
        Form::Binary(Kind::Star, ..)
    ));
    let doc = read("A *\nB = 5");
    assert!(matches!(
        issue(&doc, 0),
        Problem::MissingOperand {
            after: Kind::Star,
            ..
        }
    ));
    assert_eq!(root(&doc).declarations.len(), 1);
    assert!(matches!(only(&clean("-2")), Form::Unary(Kind::Minus, _)));
    let detached = read("-\r2");
    assert_eq!(
        detached.diagnostics.errors, 1,
        "CR must separate minus from its operand"
    );
    assert!(matches!(issue(&detached, 0), Problem::DetachedMinus));
    let doc = read("1 2 3");
    assert_eq!(doc.diagnostics.errors, 2);
    for (i, start) in [(0, 2), (1, 4)] {
        assert!(matches!(issue(&doc, i), Problem::Unseparated));
        assert_eq!(
            doc.diagnostics.prefix[i]
                .location
                .expect("location")
                .start
                .0,
            start
        );
    }
    let doc = read("F(a, b) = a + b\nF(1 2)");
    assert!(matches!(issue(&doc, 0), Problem::Unseparated));
    let Form::Call(_, args) = only(&doc) else {
        panic!("missing call")
    };
    assert_eq!(doc.tree.bundles[args.0].len(), 2);
}

#[test]
fn owed_closer_is_still_available_to_its_parent() {
    let source = "F(a) = a\nA = F(1, )\nB = 2\nB";
    let doc = read(source);
    assert_eq!(doc.diagnostics.errors, 1);
    assert!(matches!(issue(&doc, 0), Problem::Unexpected(Kind::RParen)));
    assert_eq!(
        doc.diagnostics.prefix[0]
            .location
            .expect("location")
            .start
            .0,
        18
    );
    let declarations = &root(&doc).declarations;
    assert_eq!(declarations.len(), 3);
    assert!(matches!(declarations[1], Declaration::Property {name,..} if name.start.0==20));
    assert!(matches!(only(&doc), Form::Resolve(name) if name.start.0==26));

    let doc = read("A = F([1, 2)\nB = 2\nB");
    assert_eq!(
        doc.diagnostics.errors,
        1,
        "the list must leave the call's closing parenthesis, root declarations {}",
        root(&doc).declarations.len()
    );
    assert!(matches!(
        issue(&doc, 0),
        Problem::Expected(Kind::RBracket, Kind::RParen)
    ));
    assert_eq!(root(&doc).declarations.len(), 2);
    assert!(matches!(only(&doc), Form::Resolve(_)));
}

#[test]
fn recovered_string_cannot_be_a_module_target() {
    let doc = read("open \"abc\nB = 2\nB");
    assert!(doc.diagnostics.blocked());
    let open = doc.tree.bundles[root(&doc).opens.0][0];
    let Form::Call(callee, args) = form(&doc, open) else {
        panic!("load sugar")
    };
    assert!(matches!(form(&doc, callee), Form::Load));
    assert!(doc.tree.nodes[callee.0].span.is_none());
    assert!(matches!(
        form(&doc, doc.tree.bundles[args.0][0]),
        Form::Text {
            recovered: true,
            ..
        }
    ));
    assert!(
        matches!(root(&doc).declarations[0], Declaration::Property {name,..} if name.start.0==10)
    );
    assert!(matches!(only(&doc), Form::Resolve(_)));
}

#[test]
fn raw_heads_are_distinct_before_inference() {
    let doc = clean("F = x\nG() = x\nH(()) = x\nI([]) = x\nF");
    assert_eq!(root(&doc).declarations.len(), 4);
    assert!(matches!(
        root(&doc).declarations[0],
        Declaration::Property { .. }
    ));
    for i in 0..3 {
        let group = &doc.tree.groups[i];
        assert!(matches!(group.grouping, Grouping::Ordinary));
        let params = &doc.tree.patterns[group.branches[0].parameters.0];
        match i {
            0 => assert!(params.is_empty()),
            1 => assert!(matches!(params[..], [Pattern::Sequence(_, Some(_))])),
            _ => assert!(matches!(params[..], [Pattern::List(_, Some(_))])),
        }
    }
    let doc = clean("BasePrice = 100\nUnitPrice() = BasePrce + 5\nBasePrice");
    let branch = doc.tree.groups[0].branches[0];
    assert!(doc.tree.patterns[branch.parameters.0].is_empty());
    let body = &doc.tree.bodies[branch.body.0];
    let Form::Binary(Kind::Plus, lhs, _) = form(&doc, doc.tree.bundles[body.output.0][0]) else {
        panic!("later-stage diagnostic requires a retained name")
    };
    assert!(matches!(form(&doc,lhs), Form::Resolve(name) if name.end.0-name.start.0==8));
}

#[test]
fn family_key_preserves_constraints_and_numeric_values() {
    for pair in [
        "F(1) = 0\nF(1.0) = 1",
        "F(-0) = 0\nF(0e20) = 1",
        "F(1.2345678901234567890123456789012345) = 0\nF(1.234567890123456789012345678901234) = 1",
        "F(x,[x,*y]) = 0\nF(z,[z,*w]) = 1",
    ] {
        let doc = read(pair);
        assert!(
            matches!(issue(&doc, 0), Problem::DuplicateBranch(_)),
            "{pair}"
        );
    }
    let doc = clean("F(x,x) = 0\nF(a,b) = 1\nF(1,2) = 2");
    assert!(matches!(doc.tree.groups[0].grouping, Grouping::Conditional));
    assert_eq!(doc.diagnostics.prefix.len(), 1);
    assert!(matches!(
        issue(&doc, 0),
        Problem::Unreachable { line: 2, .. }
    ));
    assert!(matches!(
        doc.diagnostics.prefix[0].severity,
        Severity::Warning
    ));
}

#[test]
fn duplicate_binder_cannot_establish_a_catch_all() {
    let invalid_first = read("F(meta x)=1\nF(y)=2\nF(1)=3");
    assert_eq!(invalid_first.diagnostics.prefix.len(), 2);
    assert!(matches!(
        issue(&invalid_first, 0),
        Problem::DuplicateBranch(_)
    ));
    assert!(matches!(issue(&invalid_first, 1), Problem::FamilyMeta(_)));

    let plain_first = read("F(y)=1\nF(meta x)=2\nF(1)=3");
    assert_eq!(plain_first.diagnostics.prefix.len(), 3);
    assert!(matches!(
        issue(&plain_first, 0),
        Problem::DuplicateBranch(_)
    ));
    assert!(matches!(
        issue(&plain_first, 1),
        Problem::Unreachable { line: 1, .. }
    ));
    assert!(matches!(issue(&plain_first, 2), Problem::FamilyMeta(_)));
}

#[test]
fn collector_spread_and_view_boundaries() {
    let doc = clean("F(*xs, y, z) = xs\nF((), ()*, ((),()))");
    let params = &doc.tree.patterns[doc.tree.groups[0].branches[0].parameters.0];
    assert!(matches!(
        params[0],
        Pattern::Bind(Binding {
            binder: Binder::Collect(_),
            ..
        })
    ));
    let Form::Call(_, args) = only(&doc) else {
        panic!("call")
    };
    let supply = &doc.tree.bundles[args.0];
    assert!(matches!(form(&doc, supply[0]), Form::Empty));
    let Form::Spread(inner, _) = form(&doc, supply[1]) else {
        panic!("spread")
    };
    assert!(matches!(form(&doc, inner), Form::Empty));
    assert!(matches!(form(&doc, supply[2]), Form::Capture(_)));
}

#[test]
fn written_count_and_dropped_errors() {
    let source = "a, b = [1]\nc, d = (1, 2)\ne, f = [[1,2]]*\n";
    let doc = clean(source);
    assert_eq!(doc.diagnostics.prefix.len(), 1);
    assert!(matches!(
        issue(&doc, 0),
        Problem::AssignmentCount { actual: 1, .. }
    ));
    let short = parse(
        &format!("{source}1 2").encode_utf16().collect::<Vec<_>>(),
        1,
        Profile::Native,
    );
    assert!(matches!(
        short.diagnostics.prefix[0].severity,
        Severity::Warning
    ));
    assert!(matches!(short.diagnostics.dropped, Some(Severity::Error)));
    assert!(short.diagnostics.blocked());
}

#[test]
fn weighted_limits_are_separate_from_source_length() {
    for count in [4095, 4096, 4097, 8193] {
        let doc = clean(&format!("{}true", " ".repeat(count - 4)));
        assert!(matches!(only(&doc), Form::Boolean(true)));
    }
    for n in [255, 256, 257] {
        let doc = read(&format!("{}1", "1+".repeat(n)));
        if n <= 256 {
            assert_eq!(doc.height, Some(n + 2));
            assert!(!doc.diagnostics.blocked());
        } else {
            assert!(doc.root.is_none());
            assert!(matches!(issue(&doc, 0), Problem::Chain));
        }
    }
    let deep = format!("{}(){}", "(".repeat(2047), ")".repeat(2047));
    assert!(matches!(issue(&read(&deep), 0), Problem::Nesting));
    let native = parse(
        &deep.encode_utf16().collect::<Vec<_>>(),
        MAX_NOTICES,
        Profile::Native,
    );
    assert!(matches!(only(&native), Form::Empty));
}

#[test]
fn open_recovery_preserves_the_reported_expression() {
    let doc = read("open T.f() *, B");
    let Problem::DetachedSpread(reported) = issue(&doc, 0) else {
        panic!("missing detached spread")
    };
    assert!(matches!(
        form(&doc, reported),
        Form::Dot {
            arguments: Some(_),
            ..
        }
    ));
    let targets = &doc.tree.bundles[root(&doc).opens.0];
    assert_eq!(targets.len(), 2);
    assert!(matches!(
        form(&doc, targets[0]),
        Form::Dot {
            arguments: None,
            ..
        }
    ));
}

#[test]
fn grouping_does_not_rewrite_a_completed_row() {
    // All three retained rows denote the same expression. Each use owns
    // its written extent, and none of them changes the identifier span.
    let doc = clean("((x))");
    let mut extents = Vec::new();
    for scope in &doc.tree.bodies {
        let [n] = doc.tree.bundles[scope.output.0].as_slice() else {
            panic!("expected a singleton row");
        };
        let row = doc.tree.nodes[n.0];
        let Form::Resolve(name) = row.form else {
            panic!("a group must not introduce a wrapper");
        };
        assert_eq!((name.start.0, name.end.0), (2, 3));
        let span = row.written.expect("a written use");
        extents.push((span.start.0, span.end.0));
    }
    assert_eq!(extents, [(0, 5), (1, 4), (2, 3)]);
}

#[test]
fn depth_budget_reports_survive_omission() {
    let count = "+x".repeat(212);
    let structure = format!("[[x{count}+x]{count}]{count}");
    let chain = format!("x{count}{}", "+x".repeat(45));
    let nest = format!("{}x{}", "(".repeat(97), ")".repeat(97));
    for (row, expected) in [
        (structure, [false, false, false, true]),
        (chain, [false, false, true, false]),
        (nest, [false, true, false, false]),
        ("x".to_owned(), [false; 4]),
        (
            " ".repeat(katlang_kernel::lexer::MAX_SOURCE),
            [true, false, false, false],
        ),
    ] {
        let input: Vec<_> = format!("a,b=1\n{row}").encode_utf16().collect();
        for cap in [0, 1, 2] {
            let doc = parse(&input, cap, Profile::Reference);
            let found = doc.diagnostics.limits;
            assert_eq!(
                [found.source, found.nesting, found.chain, found.structure],
                expected
            );
            let limited = expected.contains(&true);
            assert_eq!(doc.diagnostics.blocked(), limited);
            assert_eq!(doc.root.is_none(), limited);
            if cap == 1 && limited && !found.source {
                assert!(matches!(
                    doc.diagnostics.prefix[0].severity,
                    Severity::Warning
                ));
                assert!(matches!(doc.diagnostics.dropped, Some(Severity::Error)));
            }
        }
    }
}
