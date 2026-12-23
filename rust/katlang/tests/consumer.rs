//! Public consumer of the [one-row fragment][law]. No kernel imports.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#collecting-parameters

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "test code"
)]

use katlang::{DiagnosticCode, ErrorCode, EvalError, Outcome, Position, View, eval};

fn success(source: &str, raw: &str, display: &str) {
    let run = eval(source);
    let Outcome::Success { value, emitted } = run.outcome else {
        panic!("{source}: {run:?}")
    };
    assert_eq!(emitted, 1);
    assert_eq!(value.raw(), raw, "{source}");
    assert_eq!(value.to_string(), display);
}

#[test]
fn single_value_and_selective_demand() {
    success("Id(a) = a\nId(true)", "true", "true");
    success("K(a) = true\nK(K())", "true", "true");
    success("F(a) = a\nF(())", "S[]", "()");
    success("Middle(a, *xs, z) = xs\nMiddle(false, true)", "L[]", "[]");
    success(
        "Middle(a, *xs, z) = xs\nMiddle(true, false, true)",
        "L[false]",
        "[false]",
    );
    success(
        "F(*all)=all\nF(false,()*,true,())",
        "L[false, true, S[]]",
        "[false, true, ()]",
    );
    success("F(*all)=all\nF((F()),F()*,())", "L[L[], S[]]", "[[], ()]");
    success(
        "F(*xs)=xs\nF(true*,false*,()*,())",
        "L[true, false, S[]]",
        "[true, false, ()]",
    );
    let Outcome::Success { value, .. } = eval("F(*x)=x\nF(())").outcome else {
        panic!()
    };
    let View::List(items) = value.view() else {
        panic!()
    };
    assert_eq!(items.len(), 1);
    assert_eq!(items[0].view(), View::EmptySequence);
}

#[test]
fn classified_arity_and_original_blame() {
    for (source, name, actual, column, end, frames) in [
        ("Id(a) = a\nId(Id())", "Id", 0, 4, 8, 2),
        ("Id(a) = a\nId(Id(), false)", "Id", 2, 1, 16, 1),
        ("Id(a) = a\nId(false, Id()*)", "Id", 0, 11, 15, 2),
        ("F(a) = a\nF(()*)", "F", 0, 1, 7, 1),
        ("G(a)=a\nG((G()))", "G", 0, 3, 8, 2),
        ("F(a)=a\nF(\rF()*)", "F", 0, 3, 6, 2),
    ] {
        let run = eval(source);
        let Outcome::EvalError(error) = run.outcome else {
            panic!("{run:?}")
        };
        assert_eq!(error.code, ErrorCode::ArityMismatch);
        assert_eq!(
            error.inner,
            EvalError::ArityMismatch {
                expected: 1,
                actual
            }
        );
        assert_eq!(
            (
                error.span.start.line,
                error.span.start.column,
                error.span.end.column
            ),
            (2, column, end),
            "{source}"
        );
        assert_eq!(error.contexts.len(), frames);
        for frame in error.contexts {
            assert_eq!(frame.callee, name);
            assert_eq!(frame.span, error.span);
        }
        assert!(run.publication.is_none());
    }
    let Outcome::EvalError(error) = eval("First(a,*xs,z)=a\nFirst(true)").outcome else {
        panic!()
    };
    assert_eq!(
        error.inner,
        EvalError::VariadicArityMismatch {
            callee: "First".to_owned(),
            minimum: 2,
            actual: 1,
        }
    );
}

#[test]
fn committed_errors_never_evaluate_a_recovery() {
    let bad = "Id(a) = a\nId(true, )";
    let Outcome::ParseError(issue) = eval(bad).outcome else {
        panic!()
    };
    assert_eq!(issue.code, DiagnosticCode::UnexpectedToken);
    assert_eq!(issue.error_code, ErrorCode::UnexpectedToken);
    assert_eq!(issue.message, "Unexpected ')'.");
    assert_eq!(
        issue.span.start,
        Position {
            offset: 19,
            line: 2,
            column: 10
        }
    );
    assert_eq!(
        issue.span.end,
        Position {
            offset: 20,
            line: 2,
            column: 11
        }
    );

    let run = eval("Z()=true\nZ(Z()*, )");
    assert!(matches!(run.outcome, Outcome::ParseError(_)));
    assert!(run.publication.is_none());
    let Outcome::ParseError(issue) = eval("First(*a,*b)=true\nFirst()").outcome else {
        panic!()
    };
    assert_eq!(issue.code, DiagnosticCode::InvalidCollectingBinding);
    assert_eq!(issue.error_code, ErrorCode::InvalidCollectingBinding);
    assert_eq!((issue.span.start.column, issue.span.end.column), (1, 6));
    let Outcome::ParseError(issue) = eval("F(x)=x\r\nF(\u{2005}true,\r\u{2028})").outcome else {
        panic!()
    };
    assert_eq!(
        issue.span.start,
        Position {
            offset: 18,
            line: 2,
            column: 10
        }
    );
}

#[test]
fn parameter_names_and_two_distinct_suffix_cells() {
    for name in [
        "_", "_2", "Inner", "count", "map", "Math", "Id", "f0", "tick",
    ] {
        for space in ["", " ", "\t", "\u{00a0}", "\u{3000}", "\u{205f}\r"] {
            for (head, values, expected) in [
                ("a,*xs,b,c", "(),false,(),true,false", "true"),
                ("*xs,b,c", "true,false", "true"),
                ("b,c,*xs", "true,false,()", "true"),
                ("a,*xs,b,c", "true,(),false,true", "false"),
            ] {
                let code = format!(
                    "\n{name}{space}({head}){space}={space}((b))\r\n\n{space}{name}({values})\n"
                );
                success(&code, expected, expected);
            }
        }
    }
    success("F(F)=F\nF(true)", "true", "true");
    success("__(_1)=_1\n__(false)", "false", "false");
    // The negative control redirects position 1 to 0 without changing the binder.
    success("R(*m,s,t)=t\nR(true,false)", "false", "false");
    success("R(*m,s,t)=t\nR(false,true)", "true", "true");
}

#[test]
fn zero_supply_publishes_once_and_preserves_a_failure() {
    for (source, name, value) in [
        ("Z()=true\nZ()", "Z", "true"),
        ("F(*xs)=xs\nF(()*)", "F", "L[]"),
        ("F(*xs)=xs\nF(F()*,true,F())", "F", "L[]"),
        ("F()=()\nF(F()*,F()*)", "F", "S[]"),
    ] {
        let run = eval(source);
        assert!(matches!(run.outcome, Outcome::Success { .. }));
        let entry = run.publication.unwrap();
        assert_eq!(entry.name, name);
        assert_eq!(entry.value.raw(), value);
    }
    let run = eval("F()=true\nF(F(),F()*)");
    assert!(matches!(run.outcome, Outcome::EvalError(_)));
    assert_eq!(run.publication.unwrap().value.view(), View::Boolean(true));
    assert!(eval("F()=true\nF(F())").publication.is_none());
}

#[test]
fn bounded_iterative_processing_and_separate_limits() {
    let grouped = format!("{}true{}", "(".repeat(2046), ")".repeat(2046));
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            success(&grouped, "true", "true");
            assert!(matches!(
                eval(&format!("{grouped} ")).outcome,
                Outcome::Unsupported { .. }
            ));
            // The execution limit follows syntax. An unfinished group is
            // rejected before projection, and a whole-document refusal is unlocated.
            let incomplete = eval(&"(".repeat(4096));
            let Outcome::SyntaxErrors(errors) = incomplete.outcome else {
                panic!("unfinished groups")
            };
            assert_eq!(errors[0].code, DiagnosticCode::NestingTooDeep);
            assert_eq!(errors[0].span.unwrap().start.offset, 2048);
            let long = eval(&"().".repeat(1_000_000));
            let Outcome::SyntaxErrors(errors) = long.outcome else {
                panic!("source length")
            };
            assert_eq!(errors[0].code, DiagnosticCode::SourceLengthExceeded);
            assert_eq!(errors[0].span, None);
            assert!(errors[0].message.contains("3000000 UTF-16 code units"));
        })
        .unwrap()
        .join()
        .unwrap();
    for source in [
        "",
        "1",
        "1 + 1",
        "false,true",
        "['text']",
        "open Math\ntrue",
        "F(a,a)=a\nF(true,true)",
        "F(a)=x\nF(false)",
        "G()=true\nF()",
        "F(x)=x\nF(F(true))",
        "MinDecimalPlaces()=true\nMinDecimalPlaces()",
        "Y(x)=x\nY(Z())",
        "F()=true\nF()\nF()",
    ] {
        assert!(
            matches!(eval(source).outcome, Outcome::Unsupported { .. }),
            "{source}"
        );
    }
}

#[test]
fn nested_failure_blames_the_first_selected_call() {
    for (source, column) in [
        ("F(a)=a\nF(F()*,F()*)", 3),
        ("F(a,b)=b\nF(F(),F())", 7),
        ("F(a,*xs,z)=xs\nF(F(),true,F(),F(),true)", 12),
    ] {
        let Outcome::EvalError(error) = eval(source).outcome else {
            panic!()
        };
        assert_eq!(error.span.start.column, column);
        assert_eq!(error.span.end.column, column + 3);
        assert_eq!(error.contexts.len(), 2);
    }
}

#[test]
fn one_diagnostic_per_malformed_head_or_trailing_comma() {
    for source in [
        "I(*a,*b)=a\nI(I()*)",
        "First(*a,*b,*c)=a\nFirst()",
        "F(*a,*b,*c,*d,*e)=true\nF(true)",
    ] {
        let run = eval(source);
        assert!(run.publication.is_none());
        let Outcome::ParseError(diagnostic) = run.outcome else {
            panic!("{source}: {run:?}")
        };
        assert_eq!(diagnostic.code, DiagnosticCode::InvalidCollectingBinding);
        assert_eq!(
            (diagnostic.span.start.line, diagnostic.span.start.column),
            (1, 1)
        );
    }
    for source in [
        "Z()=true\nZ(Z()*, )",
        "F(*xs)=xs\nF(true, )",
        "F(*xs)=xs\nF(F()*, )",
    ] {
        let run = eval(source);
        assert!(run.publication.is_none());
        let Outcome::ParseError(diagnostic) = run.outcome else {
            panic!("{source}: {run:?}")
        };
        assert_eq!(diagnostic.code, DiagnosticCode::UnexpectedToken);
        assert_eq!(
            (diagnostic.span.start.line, diagnostic.span.start.column),
            (2, 9)
        );
    }
}

#[test]
fn limit_messages_describe_the_boundary_that_was_crossed() {
    for (source, reason) in [
        (
            "F(a)=G(a)\nF(true)",
            "calls in the declaration body are not supported yet",
        ),
        (
            "F(a)=a\nF(F(true))",
            "nested calls must have an empty argument list",
        ),
    ] {
        assert_eq!(eval(source).outcome, Outcome::Unsupported { reason });
    }
}

#[test]
fn long_names_are_bounded_only_in_call_diagnostics() {
    let edge = "a".repeat(512);
    for (name, shown) in [
        (edge.clone(), edge.clone()),
        (format!("{edge}b"), format!("{edge}…")),
        ("a".repeat(1000), format!("{edge}…")),
    ] {
        let run = eval(&format!("{name}(a,*xs)=a\n{name}({name}())"));
        let Outcome::EvalError(error) = run.outcome else {
            panic!()
        };
        assert_eq!(
            error.inner,
            EvalError::VariadicArityMismatch {
                callee: shown.clone(),
                minimum: 1,
                actual: 0
            }
        );
        assert_eq!(error.contexts.len(), 2);
        for frame in error.contexts {
            assert_eq!(frame.callee, shown);
        }
        let call = format!("while evaluating call to {shown}: ");
        assert_eq!(
            error.message,
            format!(
                "{call}{call}Callable `{shown}(a, *xs)` expects at least 1 item, but received 0 items."
            )
        );

        let run = eval(&format!("{name}()=true\n{name}({name}()*)"));
        assert_eq!(run.publication.unwrap().name, name);
        let Outcome::EvalError(error) = run.outcome else {
            panic!()
        };
        assert_eq!(
            error.message,
            format!("Callable `{shown}` expects 0 arguments, but was called with 1 argument.")
        );

        let run = eval(&format!("F({name})=()\nF()"));
        let Outcome::EvalError(error) = run.outcome else {
            panic!()
        };
        assert_eq!(
            error.message,
            format!("Callable `F({name})` expects 1 argument, but was called with 0 arguments.")
        );
    }
    let run = eval(&format!("{edge}a(x)=x\n{edge}b(true)"));
    assert!(matches!(run.outcome, Outcome::Unsupported { .. }));
}

#[test]
fn syntax_precedes_out_of_fragment_implementation_limits() {
    // All these worksheets used to stop at M2's implementation limit.
    // These are syntax errors at Parser.ParseSyntax, before elaboration.
    for (source, codes) in [
        ("()()", vec![DiagnosticCode::UnseparatedSameLineItem]),
        ("() *", vec![DiagnosticCode::UnexpectedToken]),
        ("😀", vec![DiagnosticCode::UnexpectedCharacter]),
        (
            "F(*a,*b)=true\nF(true,)",
            vec![
                DiagnosticCode::InvalidCollectingBinding,
                DiagnosticCode::UnexpectedToken,
            ],
        ),
        (
            "F(* xs)=xs\nF()",
            vec![DiagnosticCode::InvalidCollectMarker],
        ),
        (
            "F(x)=x\nF( () * )",
            vec![DiagnosticCode::InvalidSpreadMarker],
        ),
        (
            "F(a)=a\nF(true, )\n1",
            vec![DiagnosticCode::UnexpectedToken],
        ),
        ("f()=true\nf(,)", vec![DiagnosticCode::UnexpectedToken]),
        (
            "load(a)=a\nload(false)",
            vec![DiagnosticCode::ReservedLoadBinding],
        ),
    ] {
        let run = eval(source);
        assert!(run.publication.is_none());
        let actual = match run.outcome {
            Outcome::SyntaxErrors(messages) => messages.iter().map(|d| d.code).collect(),
            Outcome::ParseError(diagnostic) => vec![diagnostic.code],
            Outcome::Success { .. }
            | Outcome::EvalError(_)
            | Outcome::Unsupported { .. }
            | Outcome::InternalFailure => panic!("missing syntax refusal for {source}"),
        };
        assert_eq!(actual, codes, "{source}");
    }
}
