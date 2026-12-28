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

#[test]
fn exact_half_of_the_least_subnormal_is_invalid() {
    for source in ["5.0e-6177", "0.00_5_0e-6_174"] {
        let Outcome::SyntaxErrors(issues) = eval(source).outcome else {
            panic!("expected underflow for {source}")
        };
        assert_eq!(issues.len(), 1);
        let issue = &issues[0];
        assert_eq!(issue.code, DiagnosticCode::InvalidNumberLiteral);
        assert_eq!(issue.phase, katlang::Phase::Lexer);
        assert_eq!(issue.severity, katlang::Severity::Error);
        assert_eq!(issue.span.unwrap().start.offset, 0);
        assert_eq!(issue.span.unwrap().end.offset, source.len());
        assert_eq!(
            issue.message,
            "Number literal is too small to represent as a nonzero value."
        );
    }
    assert!(matches!(
        eval("6e-6177").outcome,
        Outcome::Unsupported { .. }
    ));
}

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
        "F(a)=[a]\nF(false)",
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

/// A written parameter list is closed. [Name resolution][closed] refuses the
/// body before the limits of execution apply.
///
/// [closed]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/syntax.md#the-explicitly-empty-parameter-list
#[test]
fn a_closed_body_is_resolved_before_execution_limits() {
    for (source, name) in [("F(a)=x\nF(false)", 'x'), ("F(a)=G(a)\nF(true)", 'G')] {
        let run = eval(source);
        assert!(run.publication.is_none());
        let Outcome::SyntaxErrors(issues) = run.outcome else {
            panic!("missing refusal for {source}")
        };
        assert_eq!(issues.len(), 1);
        let issue = &issues[0];
        assert_eq!(issue.code, DiagnosticCode::UndeclaredIdentifier);
        assert_eq!(issue.phase, katlang::Phase::Detection);
        let span = issue.span.unwrap();
        assert_eq!((span.start.offset, span.end.offset), (5, 6));
        assert!(issue.message.starts_with(&format!("Identifier '{name}' ")));
    }
}

#[test]
fn limit_messages_describe_the_boundary_that_was_crossed() {
    for (source, reason) in [
        (
            "F(a)=F(a)\nF(true)",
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
fn short_members_use_ordinal_case_before_the_spelling_distance() {
    for (member, typo, suggest) in [
        ("ᾼ", "ᾳ", true),
        ("ᾳ", "ᾼ", true),
        ("S", "ſ", false),
        ("Saa", "ſaa", true),
        ("Sad", "ſat", true),
        ("ẞ", "ß", false),
        ("I", "ı", false),
        ("Σ", "ς", true),
    ] {
        let source = format!("M = {{ {member} = 1 }}\nF() = M.{typo}\n0");
        let Outcome::SyntaxErrors(list) = eval(&source).outcome else {
            panic!("expected an unresolved member in {source}")
        };
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].code, DiagnosticCode::UndeclaredIdentifier);
        let message = &list[0].message;
        assert_eq!(message.contains("Did you mean"), suggest, "{source}");
        if suggest {
            assert!(message.ends_with(&format!("Did you mean 'M.{member}'?")));
        }
    }
}

#[test]
fn the_diagnostic_budget_applies_to_the_rendered_name() {
    fn check(source: &str, code: DiagnosticCode, expected: &str) {
        let Outcome::SyntaxErrors(issues) = eval(source).outcome else {
            panic!("expected a front-end refusal")
        };
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, code);
        assert!(issues[0].message.contains(expected), "{:?}", issues[0]);
    }

    for size in [511, 512, 513] {
        let n = "T".repeat(size);
        let shown = if size == 513 {
            format!("{}…", "T".repeat(512))
        } else {
            n.clone()
        };
        check(
            &format!("{n}(x) = {{ public V = x + 1\n0 }}\n{n}.V"),
            DiagnosticCode::LocalOnlyProperty,
            &format!("on `{shown}` is local-only because it depends on parameter 'x' of `{n}`"),
        );
        check(
            &format!("open {n}.X\n{n} = {{ public Y = 1 }}\n0"),
            DiagnosticCode::UnresolvedOpenTarget,
            &format!("cannot be opened because '{n}' has no property named 'X'"),
        );
        for (row, code) in [
            ("A = ", DiagnosticCode::UnliftableClauseFamily),
            ("A() = ", DiagnosticCode::UnforwardableCallable),
        ] {
            let suffix = if row == "A = " { " + 1" } else { "" };
            check(
                &format!("{n}(0) = 1\n{n}(1) = 2\n{row}{n}{suffix}\n0"),
                code,
                &format!("clause family '{shown}' has no"),
            );
        }
        check(
            &format!("{n}(k) = k\nA() = {n}\n0"),
            DiagnosticCode::UnforwardableParameter,
            &format!("'{shown}' is forwarded by name"),
        );
        check(
            &format!("Join({n}, {n}) = 0\nJoin(0, 0) = 1\nX = Join + 0\n0"),
            DiagnosticCode::UnliftableClauseFamily,
            &format!("would both be named '{}….", "T".repeat(511)),
        );
    }

    let long = "a".repeat(510);
    check(
        &format!("F(x) = '{long}😀'.foo\n0"),
        DiagnosticCode::UndeclaredIdentifier,
        &format!("on `'{long}…`, so `'{long}…` is the call"),
    );
    let path = "T".repeat(510);
    check(
        &format!("open {path}.Lib.X\n{path} = {{ public Lib = {{ public Y = 1 }} }}\n0"),
        DiagnosticCode::UnresolvedOpenTarget,
        &format!("cannot be opened because '{path}.Lib' has no property named 'X'"),
    );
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
fn the_block_around_a_program_counts_toward_its_depth() {
    use katlang::host::{Phase, Reason};
    for (count, admitted) in [(98, true), (99, false), (100, false)] {
        let source = format!("X() = 1{}\ntrue", ".count".repeat(count));
        let run = eval(&source);
        assert!(run.warnings.is_empty());
        match run.outcome {
            Outcome::Unsupported { .. } => assert!(admitted, "{count}"),
            Outcome::AdmissionError(found) => {
                let refusal = found.refusal;
                assert!(!admitted, "{count}");
                assert_eq!(refusal.phase, Phase::Structure);
                assert_eq!(refusal.reason, Reason::AstDepthLimitExceeded(300));
                if count == 99 {
                    assert_eq!(refusal.range, Some((6, 7)));
                    assert_eq!(
                        found.span.map(|s| (s.start.line, s.start.column)),
                        Some((1, 7))
                    );
                }
            }
            Outcome::Success { .. }
            | Outcome::ParseError(_)
            | Outcome::SyntaxErrors(_)
            | Outcome::EvalError(_)
            | Outcome::InternalFailure => panic!("{count}: {:?}", run.outcome),
        }
    }
}

#[test]
fn a_refused_program_keeps_its_warnings() {
    let source = format!("F(x) = 1\nF(0) = 2\n1{}", ".count".repeat(100));
    let run = eval(&source);
    assert!(matches!(run.outcome, Outcome::AdmissionError(_)));
    assert!(run.publication.is_none());
    assert_eq!(run.warnings.len(), 1);
    assert_eq!(
        run.warnings[0].code,
        DiagnosticCode::UnreachableClauseAfterCatchAll
    );
    assert_eq!(run.warnings[0].severity, katlang::Severity::Warning);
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
        // The module request in the last row is a second, independent error.
        (
            "load(a)=a\nload(false)",
            vec![
                DiagnosticCode::ReservedLoadBinding,
                DiagnosticCode::LoadElaborationUnavailable,
            ],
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
            | Outcome::AdmissionError(_)
            | Outcome::InternalFailure => panic!("missing syntax refusal for {source}"),
        };
        assert_eq!(actual, codes, "{source}");
    }
}
