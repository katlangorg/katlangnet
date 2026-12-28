//! [Process contract][cli] for the binary built by this workspace.
//!
//! [cli]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/cli.md#output-and-exit-status

#![allow(clippy::unwrap_used, clippy::panic, reason = "test code")]

use std::process::{Command, Output};

fn invoke(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_katlang"))
        .args(args)
        .output()
        .unwrap()
}

fn check(source: &str, status: i32, line: &str) {
    let output = invoke(&["eval", source]);
    let newline = if cfg!(windows) { "\r\n" } else { "\n" };
    let expected = format!("{line}{newline}");
    assert_eq!(output.status.code(), Some(status), "{source}");
    if status == 0 {
        assert_eq!(output.stdout, expected.as_bytes(), "{source}");
        assert!(output.stderr.is_empty());
    } else {
        assert!(output.stdout.is_empty());
        assert_eq!(output.stderr, expected.as_bytes(), "{source}");
    }
}

#[test]
fn single_source_argument_and_native_newline() {
    for (source, line) in [
        ("Id(a) = a\nId(true)", "true"),
        ("K(a) = true\nK(K())", "true"),
        ("F(a) = a\nF(())", "()"),
        ("R(*m,s,t)=t\nR(true,false)", "false"),
        ("R(*m,s,t)=t\nR(false,true)", "true"),
        ("Middle(a, *xs, z) = xs\nMiddle(false, true)", "[]"),
        (
            "Middle(a, *xs, z) = xs\nMiddle(true, false, true)",
            "[false]",
        ),
        ("F(*xs)=xs\nF((F()), ()*, (),true)", "[[], (), true]"),
        ("\nT(a,*s,b,c)=((c))\r\n\n  T(T(),true,false)", "false"),
        ("_ ()=false\n_()", "false"),
    ] {
        check(source, 0, line);
    }
}

#[test]
fn diagnostic_coordinates_payload_and_call_context() {
    for (source, line) in [
        (
            "F(a)=a\nF(F()*,F()*)",
            "[2:3] while evaluating call to F: Callable `F(a)` expects 1 argument, but was called with 0 arguments.",
        ),
        (
            "F(a,b)=b\nF(F(),F())",
            "[2:7] while evaluating call to F: Callable `F(a, b)` expects 2 arguments, but was called with 0 arguments.",
        ),
        (
            "First(*a,*b,*c)=a\nFirst()",
            "[1:1] Only one collecting binding is allowed per pattern level.",
        ),
        ("F(*xs)=xs\nF(F()*, )", "[2:9] Unexpected ')'."),
        (
            "Id(a) = a\nId(Id())",
            "[2:4] while evaluating call to Id: Callable `Id(a)` expects 1 argument, but was called with 0 arguments.",
        ),
        (
            "Id(a) = a\nId(Id(), false)",
            "[2:1] Callable `Id(a)` expects 1 argument, but was called with 2 arguments.",
        ),
        (
            "Id(a) = a\nId(false, Id()*)",
            "[2:11] while evaluating call to Id: Callable `Id(a)` expects 1 argument, but was called with 0 arguments.",
        ),
        (
            "F(a) = a\nF(()*)",
            "[2:1] Callable `F(a)` expects 1 argument, but was called with 0 arguments.",
        ),
        ("Id(a) = a\nId(true, )", "[2:10] Unexpected ')'."),
        (
            "F(x)=x\r\nF(\u{2005}true,\r\u{2028})",
            "[2:10] Unexpected ')'.",
        ),
        (
            "F(a,*xs,z)=xs\nF(true,F(),false)",
            "[2:8] while evaluating call to F: while evaluating call to F: Callable `F(a, *xs, z)` expects at least 2 items, but received 0 items.",
        ),
        (
            "First(a,*xs,z)=a\nFirst(true)",
            "[2:1] while evaluating call to First: Callable `First(a, *xs, z)` expects at least 2 items, but received 1 item.",
        ),
        (
            "Z()=true\nZ((Z())*)",
            "[2:1] Callable `Z` expects 0 arguments, but was called with 1 argument.",
        ),
        (
            "First(*a,*b)=true\nFirst()",
            "[1:1] Only one collecting binding is allowed per pattern level.",
        ),
    ] {
        check(source, 1, line);
    }
}

#[test]
fn usage_and_implementation_limits_are_failures() {
    for args in [
        vec![],
        vec!["run", "true"],
        vec!["eval"],
        vec!["eval", "false", "true"],
    ] {
        let output = invoke(&args);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with(b"Usage:"));
        assert_eq!(output.status.code(), Some(1));
    }
    check(
        "42",
        1,
        "katlang: implementation limit: elaboration or execution outside the single-row fragment",
    );
    assert!(invoke(&["eval", "--", "true"]).status.success());
}

#[test]
fn double_dash_separates_options_from_source() {
    let newline = if cfg!(windows) { "\r\n" } else { "\n" };
    for token in ["--help", "--version", "--no-such-option", "--"] {
        let usage = invoke(&["eval", token]);
        assert_eq!(usage.status.code(), Some(1));
        assert!(usage.stdout.is_empty());
        assert_eq!(
            usage.stderr,
            format!("Usage: katlang eval [--] <source>{newline}").as_bytes()
        );

        let source = invoke(&["eval", "--", token]);
        assert_eq!(source.status.code(), Some(1));
        assert!(source.stdout.is_empty());
        if token == "--" {
            let message = "[1:2] Unary '-' must be directly attached to its operand: write '-2' \
                           for negation. Binary subtraction needs a preceding left operand.";
            assert_eq!(source.stderr, format!("{message}{newline}").as_bytes());
        } else {
            assert!(source.stderr.starts_with(b"katlang: implementation limit:"));
        }
    }
    check(
        "-1",
        1,
        "katlang: implementation limit: elaboration or execution outside the single-row fragment",
    );
}

#[test]
fn long_callee_in_a_fixed_arity_diagnostic() {
    let edge = "N".repeat(512);
    let name = format!("{edge}X");
    check(
        &format!("{name}(a)=a\n{name}()"),
        1,
        &format!(
            "[2:1] Callable `{edge}…(a)` expects 1 argument, but was called with 0 arguments."
        ),
    );
}

#[test]
fn raw_diagnostic_errors_are_printed_without_warnings() {
    let line = "[3:1] Unexpected ')' at the top level. There is no open '(' for it to close.";
    check("a, b = 1\nB = 2\n)", 1, line);
    check("F(x) = 1\nF(0) = 2\n)", 1, line);

    // Keep an overflow marker only if the omitted suffix contains an error.
    let warnings = (0..1000)
        .map(|i| format!("a{i},b{i}=1\n"))
        .collect::<String>();
    check(
        &format!("{warnings})"),
        1,
        "Diagnostic limit of 1000 diagnostics reached: later diagnostics were omitted.",
    );
    check(
        &format!(")\n{warnings}"),
        1,
        "[1:1] Unexpected ')' at the top level. There is no open '(' for it to close.",
    );
}

#[test]
fn raw_diagnostic_quotes_cannot_control_a_terminal() {
    let output = invoke(&[
        "eval",
        "'A\u{1b}\u{202e}\u{2028}\u{2029}\u{e0001}Ž🦀' *, false",
    ]);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let line = String::from_utf8(output.stderr).unwrap();
    assert_eq!(line.lines().count(), 1);
    assert!(
        line.contains(r"'A\u001B\u202E\u2028\u2029\uDB40\uDC01Ž🦀'*"),
        "{line:?}"
    );
}

#[test]
fn raw_call_in_the_body_needs_later_execution() {
    check(
        "F(a)=F(a)\nF(true)",
        1,
        "katlang: implementation limit: calls in the declaration body are not supported yet",
    );
}

#[test]
fn a_program_that_is_too_deep_to_run_is_a_located_refusal() {
    let source = format!("X() = {}1\nX", "-".repeat(297));
    check(
        &source,
        1,
        "[1:304] Structural AST depth limit of 300 weighted units was exceeded: the program tree is nested too deeply to process safely. This is separate from the runtime recursion limit on algorithm invocations. Split the program into smaller properties",
    );
}

#[test]
fn a_limit_of_the_analysis_is_explained_without_a_place() {
    let mut source = "Cap(meta op) = op\nId(v) = v\nD(z) = z\n".to_owned();
    for i in 0..62 {
        let next = (i + 1) % 62;
        source.push_str(&format!(
            "L{i} = Cap(Id(K{i} + 0)).Algorithm\nK{i} = L{next}.repeat(D) + 0\n"
        ));
    }
    source.push('0');
    check(
        &source,
        1,
        "Static structure analysis exceeded its resource bound. Signature selection would enumerate 2^62 classifications of .Algorithm links. This limit is fixed: the count doubles with each .Algorithm link classified together, and 2^62 or more is refused whatever the size of the program or the host's static-structure envelope, so no host setting raises or lowers it.",
    );
}

#[test]
fn an_undeclared_callee_is_a_located_refusal() {
    check(
        "F(a)=G(a)\nF(true)",
        1,
        "[1:6] Identifier 'G' is used in an explicitly parameterized algorithm, but it is not declared in the parameter list.\\u000D\\u000AExplicit parameter lists are closed. Declare the parameter explicitly or define a visible property/opened name.",
    );
}
