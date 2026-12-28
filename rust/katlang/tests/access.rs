//! The [never-passing read][law] is checked only after prior validation.
//! conformance: never-passing-read-in-untaken-branch, open-reference-checked-where-it-is-opened.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang::{DiagnosticCode as Code, Outcome, Phase, eval};

fn denied(source: &str) -> Vec<(u32, String)> {
    let result = eval(source);
    assert!(result.publication.is_none());
    let Outcome::SyntaxErrors(errors) = result.outcome else {
        panic!("{source}")
    };
    assert!(!errors.is_empty());
    errors
        .into_iter()
        .map(|d| {
            assert_eq!(d.code, Code::LocalOnlyProperty, "{d:?}");
            assert_eq!(d.phase, Phase::Exposure);
            (
                u32::try_from(d.span.unwrap().start.line).unwrap(),
                d.message,
            )
        })
        .collect()
}

#[test]
fn unused_alias_and_dead_branch_are_checked_where_written() {
    let rows = denied("G(x) = { public F(z) = z + x\n0 }\nA = G.F\nif(false, G.F(1), 7)");
    assert_eq!(rows.len(), 2);
    assert_eq!((rows[0].0, rows[1].0), (3, 4));
    assert_eq!(rows[0].1, rows[1].1);
    assert!(rows[0].1.contains("parameter 'x' of `G`"));
}

#[test]
fn opening_and_opened_name_have_different_sites() {
    let rows = denied("open G.Sub\nG(x) = { public Sub = { public F = 1\nx }\n0 }\nF");
    assert_eq!(rows.len(), 1);
    assert!(rows[0].1.contains("Property 'Sub' on `G`"));
    let rows = denied("open G.Sub\nG(x) = { public Sub = { public F = x }\n0 }\nF");
    assert_eq!(rows[0].0, 4);
    assert!(rows[0].1.contains("Property 'F' on `G.Sub`"));
}

#[test]
fn the_open_walk_reports_its_whole_path_but_a_dot_read_bounds_its_receiver() {
    for n in [511, 512, 513] {
        let name = "Z".repeat(n);
        let body = format!("{name}(x) = {{ public Sub = {{ public F = 1\nx }}\n0 }}");
        let rows = denied(&format!("open {name}.Sub\n{body}\nF"));
        assert_eq!(rows.len(), 1);
        assert!(
            rows[0]
                .1
                .starts_with(&format!("Property 'Sub' on `{name}`"))
        );

        let rendered = if n > 512 {
            format!("{}…", "Z".repeat(512))
        } else {
            name.clone()
        };
        let dot = denied(&format!("{body}\n{name}.Sub"));
        assert!(
            dot[0]
                .1
                .starts_with(&format!("Property 'Sub' on `{rendered}`"))
        );
        let branch = denied(&format!("{name}(0) = {{ Q = 0\n0 }}\n{name}.Q"));
        assert!(
            branch[0]
                .1
                .starts_with(&format!("Property 'Q' on `{rendered}`"))
        );
    }
}

#[test]
fn an_opened_name_is_blamed_on_the_first_target_of_its_provider() {
    let library = "A = G.Sub\nB = A\nG(x) = { public Sub = { public F = x }\n0 }\nF";
    for (targets, first) in [
        ("A, G.Sub", "A"),
        ("G.Sub, A", "G.Sub"),
        ("{0}, B, A, G.Sub", "B"),
    ] {
        let rows = denied(&format!("open {targets}\n{library}"));
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].0, 6);
        assert!(rows[0].1.contains(&format!("Property 'F' on `{first}`")));
    }
}

#[test]
fn branch_only_step_stops_the_path() {
    let rows = denied("F(0) = 0\nF(n) = { public Box = { public K = n }\nBox.K }\nR = F\nR.Box.K");
    assert_eq!(rows.len(), 1);
    assert!(rows[0].1.contains("Property 'Box' on `R`"));
    assert!(rows[0].1.contains("conditional algorithms"));
}

#[test]
fn prior_errors_suppress_the_access_judgment() {
    let x = eval("F()=missing\nG(x)={ public N=x\n0 }\nG.N");
    let Outcome::SyntaxErrors(errors) = x.outcome else {
        panic!()
    };
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].code, Code::UndeclaredIdentifier);
    for s in [
        "G(x)={ public N=x\nG.N }\nG(5)",
        "G(x)={ public N=x\n0 }\nUse(y) = y.N\nUse(G)",
    ] {
        assert!(
            matches!(eval(s).outcome, Outcome::Unsupported { .. }),
            "{s}"
        );
    }
}
