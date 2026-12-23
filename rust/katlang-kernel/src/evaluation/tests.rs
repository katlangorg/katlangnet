//! Binding and demand observations for the [one-level binder][law].
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#collecting-parameters

use super::*;
use crate::{Profile, elaboration, lexer, parse, run};

fn observe(worksheet: &str) -> Report {
    let Ok(result) = run(&worksheet.encode_utf16().collect::<Vec<_>>()) else {
        panic!("implementation limit for {worksheet}")
    };
    result
}

fn trace(worksheet: &str) -> Vec<(char, usize)> {
    observe(worksheet)
        .state
        .events
        .iter()
        .map(|event| match event {
            Event::Spread(id) => ('*', id.0),
            Event::Body(id) => ('B', id.0),
            Event::Demand(id) => ('D', id.0),
        })
        .collect()
}

#[test]
fn rejection_precedes_demand_but_not_formation() {
    assert_eq!(trace("K(a)=true\nK(K())"), [('B', 10)]);
    assert_eq!(trace("I(a)=a\nI(I())"), [('B', 7), ('D', 9)]);
    assert!(trace("I(a)=a\nI(I(),false)").is_empty());
    assert_eq!(trace("I(a)=a\nI(I(),I()*,I()*)"), [('*', 13)]);
    assert_eq!(trace("I(a)=a\nI(()*)"), [('*', 9)]);
    assert_eq!(trace("I(a)=a\nI(())"), [('B', 7), ('D', 9)]);
    assert_eq!(trace("I(a)=a\nI(true*)"), [('*', 9), ('B', 7)]);
    assert!(trace("I(a)=a\nI(I()*, )").is_empty());
    assert!(trace("I(*a,*b)=a\nI(I()*)").is_empty());
}

#[test]
fn collectors_visit_only_their_cells_once_and_in_order() {
    assert_eq!(trace("F(a,*x,b,c)=x\nF(F(),F(),F())"), [('B', 14)]);
    assert_eq!(
        trace("F(a,*x,b,c)=x\nF(F(),true,(),F(),F())"),
        [('B', 14), ('D', 20), ('D', 25)]
    );
    assert_eq!(
        trace("F(a,*x,b,c)=x\nF(F(),F(),F(),F(),F())"),
        [('B', 14), ('D', 20)]
    );
    assert_eq!(
        trace("F(*x)=x\nF(F()*,F(),F()*)"),
        [
            ('*', 10),
            ('B', 10),
            ('*', 19),
            ('B', 19),
            ('B', 8),
            ('D', 15),
            ('B', 15)
        ]
    );
    assert_eq!(trace("Z()=true\nZ(Z()*)"), [('*', 11), ('B', 11)]);
    assert!(matches!(
        observe("Z()=true\nZ(Z()*)").state.publication,
        Some(Item::Boolean(true))
    ));
}

fn declaration(body: &str) -> (Procedure, Span) {
    let input: Vec<_> = format!("F(a,*x,b,c)={body}\nF()").encode_utf16().collect();
    let parsed = parse(&input, lexer::MAX_NOTICES, Profile::Native);
    assert!(!parsed.diagnostics.blocked());
    let Ok(elaboration::Elaboration::Accepted(Program::Call(procedure, site, _))) =
        elaboration::elaborate(&input, parsed)
    else {
        panic!("resolution")
    };
    (procedure, site)
}

fn cells(ids: &[usize]) -> Vec<Cell> {
    ids.iter()
        .map(|id| Cell {
            identity: Offset(*id),
            computation: Computation::Ready(false),
        })
        .collect()
}

#[test]
fn selected_references_belong_to_this_exact_supply() {
    let first = cells(&[10, 20, 30, 40, 50]);
    let second = cells(&[91, 81, 71, 61, 51]);
    let reordered = cells(&[10, 20, 30, 50, 40]);
    for supply in [&first, &second, &reordered] {
        for (binding, index) in [("a", 0), ("b", 3), ("c", 4)] {
            let (procedure, site) = declaration(binding);
            let Ok(Selection::One(cell)) = enter(&procedure, supply, site, CallLevel::Root) else {
                panic!("fixed position")
            };
            assert!(std::ptr::eq(cell, &supply[index]));
        }
        let (procedure, site) = declaration("x");
        let Ok(Selection::Many(slice)) = enter(&procedure, supply, site, CallLevel::Root) else {
            panic!("collecting range")
        };
        assert!(std::ptr::eq(slice, &supply[1..3]));
    }
}

#[test]
fn malformed_layout_does_not_turn_into_ordinary_arity() {
    let (mut procedure, site) = declaration("x");
    for n in 0..3 {
        let Err(Fault::Arity(Arity {
            minimum: 3,
            actual,
            site: _,
            level: CallLevel::Root,
        })) = enter(&procedure, &cells(&vec![1; n]), site, CallLevel::Root)
        else {
            panic!("arity")
        };
        assert_eq!(n, actual);
    }
    procedure.tags.push(crate::binder::PatternKind::Collecting);
    assert!(matches!(
        enter(&procedure, &[], site, CallLevel::Root),
        Err(Fault::InvalidLayout)
    ));
}

#[test]
fn committed_diagnostic_is_a_non_executable_front_end_result() {
    for worksheet in ["I(a)=a\nI(I()*, )", "F(*a,*b,*c)=a\nF(F()*)"] {
        let text: Vec<_> = worksheet.encode_utf16().collect();
        let parsed = parse(&text, lexer::MAX_NOTICES, Profile::Native);
        assert!(parsed.diagnostics.blocked());
        let Ok(elaboration::Elaboration::Refused(issue)) = elaboration::elaborate(&text, parsed)
        else {
            panic!("expected a refusal, never an executable program")
        };
        let report = observe(worksheet);
        assert!(report.state.events.is_empty());
        assert!(report.state.publication.is_none());
        assert!(report.procedure.is_none());
        let Answer::Malformed(reported) = report.answer else {
            panic!("expected a diagnostic")
        };
        assert_eq!(
            std::mem::discriminant(&issue),
            std::mem::discriminant(&reported)
        );
    }
}
