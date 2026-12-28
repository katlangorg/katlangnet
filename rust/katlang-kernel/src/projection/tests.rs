//! A projection reads the body that admission returned. The raw document
//! alone does not decide it.

#![allow(
    clippy::indexing_slicing,
    clippy::panic,
    reason = "counterfactual test inputs"
)]
use crate::admission::Verdict;
use crate::graph::{Definition, Term};
use crate::reports::Reason;
use crate::source::Limit;
use crate::{Answer, Item, Profile, Value, analyze, lexer, run};

fn utf16(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

#[test]
fn admitted_body_is_the_input_to_projection() {
    let text = utf16("F(a,b)=a\nF(true,false)");
    let mut a = analyze(&text, lexer::MAX_NOTICES, Profile::Native);
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
    let Some(id) = a.root else {
        panic!("no root");
    };
    let Ok(report) = crate::project_execution(&text, &a, id) else {
        panic!("call outside fragment");
    };
    assert!(matches!(
        report.answer,
        Answer::Value {
            value: Value::Single(Item::Boolean(true)),
            ..
        }
    ));
    let body = a.program.property(a.program.body(id).properties[0]).body;
    // The raw document stays unchanged in both counterfactuals.
    let row = a
        .program
        .only(a.program.body(body).output)
        .expect("one row");
    let other = a.program.names.ascii(b"b");
    a.program.nodes[row.0].term = Term::Parameter(other);
    assert!(matches!(
        crate::project_execution(&text, &a, id),
        Err(Limit::Binding)
    ));
    // Now both nodes agree on `b`, and only the text still says `a`.
    let Some(written) = a.map.source(row) else {
        panic!("no written occurrence");
    };
    a.program.nodes[written.0].term = Term::Read(other);
    assert!(matches!(
        crate::project_execution(&text, &a, id),
        Err(Limit::Binding)
    ));
    a.program.edit(body).kind = Definition::Inferred;
    assert!(matches!(
        crate::project_execution(&text, &a, id),
        Err(Limit::Syntax)
    ));
}

#[test]
fn cutoff_is_last_and_does_not_hide_a_refusal() {
    for n in [4095, 4096, 4097] {
        let mut ok = utf16("Id(a) = a\nId(true)");
        ok.resize(n, 32);
        let d = run(&ok);
        assert!(matches!(d.input.admission, Some(Verdict::Admitted)));
        if n > 4096 {
            assert!(matches!(d.execution, Some(Err(Limit::Length))));
        } else {
            assert!(
                matches!(d.execution,Some(Ok(r)) if matches!(r.answer,Answer::Value{value:Value::Single(Item::Boolean(true)),..}))
            );
        }
        let mut bad = utf16("A() = misspelled\nA()");
        bad.resize(n, 32);
        let d = run(&bad);
        assert!(d.input.admission.is_none() && d.execution.is_none());
        assert!(matches!(
            d.input.reports.prefix[0].reason,
            Reason::Detection(_)
        ));
    }
}
