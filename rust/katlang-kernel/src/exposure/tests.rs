//! The text of a waiting clause is read with a budget of its own. At the
//! standard limits only a program with about a billion opened names can
//! end that budget, so this test sets the limit by hand.

use crate::budget::{Meter, Policy, Stop};
use crate::modules::{Inputs, Limits};
use crate::signature::References;
use crate::{Analysis, Profile, with_modules};
use std::fmt::Write;

/// A waiting clause with `users` bodies that each open `width` names, and
/// with one read that no module can change.
fn waiting(width: usize, users: usize) -> Analysis {
    let mut text = String::from("H(0)=0\nH(n)={L=load('m')\nS(x)={public W=x\n0}\nP={\n");
    for i in 0..width {
        writeln!(text, "public a{i}=1").unwrap();
    }
    text.push_str("0}\n");
    for i in 0..users {
        writeln!(text, "B{i}={{open P\n0}}").unwrap();
    }
    text.push_str("S.W}\n0");
    let inputs = Inputs {
        resources: Vec::new(),
        limits: Limits::standard(),
    };
    let units: Vec<u16> = text.encode_utf16().collect();
    let policy = Policy::standard();
    with_modules(&units, 1000, Profile::Native, &[], policy, Some(&inputs))
}

#[test]
fn a_clause_that_is_not_read_to_its_end_stops_the_operation() {
    let a = waiting(64, 64);
    assert!(a.meter.failure.is_none() && a.reports.errors == 1);
    let around = References {
        scopes: &a.scopes,
        facts: &a.facts,
        map: &a.map,
    };
    let root = a.root.unwrap();
    let check = |most: Option<usize>| {
        let mut meter = Meter::new(&a.program, Policy::standard());
        if let Some(work) = most {
            meter.max_work = work;
        }
        a.exposure
            .check(&a.program, around, &a.selection, root, meter)
    };
    let (found, whole) = check(None);
    assert!(found.len() == 1 && whole.failure.is_none());
    // Enough for the checks themselves. The clause alone needs more.
    let (found, short) = check(Some(whole.work));
    assert!(matches!(short.failure, Some(Stop::Work(n)) if n == whole.work));
    assert!(found.is_empty());
}
