//! These representations are intentionally unreachable through the
//! public adapter. They exercise the same incoming and identified checks.

use super::{Definition, Entry, Graph, Parent, Term, Verdict, Violation, check_program};
use crate::graph::{HostLevel, Rows};
use crate::host::encode_level;

fn sample() -> (Graph, Entry) {
    let mut g = Graph::empty();
    let x = g.slot(Definition::Written);
    let y = g.slot(Definition::Written);
    g.levels.push(encode_level(Parent(0), x));
    g.levels.push(encode_level(Parent(1), y));
    let a = g.slot(Definition::Written);
    let b = g.slot(Definition::Written);
    g.edit(a).parent = Some(Parent(0));
    g.edit(b).parent = Some(Parent(1));
    let first = g.expression(Term::Block(a), None);
    let second = g.expression(Term::Block(b), None);
    let rows = g.bundle(vec![first, second]);
    let root = g.expression(Term::Capture(rows), None);
    (g, Entry::Expression(root))
}

fn change(g: &mut Graph, p: Parent, token: Option<usize>, activation: Option<usize>) {
    if let Some(level) = g.levels.get_mut(p.0) {
        *level = HostLevel {
            view: level.view,
            token,
            activation,
        };
    }
}

#[test]
fn incoming_precedes_clearing_and_conflict() {
    let (mut g, entry) = sample();
    change(&mut g, Parent(0), Some(9), Some(10));
    change(&mut g, Parent(1), Some(9), None);
    let view = g.level(Parent(1)).view;
    g.edit(view).parent = Some(Parent(0));
    assert!(matches!(
        check_program(&mut g, &[], entry),
        Verdict::Incoming(Violation::HostMisplaced)
    ));
    assert_eq!(g.level(Parent(0)).activation, Some(10));
}

#[test]
fn identification_clears_an_untagged_activation() {
    let (mut g, entry) = sample();
    change(&mut g, Parent(1), None, Some(99));
    assert!(matches!(
        check_program(&mut g, &[], entry),
        Verdict::Admitted
    ));
    assert_eq!(g.level(Parent(1)).activation, None);
}

#[test]
fn identified_rejects_reuse_over_a_different_ancestry() {
    let (mut g, entry) = sample();
    change(&mut g, Parent(1), Some(0), None);
    assert!(matches!(
        check_program(&mut g, &[], entry),
        Verdict::Admitted
    ));
    let v = g.level(Parent(1)).view;
    g.edit(v).parent = Some(Parent(0));
    assert!(matches!(check_program(&mut g,&[],entry),
        Verdict::Refused(f) if matches!(f.violation,Violation::HostIncoherent(0))));
    let leaf = g.expression(Term::Empty, None);
    g.edit(v).output = g.single(leaf);
    assert!(matches!(check_program(&mut g,&[],entry),
        Verdict::Refused(f) if matches!(f.violation,Violation::HostMisplaced)));
    g.edit(v).output = Rows(0);
}
