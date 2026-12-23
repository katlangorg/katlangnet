//! Integration tests at the [one-level binder](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#collecting-parameter-lists-deconstruction-and-callbacks) boundary.

#![allow(
    clippy::panic,
    reason = "test helpers report an unexpected binder outcome"
)]

use katlang_kernel::binder::{
    CallContext, Decision, Layout, LayoutError, PatternKind, Plan, Source, Supplied, plan_level,
};

fn layout(patterns: &[PatternKind]) -> Layout {
    let Ok(layout) = Layout::new(patterns) else {
        panic!("unexpected invalid layout")
    };
    layout
}

fn accepted(patterns: &[PatternKind], n: usize) -> Plan {
    let Ok(Decision::Accepted(plan)) = plan_level(patterns, Supplied(n), CallContext::Ordinary)
    else {
        panic!("expected acceptance of {n} cells")
    };
    plan
}

fn cell(plan: &Plan, position: usize, index: usize) {
    assert!(matches!(plan.source(position), Some(Source::Cell(i)) if i == index));
}

fn slice(plan: &Plan, position: usize, first: usize, past: usize) {
    assert!(
        matches!(plan.source(position), Some(Source::Collector { start, end })
        if start == first && end == past)
    );
}

fn rejected(patterns: &[PatternKind], expected: usize, n: usize) {
    assert!(matches!(
        plan_level(patterns, Supplied(n), CallContext::Ordinary),
        Ok(Decision::ArityMismatch { minimum, actual }) if minimum == expected && actual == n
    ));
    assert!(matches!(
        plan_level(patterns, Supplied(n), CallContext::FamilyAttempt),
        Ok(Decision::NoMatch)
    ));
}

#[test]
fn collecting_minimum_arity() {
    // collecting-parameters/collecting-minimum-arity, F(first, *middle, last)
    let head = [
        PatternKind::Normal,
        PatternKind::Collecting,
        PatternKind::Normal,
    ];
    let two = accepted(&head, 2);
    cell(&two, 0, 0);
    slice(&two, 1, 1, 1);
    cell(&two, 2, 1);
    let three = accepted(&head, 3);
    cell(&three, 0, 0);
    slice(&three, 1, 1, 2);
    cell(&three, 2, 2);
    rejected(&head, 2, 1);
}

#[test]
fn zero_positions_and_zero_cells() {
    assert!(accepted(&[], 0).source(0).is_none());
    rejected(&[], 0, 1);
    rejected(&[], 0, usize::MAX);
    let only = [PatternKind::Collecting];
    slice(&accepted(&only, 0), 0, 0, 0);
    slice(&accepted(&only, usize::MAX), 0, 0, usize::MAX);
}

#[test]
fn fixed_and_meta_slots_are_exact() {
    // spread-and-empty-values/fixed-empty-spread-zero-items
    // call-by-need/need-wrong-arity-precedes-cell-demand
    rejected(&[PatternKind::Normal], 1, 0);
    rejected(&[PatternKind::Normal], 1, 2);
    let head = [PatternKind::Meta, PatternKind::Normal, PatternKind::Meta];
    let fixed = layout(&head);
    assert_eq!(fixed.minimum(), 3);
    assert!(fixed.accepts(&Supplied(3)));
    rejected(&head, 3, 2);
    rejected(&head, 3, usize::MAX);
}

#[test]
fn structural_heads_take_one_cell_each() {
    // clause-dispatch/family-nested-collectors-keep-one-per-level
    let head = [
        PatternKind::List,
        PatternKind::Sequence,
        PatternKind::Literal,
        PatternKind::Unpack,
    ];
    let outer = accepted(&head, 4);
    for position in 0..4 {
        cell(&outer, position, position);
    }
    rejected(&head, 4, 3);
    let child = [PatternKind::Meta, PatternKind::Collecting];
    let Ok(Decision::Accepted(plan)) = plan_level(&child, Supplied(1), CallContext::FamilyAttempt)
    else {
        panic!("valid nested level")
    };
    cell(&plan, 0, 0);
    slice(&plan, 1, 1, 1);
}

#[test]
fn invalid_level_precedes_either_rejection_mode() {
    for head in [
        vec![PatternKind::Collecting, PatternKind::Collecting],
        vec![
            PatternKind::Normal,
            PatternKind::Collecting,
            PatternKind::Meta,
            PatternKind::Collecting,
        ],
    ] {
        for n in [0, head.len(), usize::MAX] {
            for mode in [CallContext::Ordinary, CallContext::FamilyAttempt] {
                assert!(matches!(
                    plan_level(&head, Supplied(n), mode),
                    Err(LayoutError::MultipleCollectors)
                ));
            }
        }
    }
}

#[test]
fn maximum_count_never_needs_a_one_past_maximum() {
    let n = usize::MAX;
    let leading = [PatternKind::Collecting, PatternKind::Normal];
    let plan = accepted(&leading, n);
    slice(&plan, 0, 0, n - 1);
    cell(&plan, 1, n - 1);
    let trailing = [PatternKind::Normal, PatternKind::Collecting];
    slice(&accepted(&trailing, n), 1, 1, n);
    let middle = [
        PatternKind::Meta,
        PatternKind::Collecting,
        PatternKind::List,
    ];
    let plan = accepted(&middle, n);
    slice(&plan, 1, 1, n - 1);
    cell(&plan, 2, n - 1);
    assert!(plan.source(3).is_none());
    assert!(plan.source(n).is_none());
}

#[test]
fn all_small_splits_cover_the_original_cells_in_order() {
    // Walk the ranges as a consumer. The next unassigned index must always
    // start the next source, even after a zero-width collector.
    for size in 0..=8 {
        for collector in (0..size).map(Some).chain([None]) {
            let head: Vec<_> = (0..size)
                .map(|i| {
                    if Some(i) == collector {
                        PatternKind::Collecting
                    } else {
                        PatternKind::Normal
                    }
                })
                .collect();
            let level = layout(&head);
            let fixed = size - usize::from(collector.is_some());
            assert_eq!(level.minimum(), fixed);
            for n in 0..=12 {
                if n < fixed || (collector.is_none() && n != fixed) {
                    assert!(!level.accepts(&Supplied(n)));
                    rejected(&head, fixed, n);
                    continue;
                }
                assert!(level.accepts(&Supplied(n)));
                for mode in [CallContext::Ordinary, CallContext::FamilyAttempt] {
                    let Decision::Accepted(plan) = level.allocate(Supplied(n), mode) else {
                        panic!(
                            "expected acceptance for size {size}, collector {collector:?}, supply {n}"
                        )
                    };
                    let mut next = 0;
                    for i in 0..size {
                        match plan.source(i) {
                            Some(Source::Cell(index)) => {
                                assert_ne!(Some(i), collector);
                                assert_eq!(index, next);
                                next += 1;
                            }
                            Some(Source::Collector { start, end }) => {
                                assert_eq!(Some(i), collector);
                                assert_eq!(start, next);
                                assert!(start <= end && end <= n);
                                next = end;
                            }
                            None => panic!("missing position {i}"),
                        }
                    }
                    assert_eq!(next, n);
                    assert!(plan.source(size).is_none());
                }
            }
        }
    }
}
