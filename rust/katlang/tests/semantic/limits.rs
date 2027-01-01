//! A refusal by a [static bound][law] says which bound it was and whether a
//! host can change it.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/static-structure-resolver-2026-10.md#3-the-engine-stage-b3-0

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use super::explain;
use crate::{DiagnosticCode, Notice, semantic::notices};
use katlang_kernel::{
    Analysis, Profile,
    budget::{MAX_BYTES, Policy, Stop},
    source::Limit,
    with_policy,
};

const HEAD: &str = "Static structure analysis exceeded its resource bound.";
const HOST: &str = "The program exceeds the host's static-structure envelope (at most 1 GiB; a \
    host may only lower it).";

fn analyze(text: &[u16], envelope: usize) -> Analysis {
    let policy = Policy {
        envelope,
        cancel_at: None,
    };
    with_policy(text, 100, Profile::Native, &[], policy)
}

fn only(list: Vec<Notice>) -> Notice {
    let [notice] = <[Notice; 1]>::try_from(list).unwrap_or_else(|_| panic!("one notice"));
    notice
}

/// Forty bodies that each supply forty arguments, in an envelope that has
/// room for the source.
#[test]
fn a_smaller_envelope_is_named_as_the_reason() {
    let names: Vec<_> = (0..40).map(|i| format!("x{i}")).collect();
    let mut source = format!("P({}) = x0\n", names.join(", "));
    for i in 0..40 {
        source.push_str(&format!("Q{i} = P + 0\n"));
    }
    source.push('0');
    let text: Vec<u16> = source.encode_utf16().collect();
    let a = analyze(&text, 64 * 1024);
    let notice = only(notices(&a, &text).unwrap_or_else(|_| panic!("rendered")));
    assert_eq!(notice.code, DiagnosticCode::StaticStructureLimitExceeded);
    assert_eq!(notice.span, None);
    assert_eq!(
        notice.message,
        format!(
            "{HEAD} The static operation exceeded its metadata storage bound (1024 slots). {HOST}"
        )
    );
    assert!(analyze(&text, MAX_BYTES).meter.failure.is_none());
}

/// The entry bound is the smaller of the program's part and the host's.
#[test]
fn the_entry_bound_is_explained_by_the_part_that_set_it() {
    let text: Vec<u16> = "A=1\nA".encode_utf16().collect();
    let program = analyze(&text, MAX_BYTES).meter.max_entries;
    let scaled = "This bound scales with the size of the analyzed program (4,096 + 128 per node \
        and edge) and is below what the host's static-structure envelope allows (one entry per \
        KiB), so no envelope setting raises it.";
    for (envelope, entries, remedy) in [
        (MAX_BYTES, program, scaled),
        (1024 * (program + 1), program, scaled),
        (1024 * (program + 1) - 1, program, HOST),
        (1024 * program, program, HOST),
        (1024 * (program - 1), program - 1, HOST),
    ] {
        let mut meter = analyze(&text, envelope).meter;
        assert_eq!(meter.max_entries, entries);
        meter.failure = Some(Stop::Entries(entries));
        assert_eq!(
            explain(&meter).unwrap_or_else(|_| panic!("explained")),
            format!("{HEAD} The static queries exceeded their entry bound ({entries}). {remedy}")
        );
    }
}

#[test]
fn every_other_bound_has_its_own_explanation() {
    let text: Vec<u16> = "1".encode_utf16().collect();
    let mut meter = analyze(&text, MAX_BYTES).meter;
    let scaled = |rate: &str| {
        format!(
            "This bound scales with the size of the analyzed program ({rate} per node and edge) \
             rather than with the host's static-structure envelope, so no envelope setting raises \
             or lowers it."
        )
    };
    for (failure, expected) in [
        (
            Stop::Work(3),
            format!(
                "The static operation exceeded its work bound (3). {}",
                scaled("16,384 + 1,024")
            ),
        ),
        (
            Stop::Reads(5),
            format!(
                "The static queries exceeded their read bound (5). {}",
                scaled("65,536 + 4,096")
            ),
        ),
        (
            Stop::Storage(3),
            format!("The static operation exceeded its metadata storage bound (3 slots). {HOST}"),
        ),
        (
            Stop::Source,
            format!("Static source admission exceeded its memory envelope. {HOST}"),
        ),
        (
            Stop::Alternatives(64),
            "Signature selection would enumerate 2^64 classifications of .Algorithm links. This \
             limit is fixed: the count doubles with each .Algorithm link classified together, and \
             2^62 or more is refused whatever the size of the program or the host's \
             static-structure envelope, so no host setting raises or lowers it."
                .to_owned(),
        ),
    ] {
        meter.failure = Some(failure);
        assert_eq!(
            explain(&meter).unwrap_or_else(|_| panic!("explained")),
            format!("{HEAD} {expected}")
        );
    }
    // A cancelled operation has no refusal to explain.
    for failure in [None, Some(Stop::Cancelled), Some(Stop::Unconfirmed(0))] {
        meter.failure = failure;
        assert!(matches!(explain(&meter), Err(Limit::Invariant)));
    }
}
