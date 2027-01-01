//! Name the bound that a [static operation][law] reached. Only the host's
//! envelope can be changed, so each message says which bound it was.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/static-structure-resolver-2026-10.md#3-the-engine-stage-b3-0

use katlang_kernel::budget::{Meter, Stop};
use katlang_kernel::source::Limit;

#[cfg(test)]
#[path = "../../tests/semantic/limits.rs"]
mod tests;

const ENVELOPE: &str = "The program exceeds the host's static-structure envelope \
    (at most 1 GiB; a host may only lower it).";
const FIXED: &str = "This limit is fixed: the count doubles with each .Algorithm link classified \
    together, and 2^62 or more is refused whatever the size of the program or the host's \
    static-structure envelope, so no host setting raises or lowers it.";

fn scaled(rate: &str) -> String {
    format!(
        "This bound scales with the size of the analyzed program ({rate} per node and edge) rather \
         than with the host's static-structure envelope, so no envelope setting raises or lowers it."
    )
}

/// The entry bound is the smaller of two. The host's part is one entry per
/// KiB of its envelope, and a slot of metadata takes 64 bytes.
fn entries(m: &Meter) -> String {
    if m.max_entries < m.max_storage / 16 {
        "This bound scales with the size of the analyzed program (4,096 + 128 per node and edge) \
         and is below what the host's static-structure envelope allows (one entry per KiB), so no \
         envelope setting raises it."
            .to_owned()
    } else {
        ENVELOPE.to_owned()
    }
}

pub(super) fn explain(m: &Meter) -> Result<String, Limit> {
    let (cause, remedy) = match m.failure {
        Some(Stop::Source) => (
            "Static source admission exceeded its memory envelope.".to_owned(),
            ENVELOPE.to_owned(),
        ),
        Some(Stop::Work(n)) => (
            format!("The static operation exceeded its work bound ({n})."),
            scaled("16,384 + 1,024"),
        ),
        Some(Stop::Reads(n)) => (
            format!("The static queries exceeded their read bound ({n})."),
            scaled("65,536 + 4,096"),
        ),
        Some(Stop::Entries(n)) => (
            format!("The static queries exceeded their entry bound ({n})."),
            entries(m),
        ),
        Some(Stop::Storage(n)) => (
            format!("The static operation exceeded its metadata storage bound ({n} slots)."),
            ENVELOPE.to_owned(),
        ),
        Some(Stop::Alternatives(n)) => (
            format!(
                "Signature selection would enumerate 2^{n} classifications of .Algorithm links."
            ),
            FIXED.to_owned(),
        ),
        Some(Stop::Cancelled | Stop::Unconfirmed(_)) | None => return Err(Limit::Invariant),
    };
    Ok(format!(
        "Static structure analysis exceeded its resource bound. {cause} {remedy}"
    ))
}
