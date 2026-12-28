//! User-facing [static access diagnostics][rule] from a recorded check.
//!
//! [rule]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility

use super::{Analysis, Ingress, Limit, detection::bounded, path_name, word};
use katlang_kernel::{exposure::Denied, graph::Instance};

/// A module is rooted at the prelude, where no declaration names it.
fn owner(a: &Analysis, id: Instance) -> Result<Option<String>, Limit> {
    let level = match a.scopes.level(id).ingress {
        Some(Ingress::Arm(family, _)) => family,
        _ => id,
    };
    if a.program.body(level).module.is_none()
        && let Some(Ingress::Member(m)) = a.scopes.level(level).ingress
    {
        Ok(Some(word(a, a.program.property(m).name)?))
    } else {
        Ok(None)
    }
}

pub(super) fn render(a: &Analysis, d: Denied) -> Result<String, Limit> {
    let name = word(a, d.name)?;
    // The open-target walk accumulates the whole path. Ordinary reads
    // and opened names use the bounded expression renderer.
    let path = path_name(a, d.receiver, d.opening)?;
    let target = if d.opening { path } else { bounded(&path) };
    let why = if let Some(r) = d.requirement {
        let parameter = word(a, r.name)?;
        if let Some(level) = owner(a, r.owner)? {
            format!(
                "it depends on parameter '{parameter}' of `{level}`, and no call of `{level}` can be active where this read is written."
            )
        } else {
            format!(
                "it depends on parameter '{parameter}', and no call of its owner can be active where this read is written."
            )
        }
    } else {
        "properties defined inside conditional algorithms are not publicly visible.".to_owned()
    };
    Ok(format!(
        "Property '{name}' on `{target}` is local-only because {why}"
    ))
}
