//! What the text of a waiting clause [leaves open][law]. A group of bodies
//! can have no signatures, or a body can have an undecided input, until the
//! module supplies a name. Then nothing that the bodies pass on was charged
//! to the family. Only the wording of a later refusal depends on this.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

#![warn(clippy::arithmetic_side_effects)]

use crate::graph::{Graph, Instance};
use crate::signature::{References, Selection};
use crate::structure::{Endpoint, Link};

/// The bodies of the refused groups, as the refusals name them.
fn refused(choices: &Selection, region: usize) -> Vec<Instance> {
    let (first, end) = choices.range(region);
    let mut found = Vec::new();
    let mut i = first;
    while i < end {
        if let Some(group) = choices.refusals.get(i) {
            for &key in group.equations.iter() {
                found.push(choices.system.equation(key).owner);
            }
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether some reference of a body was left as it is written, because
/// nothing decides which callable it names.
fn waits(arena: &Graph, around: References<'_>, choices: &Selection, id: Instance) -> bool {
    if around.facts.lone(id).is_some() {
        let (link, end) = around.facts.formation(arena, id);
        if matches!(link, Link::Pending) || matches!(end, Endpoint::Pending) {
            return true;
        }
    }
    let Some(nodes) = choices.system.rows.get(id.0) else {
        return false;
    };
    let mut waiting = false;
    for &n in nodes.iter() {
        if !waiting && around.waits(arena, n, choices.system.usage(n).role) {
            waiting = true;
        }
    }
    waiting
}

/// Add an entry for each clause that the latest operation met.
pub(super) fn record(
    arena: &Graph,
    around: References<'_>,
    choices: &Selection,
    known: &mut Vec<Vec<Instance>>,
) {
    let earlier = known.len();
    let mut met = Vec::new();
    while known.len() < around.scopes.regions.len() {
        met.push(false);
        known.push(refused(choices, known.len().saturating_add(1)));
    }
    if met.is_empty() {
        return;
    }
    for &id in choices.system.order.iter() {
        let region = around.scopes.level(id).region;
        if region > earlier && !choices.refused(region) {
            if waits(arena, around, choices, id)
                && let Some(flag) = met.get_mut(region.saturating_sub(earlier).saturating_sub(1))
            {
                *flag = true;
            }
            if !around.facts.summary(id).undecided.is_empty()
                && let Some(list) = known.get_mut(region.saturating_sub(1))
            {
                list.push(id);
            }
        }
    }
    let mut region = earlier;
    while let Some(&flag) = met.get(region.saturating_sub(earlier)) {
        region = region.saturating_add(1);
        if !flag
            && !choices.refused(region)
            && let Some(list) = known.get_mut(region.saturating_sub(1))
        {
            *list = Vec::new();
        }
    }
}
