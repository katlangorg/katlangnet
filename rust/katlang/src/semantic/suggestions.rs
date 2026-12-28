//! Member corrections on [closed bodies][law]. Only retained errors
//! consult the receiver surface, which comes from the detector's binding.
//! Candidate order never breaks a tie.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#dot-call-resolution-and-missing-members

#![warn(clippy::arithmetic_side_effects)]

use super::{Analysis, Limit, Spelling};
use katlang_kernel::{
    graph::{Instance, Node, Term},
    structure::Namespace,
};
use std::collections::{BTreeMap, BTreeSet};

const NAME: usize = 64;
const CANDIDATES: usize = 512;
const ATTEMPTS: usize = 64;

struct Candidate {
    name: String,
    folded: Vec<char>,
}

#[derive(Default)]
pub(super) struct Suggestions {
    attempts: BTreeMap<usize, usize>,
    surfaces: BTreeMap<usize, Option<Vec<Candidate>>>,
}

// The C# distance calculation uses invariant uppercase on BMP code units.
// A full uppercase expansion normally leaves the unit unchanged. The Greek
// forms with ypogegrammeni have a single-unit counterpart as well.
fn upper(c: char) -> char {
    match c {
        '\u{1f80}'..='\u{1f87}' | '\u{1f90}'..='\u{1f97}' | '\u{1fa0}'..='\u{1fa7}' => {
            char::from_u32(u32::from(c).saturating_add(8)).unwrap_or(c)
        }
        '\u{1fb3}' => '\u{1fbc}',
        '\u{1fc3}' => '\u{1fcc}',
        '\u{1ff3}' => '\u{1ffc}',
        '\u{131}' => c,
        _ => {
            let mut mapped = c.to_uppercase();
            match (mapped.next(), mapped.next()) {
                (Some(one), None) => one,
                _ => c,
            }
        }
    }
}

fn fold(s: &str) -> Vec<char> {
    s.chars().map(upper).collect()
}

// With no edits available, the reference only tries OrdinalIgnoreCase.
// Long s uppercases to S for distance but remains distinct in that test.
fn same_long_s_positions(a: &str, b: &str) -> bool {
    a.chars()
        .zip(b.chars())
        .all(|(x, y)| (x == '\u{17f}') == (y == '\u{17f}'))
}

fn candidates(a: &Analysis, id: Instance) -> Result<Option<Vec<Candidate>>, Limit> {
    let mut seen = BTreeSet::new();
    let mut items = Vec::new();
    for &m in &a.program.body(id).properties {
        let n = a.program.property(m).name;
        if let Spelling::Text(s) = a.program.names.words.get(n.0).ok_or(Limit::Invariant)?
            && (1..=NAME).contains(&s.len())
        {
            if seen.len() >= CANDIDATES {
                return Ok(None);
            }
            if seen.insert(n.0) {
                let name = String::from_utf16(s).or(Err(Limit::Invariant))?;
                items.push(Candidate {
                    folded: fold(&name),
                    name,
                });
            }
        }
    }
    Ok(Some(items))
}

fn at(row: &[usize], j: usize) -> usize {
    row.get(j).copied().unwrap_or(usize::MAX)
}

// Optimal string alignment. Retain two preceding rows for an adjacent
// transposition. Only cells on diagonals that can still qualify are read.
fn distance(x: &[char], y: &[char], k: usize) -> usize {
    let mut older = [usize::MAX; NAME + 1];
    let mut prior = std::array::from_fn::<_, { NAME + 1 }, _>(|j| j);
    let mut row = older;
    for (i, c) in x.iter().enumerate() {
        let n = i.saturating_add(1);
        let lo = n.saturating_sub(k).max(1);
        let hi = n.saturating_add(k).min(y.len());
        // Clear only the band boundary. The remainder is overwritten
        // before any future iteration can reach it.
        if let Some(left) = row.get_mut(lo.saturating_sub(1)) {
            *left = if lo == 1 { n } else { usize::MAX };
        }
        if let Some(right) = row.get_mut(hi.saturating_add(1)) {
            *right = usize::MAX;
        }
        for j in lo..=hi {
            let prev = j.saturating_sub(1);
            let d = y.get(prev);
            let change = usize::from(Some(c) != d);
            let mut cost = at(&prior, prev)
                .saturating_add(change)
                .min(at(&row, prev).saturating_add(1))
                .min(at(&prior, j).saturating_add(1));
            if i > 0
                && j > 1
                && y.get(j.saturating_sub(2)) == Some(c)
                && x.get(i.saturating_sub(1)) == d
            {
                cost = cost.min(at(&older, j.saturating_sub(2)).saturating_add(1));
            }
            if let Some(cell) = row.get_mut(j) {
                *cell = cost;
            }
        }
        std::mem::swap(&mut older, &mut prior);
        std::mem::swap(&mut prior, &mut row);
    }
    at(&prior, y.len())
}

fn choose<'a>(name: &str, surface: &'a [Candidate]) -> Option<&'a str> {
    let x = fold(name);
    let k = match x.len() {
        0..=2 => 0,
        3..=4 => 1,
        n => (n / 2).min(3),
    };
    let mut best = usize::MAX;
    let mut winner = None;
    for item in surface {
        let y = &item.folded;
        if item.name == name || x.len().abs_diff(y.len()) > k {
            continue;
        }
        let d = if x == *y {
            if k == 0 && !same_long_s_positions(name, &item.name) {
                continue;
            }
            0
        } else if k == 0 {
            continue;
        } else {
            distance(&x, y, k)
        };
        if d > k || (x.first() != y.first() && !(d == 1 && x.len().min(y.len()) >= 5)) {
            continue;
        }
        if d < best {
            best = d;
            winner = Some(item.name.as_str());
        } else if d == best {
            winner = None;
        }
    }
    winner
}

fn path(a: &Analysis, mut n: Node) -> bool {
    while let Term::Dot {
        receiver,
        arguments: None,
        ..
    } = a.program.expr(n).term
    {
        n = receiver;
    }
    matches!(a.program.expr(n).term, Term::Read(_))
}

impl Suggestions {
    pub(super) fn member(
        &mut self,
        a: &Analysis,
        owner: Instance,
        receiver: Node,
        target: &str,
        name: &str,
    ) -> Result<Option<String>, Limit> {
        let Namespace::Known(id) = a.facts.reference(receiver).receiver else {
            return Ok(None);
        };
        if a.program.body(id).properties.is_empty() {
            return Ok(None);
        }
        let used = self.attempts.entry(owner.0).or_default();
        if *used >= ATTEMPTS {
            return Ok(None);
        }
        *used = used.saturating_add(1);
        if !(1..=NAME).contains(&name.encode_utf16().count()) {
            return Ok(None);
        }
        let surface = match self.surfaces.entry(id.0) {
            std::collections::btree_map::Entry::Vacant(slot) => slot.insert(candidates(a, id)?),
            std::collections::btree_map::Entry::Occupied(slot) => slot.into_mut(),
        };
        Ok(surface
            .as_ref()
            .and_then(|items| choose(name, items))
            .map(|choice| {
                if !target.ends_with('…') && path(a, receiver) {
                    format!("{target}.{choice}")
                } else {
                    choice.to_owned()
                }
            }))
    }
}
