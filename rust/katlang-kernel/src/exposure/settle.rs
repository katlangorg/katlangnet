//! Solve by propagating each distinct (summary, binder) pair once.
//! Propagation never assumes anything about the result to be published.

use super::{Filter, Flow, Graph, Instance, Levels, Member, Name, Need, Requirement, Slot};
use crate::graph::Spelling;

impl Flow {
    fn accepts(&self, filter: Filter, need: Need) -> bool {
        match filter {
            Filter::Trail => true,
            Filter::At(site) => self.levels.depth(site, need.owner).is_some(),
            Filter::Outside(id) => {
                if let Some(site) = self.levels.parent(id) {
                    self.levels.depth(site, need.owner).is_some()
                } else {
                    false
                }
            }
        }
    }

    fn key(&mut self, need: Need) -> usize {
        if let Some(&known) = self.distinct.get(need.owner.0, need.name.0) {
            return known;
        }
        let key = self.distinct.len();
        self.distinct.insert(need.owner.0, need.name.0, key);
        key
    }

    pub(super) fn include(&mut self, slot: Slot, need: Need) {
        if !self.accepts(self.set(slot).filter, need) {
            return;
        }
        let key = self.key(need);
        if self.accepted.insert(slot.0, key, ()) && self.clock.allocate(2) {
            if let Some(set) = self.sets.get_mut(slot.0) {
                set.needs.push(need);
            }
            self.work.push((slot, need));
        }
    }

    pub(super) fn propagate(&mut self, from: Slot, need: Need) {
        let mut i = 0usize;
        while let Some(&reader) = self.set(from).readers.get(i) {
            if !self.clock.spend(1) {
                return;
            }
            self.include(reader, need);
            i = i.saturating_add(1);
        }
    }

    pub(super) fn solve(&mut self) {
        while let Some(&(slot, need)) = self.work.pop() {
            if !self.clock.spend(1) {
                return;
            }
            self.propagate(slot, need);
        }
    }

    /// What a declaration requires at its own level.
    pub(super) fn member(&self, arena: &Graph, m: Member) -> Vec<Requirement> {
        let p = arena.property(m);
        required(
            arena,
            &self.levels,
            p.owner,
            &self.set(Slot(p.body.0)).needs,
        )
    }

    pub(super) fn classify(&self, arena: &Graph) -> Vec<Vec<Requirement>> {
        let mut result = Vec::new();
        for (i, _) in arena.members.iter().enumerate() {
            result.push(self.member(arena, Member(i)));
        }
        result
    }
}

/// The settled needs of a body, counted from one level and in order.
pub(super) fn required(
    arena: &Graph,
    levels: &Levels,
    level: Instance,
    needs: &[Need],
) -> Vec<Requirement> {
    let mut list = Vec::new();
    for need in needs {
        if let Some(depth) = levels.depth(level, need.owner) {
            list.push(Requirement {
                name: need.name,
                owner: need.owner,
                depth,
            });
        }
    }
    sort(arena, &mut list);
    list
}

fn earlier(arena: &Graph, a: Name, b: Name) -> bool {
    let (Some(Spelling::Text(x)), Some(Spelling::Text(y))) =
        (arena.names.words.get(a.0), arena.names.words.get(b.0))
    else {
        return a.0 < b.0;
    };
    lexical(x, y)
}

fn code(units: &[u16], i: usize) -> u16 {
    let Some(&v) = units.get(i) else {
        unreachable!("invariant: lexical comparison stays in both strings")
    };
    v
}

fn lexical(x: &[u16], y: &[u16]) -> bool {
    let mut i = 0usize;
    while i < x.len() && i < y.len() {
        let c = code(x, i);
        let d = code(y, i);
        if c != d {
            return c < d;
        }
        i = i.saturating_add(1);
    }
    x.len() < y.len()
}

fn before(arena: &Graph, a: Requirement, b: Requirement) -> bool {
    if a.name.0 == b.name.0 {
        a.depth < b.depth
    } else {
        earlier(arena, a.name, b.name)
    }
}

fn take_right(
    arena: &Graph,
    list: &[Requirement],
    i: usize,
    mid: usize,
    j: usize,
    end: usize,
) -> bool {
    if j >= end {
        return false;
    }
    if i >= mid {
        return true;
    }
    if let Some(&a) = list.get(i)
        && let Some(&b) = list.get(j)
    {
        return before(arena, b, a);
    }
    false
}

fn merge(
    arena: &Graph,
    list: &[Requirement],
    out: &mut Vec<Requirement>,
    start: usize,
    mid: usize,
    end: usize,
) {
    let mut i = start;
    let mut j = mid;
    while i < mid || j < end {
        let k = if take_right(arena, list, i, mid, j, end) {
            let r = j;
            j = j.saturating_add(1);
            r
        } else {
            let l = i;
            i = i.saturating_add(1);
            l
        };
        if let Some(&v) = list.get(k) {
            out.push(v);
        }
    }
}

fn smaller(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

fn sort(arena: &Graph, list: &mut Vec<Requirement>) {
    let n = list.len();
    let mut width = 1usize;
    while width < n {
        let mut out = Vec::new();
        let mut start = 0usize;
        while start < n {
            let mid = smaller(start.saturating_add(width), n);
            let end = smaller(mid.saturating_add(width), n);
            merge(arena, list, &mut out, start, mid, end);
            start = end;
        }
        *list = out;
        width = width.saturating_add(width);
    }
}
