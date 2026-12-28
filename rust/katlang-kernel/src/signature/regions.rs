//! A region includes every reader of a failed component and the
//! dependencies of those readers. A lower ambiguity may be excluded by
//! a reader. Only a group that fails on its own receives a diagnostic.
//!
//! [law](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#recursive-parameter-inference-x-04-plain-a-agree-r1-origins-owner-direction-2026-11-05)

use super::components::Partition;
use super::{Key, Outcome, Pending, System, Target};

#[derive(Clone, Copy)]
pub(super) enum Local {
    /// Whether the component also has a rejected reading.
    Selected(bool),
    Refused(Outcome),
    Blocked,
}

struct Part {
    below: Vec<usize>,
    above: Vec<usize>,
    included: bool,
    region: Option<usize>,
    outcome: Local,
}

pub(super) struct Region {
    pub(super) keys: Vec<Key>,
    /// All components of the region, lower ones first.
    pub(super) cone: Vec<usize>,
    /// The components that nothing has selected yet.
    pub(super) open: Vec<usize>,
    pub(super) report: Vec<Key>,
    pub(super) rejected: Vec<(usize, Outcome)>,
    /// Whether a selected component also has a rejected reading.
    pub(super) flexible: bool,
}

pub(super) struct Regions {
    parts: Vec<Part>,
    pub(super) entries: Vec<Region>,
    failed: bool,
}

impl Regions {
    fn at(&self, i: usize) -> &Part {
        let Some(p) = self.parts.get(i) else {
            unreachable!("invariant: registered component")
        };
        p
    }

    fn edit(&mut self, i: usize) -> &mut Part {
        let Some(p) = self.parts.get_mut(i) else {
            unreachable!("invariant: registered component")
        };
        p
    }

    fn edge(&mut self, groups: &Partition, from: usize, key: Key) {
        if let Some(to) = groups.parent(key)
            && to != from
        {
            self.edit(from).below.push(to);
            self.edit(to).above.push(from);
        }
    }

    fn register(&mut self, system: &System, groups: &Partition, k: Key) {
        if let Some(from) = groups.parent(k) {
            for r in system.equation(k).reads.iter() {
                if let Target::Equation(dest) = r.target {
                    self.edge(groups, from, dest);
                }
                if let Some(g) = r.guard {
                    self.edge(groups, from, g);
                }
            }
        }
    }

    pub(super) fn new(groups: &Partition, system: &System) -> Self {
        let mut parts = Vec::new();
        for _group in groups.groups.iter() {
            parts.push(Part {
                below: Vec::new(),
                above: Vec::new(),
                outcome: Local::Selected(false),
                included: false,
                region: None,
            });
        }
        let mut links = Self {
            parts,
            entries: Vec::new(),
            failed: false,
        };
        for subgroup in groups.groups.iter() {
            for &k in subgroup.iter() {
                links.register(system, groups, k);
            }
        }
        links
    }

    pub(super) fn blocked(&self, i: usize) -> bool {
        let mut j = 0usize;
        while let Some(&lower) = self.at(i).below.get(j) {
            j = j.saturating_add(1);
            if !matches!(self.at(lower).outcome, Local::Selected(_)) {
                return true;
            }
        }
        false
    }

    pub(super) fn mark(&mut self, i: usize, result: Local) {
        self.edit(i).outcome = result;
        if !matches!(result, Local::Selected(_)) {
            self.failed = true;
            self.edit(i).included = true;
        }
    }

    fn include(&mut self, i: usize) {
        let mut j = 0usize;
        while let Some(&next) = self.at(i).below.get(j) {
            self.edit(next).included = true;
            j = j.saturating_add(1);
        }
    }

    // The dependency graph is stored in lower-first order.
    fn cones(&mut self) {
        let mut i = self.parts.len();
        while i != 0 {
            i = i.saturating_sub(1);
            if self.at(i).included {
                self.include(i);
            }
        }
    }

    fn neighbors(&self, i: usize, stack: &mut Pending<usize>) {
        Self::enqueue(&self.at(i).below, stack);
        Self::enqueue(&self.at(i).above, stack);
    }

    fn enqueue(edges: &[usize], stack: &mut Pending<usize>) {
        for &to in edges {
            stack.push(to);
        }
    }

    fn connect(&mut self, start: usize) {
        let region = self.entries.len();
        self.entries.push(Region {
            keys: Vec::new(),
            cone: Vec::new(),
            open: Vec::new(),
            report: Vec::new(),
            rejected: Vec::new(),
            flexible: false,
        });
        let mut stack = Pending::new();
        stack.push(start);
        while let Some(&i) = stack.pop() {
            if self.at(i).included && self.at(i).region.is_none() {
                self.edit(i).region = Some(region);
                self.neighbors(i, &mut stack);
            }
        }
    }

    fn assemble(&mut self) {
        let mut i = 0usize;
        while i < self.parts.len() {
            if self.at(i).region.is_none() && !matches!(self.at(i).outcome, Local::Selected(_)) {
                self.connect(i);
            }
            i = i.saturating_add(1);
        }
    }

    // A region is complete only after its last component is connected.
    fn distribute(&mut self) {
        let mut i = 0usize;
        while i < self.parts.len() {
            let outcome = self.at(i).outcome;
            if let Some(id) = self.at(i).region
                && let Some(region) = self.entries.get_mut(id)
            {
                region.cone.push(i);
                match outcome {
                    Local::Selected(others) => {
                        if others {
                            region.flexible = true;
                        }
                    }
                    Local::Refused(category) => {
                        region.open.push(i);
                        region.rejected.push((i, category));
                    }
                    Local::Blocked => region.open.push(i),
                }
            }
            i = i.saturating_add(1);
        }
    }

    fn place(&mut self, groups: &Partition, key: Key) {
        if let Some(i) = groups.parent(key)
            && let Some(id) = self.at(i).region
        {
            let own = matches!(self.at(i).outcome, Local::Refused(_));
            if let Some(region) = self.entries.get_mut(id) {
                region.keys.push(key);
                if own {
                    region.report.push(key);
                }
            }
        }
    }

    pub(super) fn collect(&mut self, groups: &Partition, keys: &[Key]) {
        if self.failed {
            self.cones();
            self.assemble();
            self.distribute();
            for &k in keys {
                self.place(groups, k);
            }
        }
    }
}
