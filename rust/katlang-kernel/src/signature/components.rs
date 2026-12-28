//! Dependency-first components. First include candidate edges and
//! guard dependencies. A classified reading uses only its active reads.
//! All stacks are explicit, including the unfinished DFS.
//!
//! [law](https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/lean/KatLangArityLaws/SignatureCompletion.lean)

use super::{Index, Key, Pending, Read, System, Target};

pub(super) struct Domain {
    positions: Index<usize>,
    pub(super) keys: Vec<Key>,
    pub(super) links: Vec<Key>,
}

impl Domain {
    pub(super) fn of(system: &System, keys: &[Key]) -> Self {
        let mut positions = Index::new();
        let mut guard = Index::new();
        let mut list = Vec::new();
        for (i, &k) in keys.iter().enumerate() {
            list.push(k);
            positions.insert(k.0, 0, i);
            for r in system.equation(k).reads.iter() {
                if let Some(g) = r.guard {
                    guard.insert(g.0, 0, ());
                }
            }
        }
        let mut links = Vec::new();
        for &k in keys {
            if guard.get(k.0, 0).is_some() {
                links.push(k);
            }
        }
        Self {
            positions,
            keys: list,
            links,
        }
    }

    fn key(&self, i: usize) -> Key {
        let Some(&key) = self.keys.get(i) else {
            unreachable!("invariant: key in dependency region")
        };
        key
    }

    fn edges(&self, system: &System, classes: &[bool], candidates: bool) -> Edges {
        let mut readers = Edges::new(&self.keys);
        for (i, &k) in self.keys.iter().enumerate() {
            for &r in system.equation(k).reads.iter() {
                if candidates
                    && let Some(g) = r.guard
                    && let Some(&target) = self.positions.get(g.0, 0)
                {
                    readers.push(target, i);
                }
                if (candidates || active(r, classes))
                    && let Target::Equation(dest) = r.target
                    && let Some(&target) = self.positions.get(dest.0, 0)
                {
                    readers.push(target, i);
                }
            }
        }
        // Transposition in declaration order also orders the successors.
        let mut outgoing = Edges::new(&self.keys);
        for (target, list) in readers.adj.iter().enumerate() {
            for &source in list.iter() {
                outgoing.push(source, target);
            }
        }
        outgoing
    }

    pub(super) fn groups(&self, system: &System, classes: &[bool], candidates: bool) -> Partition {
        let edges = self.edges(system, classes, candidates);
        let mut walk = Dfs::new(&self.keys);
        for (root, _) in self.keys.iter().enumerate() {
            if walk.at(root).index.is_none() {
                walk.visit(root, &edges);
            }
        }
        walk.collect(self)
    }
}

pub(super) fn active(r: Read, classes: &[bool]) -> bool {
    if let Some(g) = r.guard {
        matches!(classes.get(g.0), Some(true))
    } else {
        true
    }
}

struct Edges {
    adj: Vec<Vec<usize>>,
}

impl Edges {
    fn new(keys: &[Key]) -> Self {
        let mut adj = Vec::new();
        for _k in keys {
            adj.push(Vec::new());
        }
        Self { adj }
    }

    fn push(&mut self, source: usize, target: usize) {
        if let Some(edges) = self.adj.get_mut(source) {
            edges.push(target);
        }
    }

    fn next(&self, node: usize, i: usize) -> Option<usize> {
        if let Some(edges) = self.adj.get(node)
            && let Some(&k) = edges.get(i)
        {
            return Some(k);
        }
        None
    }
}

#[derive(Clone, Copy)]
struct Vertex {
    index: Option<usize>,
    low: usize,
    group: Option<usize>,
}

#[derive(Clone, Copy)]
enum Step {
    Scan(usize, usize),
    Resume(usize, usize),
}

struct Dfs {
    vertices: Vec<Vertex>,
    path: Pending<usize>,
    work: Pending<Step>,
    next: usize,
    groups: usize,
}

impl Dfs {
    fn new(keys: &[Key]) -> Self {
        let mut vertices = Vec::new();
        for _k in keys {
            vertices.push(Vertex {
                index: None,
                low: 0,
                group: None,
            });
        }
        Self {
            vertices,
            path: Pending::new(),
            work: Pending::new(),
            next: 0,
            groups: 0,
        }
    }

    fn at(&self, node: usize) -> Vertex {
        let Some(&v) = self.vertices.get(node) else {
            unreachable!("invariant: local vertex")
        };
        v
    }

    fn enter(&mut self, node: usize) {
        if let Some(v) = self.vertices.get_mut(node) {
            v.index = Some(self.next);
            v.low = self.next;
            self.next = self.next.saturating_add(1);
        }
        self.path.push(node);
        self.work.push(Step::Scan(node, 0));
    }

    fn relax(&mut self, node: usize, next: usize) {
        if let Some(v) = self.vertices.get_mut(node)
            && next < v.low
        {
            v.low = next;
        }
    }

    fn finish(&mut self, node: usize) {
        while let Some(&j) = self.path.pop() {
            if let Some(v) = self.vertices.get_mut(j) {
                v.group = Some(self.groups);
            }
            if node == j {
                break;
            }
        }
        self.groups = self.groups.saturating_add(1);
    }

    fn scan(&mut self, edges: &Edges, node: usize, i: usize) {
        if let Some(next) = edges.next(node, i) {
            self.work.push(Step::Scan(node, i.saturating_add(1)));
            let v = self.at(next);
            if let Some(index) = v.index {
                if v.group.is_none() {
                    self.relax(node, index);
                }
            } else {
                self.work.push(Step::Resume(node, next));
                self.enter(next);
            }
        } else {
            let v = self.at(node);
            if matches!(v.index,Some(start) if start==v.low) {
                self.finish(node);
            }
        }
    }

    fn visit(&mut self, root: usize, edges: &Edges) {
        self.enter(root);
        while let Some(&step) = self.work.pop() {
            match step {
                Step::Scan(node, i) => self.scan(edges, node, i),
                Step::Resume(node, child) => self.relax(node, self.at(child).low),
            }
        }
    }

    fn collect(&self, domain: &Domain) -> Partition {
        let mut groups = Vec::new();
        while groups.len() < self.groups {
            groups.push(Vec::new());
        }
        let mut owners = Index::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if let Some(group) = v.group
                && let Some(list) = groups.get_mut(group)
            {
                let key = domain.key(i);
                list.push(key);
                owners.insert(key.0, 0, group);
            }
        }
        Partition { groups, owners }
    }
}

pub(super) struct Partition {
    pub(super) groups: Vec<Vec<Key>>,
    owners: Index<usize>,
}

impl Partition {
    pub(super) fn parent(&self, k: Key) -> Option<usize> {
        if let Some(&owner) = self.owners.get(k.0, 0) {
            Some(owner)
        } else {
            None
        }
    }
}
