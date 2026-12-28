//! [Operation-local structural limits][law]. Count occurrence records,
//! query subscriptions, and allocated metadata, independently of allocation
//! capacity and of the machine's free memory. Once refused, no settlement
//! can be reported as a semantic failure or be published.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/static-structure-resolver-2026-10.md#3-the-engine-stage-b3-0

#![warn(clippy::arithmetic_side_effects)]

use crate::graph::Graph;

pub const MAX_BYTES: usize = 1_073_741_824;

/// Storage units for one entry of an index with its key.
pub(crate) const ENTRY: usize = 3;

#[derive(Clone, Copy)]
pub struct Policy {
    pub envelope: usize,
    /// Deterministic host cancellation at a work checkpoint. This host
    /// model has no thread, callback, or capability for acquiring a module.
    pub cancel_at: Option<usize>,
}

impl Policy {
    /// The standard source policy. Infallible.
    pub fn standard() -> Self {
        Self {
            envelope: MAX_BYTES,
            cancel_at: None,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Stop {
    Cancelled,
    Source,
    Work(usize),
    Reads(usize),
    Entries(usize),
    Storage(usize),
    /// The number of links that would have to be classified together.
    Alternatives(usize),
}

pub struct Meter {
    pub work: usize,
    pub reads: usize,
    pub entries: usize,
    pub storage: usize,
    pub max_work: usize,
    pub max_reads: usize,
    pub max_entries: usize,
    pub max_storage: usize,
    pub failure: Option<Stop>,
    cancel_at: Option<usize>,
}

/// The extraction models checked multiplication. An unrepresentable
/// bound is at least as large as every representable counter.
pub(crate) fn scale(n: usize, multiplier: usize) -> usize {
    match n.checked_mul(multiplier) {
        Some(value) => value,
        None => usize::MAX,
    }
}

fn min(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// How much source an operation works on. Its limits follow from this.
#[derive(Clone, Copy)]
pub(crate) struct Size {
    pub(crate) nodes: usize,
    pub(crate) edges: usize,
}

impl Size {
    pub(crate) fn none() -> Self {
        Self { nodes: 0, edges: 0 }
    }

    /// A graph with everything in it, reachable or not.
    pub(crate) fn of(arena: &Graph) -> Self {
        let nodes = arena
            .nodes
            .len()
            .saturating_add(arena.bodies.len())
            .saturating_add(arena.members.len())
            .saturating_add(arena.patterns.len());
        let mut edges = arena.members.len().saturating_add(arena.nodes.len());
        for rows in arena.rows.iter() {
            edges = edges.saturating_add(rows.len());
        }
        for list in arena.patterns.iter() {
            edges = edges.saturating_add(list.len());
        }
        for links in arena.links.iter() {
            edges = edges.saturating_add(links.len());
        }
        Self { nodes, edges }
    }

    pub(crate) fn with(self, other: Self) -> Self {
        Self {
            nodes: self.nodes.saturating_add(other.nodes),
            edges: self.edges.saturating_add(other.edges),
        }
    }

    pub(crate) fn without(self, part: Self) -> Self {
        Self {
            nodes: self.nodes.saturating_sub(part.nodes),
            edges: self.edges.saturating_sub(part.edges),
        }
    }
}

impl Meter {
    /// A fresh budget for an operation on this graph.
    pub fn new(arena: &Graph, policy: Policy) -> Self {
        Self::sized(Size::of(arena), policy)
    }

    pub(crate) fn sized(source: Size, policy: Policy) -> Self {
        let bytes = min(policy.envelope, MAX_BYTES);
        let Size { nodes, edges } = source;
        let size = nodes.saturating_add(edges);
        let failure = if let Some(0) = policy.cancel_at {
            Some(Stop::Cancelled)
        } else if nodes > bytes / 32 || edges > bytes / 8 {
            Some(Stop::Source)
        } else {
            None
        };
        Self {
            work: 0,
            reads: 0,
            entries: 0,
            storage: 0,
            max_work: scale(size, 1024).saturating_add(16384),
            max_reads: scale(size, 4096).saturating_add(65536),
            max_entries: min(bytes / 1024, scale(size, 128).saturating_add(4096)),
            max_storage: bytes / 64,
            failure,
            cancel_at: policy.cancel_at,
        }
    }

    /// The same bounds for a separate piece of work. Reaching one does not
    /// stop the operation.
    pub(crate) fn apart(&self) -> Self {
        Self {
            work: 0,
            reads: 0,
            entries: 0,
            storage: 0,
            max_work: self.max_work,
            max_reads: self.max_reads,
            max_entries: self.max_entries,
            max_storage: self.max_storage,
            failure: None,
            cancel_at: None,
        }
    }

    pub(crate) fn stop(&mut self, reason: Stop) {
        if self.failure.is_none() {
            self.failure = Some(reason);
        }
    }

    pub(crate) fn spend(&mut self, amount: usize) -> bool {
        if amount > self.max_work.saturating_sub(self.work) {
            self.stop(Stop::Work(self.max_work));
        } else {
            self.work = self.work.saturating_add(amount);
            if let Some(limit) = self.cancel_at
                && self.work >= limit
            {
                self.stop(Stop::Cancelled);
            }
        }
        self.failure.is_none()
    }

    /// The work that the operation can still do. None after a refusal.
    pub(crate) fn unspent(&self) -> usize {
        if self.failure.is_some() {
            return 0;
        }
        self.max_work.saturating_sub(self.work)
    }

    /// The reads that the operation can still make. None after a refusal.
    pub(crate) fn unread(&self) -> usize {
        if self.failure.is_some() {
            return 0;
        }
        self.max_reads.saturating_sub(self.reads)
    }

    pub(crate) fn read(&mut self, amount: usize) -> bool {
        if amount > self.max_reads.saturating_sub(self.reads) {
            self.stop(Stop::Reads(self.max_reads));
        } else {
            self.reads = self.reads.saturating_add(amount);
        }
        self.failure.is_none()
    }

    pub(crate) fn allocate(&mut self, amount: usize) -> bool {
        if amount > self.max_storage.saturating_sub(self.storage) {
            self.stop(Stop::Storage(self.max_storage));
        } else {
            self.storage = self.storage.saturating_add(amount);
        }
        self.failure.is_none()
    }

    pub(crate) fn record(&mut self, amount: usize) -> bool {
        if amount > self.max_entries.saturating_sub(self.entries) {
            self.stop(Stop::Entries(self.max_entries));
        } else {
            self.entries = self.entries.saturating_add(amount);
        }
        self.failure.is_none()
    }
}
