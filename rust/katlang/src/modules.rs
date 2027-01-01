//! [Module admission][law] over a finite table of granted spellings,
//! canonical identities and deterministic host responses. No networking,
//! callbacks, expression execution or automatic clause selection.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules

use crate::{Notice, frontend, host, semantic};
pub use katlang_kernel::Profile;
pub use katlang_kernel::admission::joining::CopyBlock;
use katlang_kernel::admission::joining::{self, Submitted};
pub use katlang_kernel::modules::{Inputs, Limits, Resource, Response};
pub use katlang_kernel::prelude::Operation;
use katlang_kernel::{
    self as kernel, Analysis,
    admission::Verdict,
    budget::{Policy, Stop},
    exposure::Gate,
    graph::Spelling,
};

#[derive(Debug, PartialEq, Eq)]
pub enum Status {
    Cancelled,
    StaticLimit,
    Provisional,
    Rejected,
    AdmissionError(host::SourceRefusal),
    Admitted,
    InternalFailure,
}

#[derive(Debug, PartialEq, Eq)]
pub enum RootInputs {
    Ready,
    Whole,
    /// Zero-based row. Earlier rows must run before this gate can fire.
    Before {
        row: usize,
        names: Vec<String>,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct InvalidObservation;

pub struct Prepared {
    text: Vec<u16>,
    table: Inputs,
    input: Analysis,
    submitted: Option<Submitted>,
}

/// Analyze one worksheet with acquisition enabled. The table must include
/// the caller's prior admission decisions for all allowed URL spellings.
/// The current result owns the table and cached units for later selections.
pub fn prepare(source: &str, table: Inputs, capacity: usize) -> Prepared {
    prepare_with_operations(source, table, capacity, Profile::Native, &[])
}

/// Same input with caller-approved operation signatures. This describes
/// the prelude only. No operation implementation is invoked or stored.
pub fn prepare_with_operations(
    source: &str,
    table: Inputs,
    capacity: usize,
    profile: Profile,
    operations: &[Operation],
) -> Prepared {
    let text = frontend::units(source);
    let mut input = kernel::with_modules(
        &text,
        capacity,
        profile,
        operations,
        Policy::standard(),
        Some(&table),
    );
    frontend::complete_length(source, &mut input.document);
    Prepared {
        text,
        table,
        input,
        submitted: None,
    }
}

impl Prepared {
    fn refused(&self, error: host::Refusal) -> Status {
        match host::SourceRefusal::new(error, &self.text) {
            Ok(shown) => Status::AdmissionError(shown),
            Err(_) => Status::InternalFailure,
        }
    }

    /// Admit a host program made from the provisional view. Each edit
    /// installs a copy of the named clause member into an existing root
    /// property, optionally taking its output or opens from another root
    /// property. A fresh copy cannot conflict with its source. Use exactly
    /// one submission per parse, before requiring any of its clauses.
    pub fn submit_copies(mut self, changes: &[CopyBlock]) -> Option<Self> {
        if self.submitted.is_some() || !matches!(self.status(), Status::Admitted) {
            return None;
        }
        self.submitted = Some(joining::submit(&self.input, changes));
        Some(self)
    }

    pub fn status(&self) -> Status {
        if let Some(reason) = self.input.meter.failure {
            return match reason {
                Stop::Cancelled => Status::Cancelled,
                Stop::Unconfirmed(_) => Status::InternalFailure,
                Stop::Source
                | Stop::Work(_)
                | Stop::Reads(_)
                | Stop::Entries(_)
                | Stop::Storage(_)
                | Stop::Alternatives(_) => Status::StaticLimit,
            };
        }
        if self.input.provisional {
            return Status::Provisional;
        }
        if self.input.reports.errors != 0 {
            return Status::Rejected;
        }
        if let Some(submitted) = &self.submitted
            && let Some(error) = host::refusal(&submitted.program, submitted.result)
        {
            return self.refused(error);
        }
        match self.input.admission {
            Some(Verdict::Admitted) => Status::Admitted,
            Some(v) => match host::refusal(&self.input.program, v) {
                Some(error) => self.refused(error),
                None => Status::InternalFailure,
            },
            None => Status::InternalFailure,
        }
    }

    /// # Errors
    /// Malformed host text that cannot be represented in a Rust string
    /// is an observation failure. It does not erase the admission status.
    pub fn diagnostics(&self) -> Result<Vec<Notice>, InvalidObservation> {
        semantic::notices(&self.input, &self.text).or(Err(InvalidObservation))
    }

    /// Ordered requested canonical spellings, including refused fetches.
    pub fn requests(&self) -> Vec<&[u16]> {
        let mut result = Vec::new();
        for n in &self.input.modules.requests {
            if let Some(Spelling::Text(s)) = self.input.program.names.words.get(n.0) {
                result.push(s.as_slice());
            }
        }
        result
    }

    /// Only admitted input has a continuation. No missing input is
    /// attributed to a particular row without exact published metadata.
    pub fn root_inputs(&self) -> Option<RootInputs> {
        if self.submitted.is_some() || !matches!(self.input.admission, Some(Verdict::Admitted)) {
            return None;
        }
        let root = self.input.root?;
        let exposure = &self.input.exposure;
        Some(match exposure.gate(&self.input.program, root) {
            Gate::Ready => RootInputs::Ready,
            Gate::Whole(_) => RootInputs::Whole,
            Gate::Before(row) => {
                let ids = exposure.rows.as_ref()?.names.get(row)?;
                let names = ids
                    .iter()
                    .map(|&id| host::name(&self.input.program, id))
                    .collect();
                RootInputs::Before { row, names }
            }
        })
    }

    /// Clause handles are local to this parse. A pending clause alone
    /// does not block admission of its enclosing program. A program that
    /// is refused for its depth or its cost keeps no clause. A clause
    /// that was refused after its selection can be selected again.
    pub fn pending(&self) -> Vec<usize> {
        self.input.waiting().iter().map(|id| id.0).collect()
    }

    /// Consume a pending clause handle. Invalid or repeated selection, or
    /// selection on an unadmitted program, produces no acquisition.
    pub fn require(self, handle: usize) -> Option<Self> {
        let (input, submitted) = kernel::select_for(
            self.input,
            kernel::graph::Instance(handle),
            &self.table,
            self.submitted,
        )?;
        Some(Self {
            text: self.text,
            table: self.table,
            submitted,
            input,
        })
    }
}
