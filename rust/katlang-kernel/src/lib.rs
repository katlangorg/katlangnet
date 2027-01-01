//! Safe sequential computations shared by the engine and the extracted Lean model.
//! See [source syntax](../../SYNTAX.md), the [execution contract](../../FRAGMENT.md)
//! and [one-level binder][binding].
//!
//! [binding]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#collecting-parameters

// Keep propagation an explicit match in the extracted code. The pinned
// backend cannot reconstruct Try's shared residual block inside a loop.
macro_rules! supported {
    ($operation:expr) => {
        match $operation {
            Ok(value) => value,
            Err(error) => return Err(error),
        }
    };
}

pub mod admission;
pub mod binder;
pub mod budget;
mod catalog;
mod completion;
pub mod decimal;
pub mod diagnostics;
mod elaboration;
mod evaluation;
pub mod exposure;
pub mod graph;
pub mod host;
mod layout;
mod lower;
mod materialization;
pub mod modules;
pub use materialization::{select_clause, select_for};
mod parser;
pub use parser::parse;
pub mod overlay;
pub mod preflight;
pub mod prelude;
mod projection;
pub mod raw;
mod reader;
mod recovery;
pub mod reports;
pub mod rewrite;
pub mod scope;
pub mod signature;
pub mod walk;
pub use reader::Profile;
pub mod lexer;
pub mod source;
pub mod structure;
mod syntax;
pub mod unicode;

pub use elaboration::{Diagnostic, Procedure, refusal};
pub use evaluation::{Answer, Arity, CallLevel, Event, Item, Report, State, Value};
pub use lower::Region;
pub use syntax::Parameter;

/// One parse and its program. The native caller and structural observers
/// consume this same operation, including on a recovered document.
pub struct Analysis {
    deferred: materialization::Deferred,
    /// The clause that the latest operation selected, if it was one.
    pub clause: Option<graph::Instance>,
    pub admission: Option<admission::Verdict>,
    pub document: raw::Document,
    pub program: graph::Graph,
    pub root: Option<graph::Instance>,
    pub region: Region,
    pub prelude: prelude::Prelude,
    pub scopes: scope::Scopes,
    pub facts: structure::Facts,
    pub meter: budget::Meter,
    pub map: overlay::Map,
    pub selection: signature::Selection,
    pub provisional: bool,
    pub structural: Option<preflight::Rejection>,
    pub modules: modules::Modules,
    pub withheld: Option<reports::Reports>,
    pub reports: reports::Reports,
    pub rewrites: rewrite::Rewrites,
    pub exposure: exposure::Exposure,
}

impl Analysis {
    /// The declaration that signature completion reads for a name or path.
    /// It is the last of several declarations with one name. None if the
    /// reference has no static declaration.
    pub fn declaration(&self, n: graph::Node) -> Option<graph::Member> {
        let refs = signature::References {
            scopes: &self.scopes,
            facts: &self.facts,
            map: &self.map,
        };
        refs.member(&self.program, n)
    }

    /// The signatures of the latest operation. None if a limit ended the
    /// selection or it never began.
    pub fn selected(&self) -> Option<&signature::Selection> {
        if self.selection.finished {
            return Some(&self.selection);
        }
        None
    }
}

/// Process UTF-16 units with the specified raw resource profile.
///
/// # Panics
/// None. Only retained syntax supplies graph edges.
pub fn analyze(text: &[u16], capacity: usize, profile: Profile) -> Analysis {
    process(text, capacity, profile, &[])
}

/// The same front end with the host operations of this run.
pub fn process(
    text: &[u16],
    capacity: usize,
    profile: Profile,
    operations: &[prelude::Operation],
) -> Analysis {
    with_policy(
        text,
        capacity,
        profile,
        operations,
        budget::Policy::standard(),
    )
}

/// Structural accounting and deterministic cancellation are operation-local.
pub fn with_policy(
    text: &[u16],
    capacity: usize,
    profile: Profile,
    operations: &[prelude::Operation],
    policy: budget::Policy,
) -> Analysis {
    with_modules(text, capacity, profile, operations, policy, None)
}

/// Consume a finite, host-supplied table of module outcomes. With no
/// table the ordinary no-downloader behavior applies even on recovery.
pub fn with_modules(
    text: &[u16],
    capacity: usize,
    profile: Profile,
    operations: &[prelude::Operation],
    policy: budget::Policy,
    inputs: Option<&modules::Inputs>,
) -> Analysis {
    // The per-source refusal takes precedence. A root that fits it must
    // reserve its whole length before parsing or inspecting any grant.
    if let Some(table) = inputs
        && text.len() <= lexer::MAX_SOURCE
        && text.len() > table.limits.aggregate
    {
        return aggregate_refusal(
            text.len(),
            table.limits.aggregate,
            capacity,
            profile,
            policy,
        );
    }
    let document = parse(text, capacity, profile);
    complete(acquire(text, document, profile, operations, policy, inputs))
}

fn acquire(
    text: &[u16],
    document: raw::Document,
    profile: Profile,
    operations: &[prelude::Operation],
    policy: budget::Policy,
    inputs: Option<&modules::Inputs>,
) -> Loaded {
    let mut program = graph::Graph::empty();
    let region = lower::append(graph::Unit(0), text, &document, &mut program);
    let root = lower::root(region, &document);
    let before = budget::Size::of(&program);
    let prelude = prelude::install(&mut program, operations);
    let around = budget::Size::of(&program).without(before);
    let mut initial = reports::Reports::new(&document.diagnostics);
    let settings = modules::Settings {
        length: text.len(),
        directive: program.property(prelude.directive).name,
        blocked: document.diagnostics.blocked(),
        capacity: document.diagnostics.capacity,
        profile,
    };
    let modules = modules::load(&mut program, root, prelude, settings, inputs, &mut initial);
    let recovery = program.slot(graph::Definition::Inferred);
    let deferred = materialization::Deferred::new(settings, policy, recovery, prelude, around);
    Loaded {
        document,
        program,
        root,
        region,
        prelude,
        initial,
        modules,
        deferred,
    }
}

struct Loaded {
    document: raw::Document,
    program: graph::Graph,
    root: Option<graph::Instance>,
    region: Region,
    prelude: prelude::Prelude,
    initial: reports::Reports,
    modules: modules::Modules,
    deferred: materialization::Deferred,
}

fn complete(input: Loaded) -> Analysis {
    publish(passes(input))
}

// Publication is a single decision over the candidate, including the
// complete raw error bit. A pending clause alone is no refusal.
fn eligible(a: &Analysis) -> bool {
    !a.document.diagnostics.blocked()
        && !a.provisional
        && a.reports.errors == 0
        && a.structural.is_none()
        && a.meter.failure.is_none()
        && a.rewrites.complete
        && a.exposure.complete
}

fn publish(mut a: Analysis) -> Analysis {
    a.modules.published = eligible(&a);
    if a.modules.published
        && let Some(id) = a.root
    {
        let verdict = admission::check_root(&mut a.program, id);
        if matches!(verdict, admission::Verdict::Admitted) {
            materialization::record_admission(&mut a);
        }
        a.admission = Some(verdict);
    }
    a
}

/// A resource limit preserves earlier reports. Cancellation is terminal
/// and never introduces a diagnostic.
fn reportable(stop: Option<budget::Stop>) -> bool {
    !matches!(stop, Some(budget::Stop::Cancelled))
}

/// Settle the names of one operation, select its signatures and write the
/// calls that they imply.
fn resolve(a: &mut Analysis, root: Option<graph::Instance>) {
    structure::settle(
        &a.program,
        &mut a.scopes,
        &mut a.facts,
        &mut a.deferred.layers,
        &mut a.meter,
    );
    a.deferred.retain(&a.program, &a.scopes, a.prelude);
    a.map.extend(&a.program);
    let detected = a.meter.failure.is_none();
    if detected {
        a.map.detect(&mut a.program, &a.facts, &a.scopes);
    }
    if a.structural.is_none() {
        signature::complete(
            &mut a.program,
            &a.scopes,
            &a.facts,
            &a.map,
            &mut a.selection,
            &mut a.meter,
        );
    }
    a.rewrites = rewrite::apply(
        &mut a.program,
        &mut a.map,
        &a.scopes,
        &a.facts,
        &a.selection,
        &mut a.meter,
    );
    // Detection commits the independent reports even when selection
    // fails. Reports awaiting a rewrite require *all* its clauses.
    if detected && reportable(a.meter.failure) {
        a.reports.detection(
            &a.program,
            &a.scopes,
            &a.facts,
            &a.map,
            (root, a.rewrites.complete),
            &mut a.meter,
        );
    }
    if a.selection.finished || a.selection.interrupted.is_some() {
        a.reports.selection(&a.program, &a.scopes, &a.selection);
    }
    if a.rewrites.complete || (a.rewrites.stopped.is_some() && reportable(a.meter.failure)) {
        a.reports.rewrite(
            &a.program,
            &a.selection,
            &a.scopes,
            &a.rewrites,
            &a.facts,
            &a.map,
        );
    } else if a.selection.interrupted.is_some() {
        report_prefix(a);
        // A successful diagnostic recovery is never a completed rewrite.
        a.rewrites.complete = false;
    }
}

// Pending clauses select on entry to the rewrite. The selector can
// discover the stop before the eager rewrite is materialized. Recover
// its earlier diagnostics under a separate bounded meter, leaving the
// operation's stop, incomplete flags and publication decision intact.
// This never selects another unit or retries the failed one.
fn report_prefix(a: &mut Analysis) {
    let mut recovery = a.meter.apart();
    signature::prepare_rewrite(
        &mut a.program,
        &a.scopes,
        &a.facts,
        &a.map,
        &mut a.selection,
        &mut recovery,
    );
    // A limit of this recovery stays private. A broken invariant does not,
    // and the stop that led here must not hide it.
    if let Some(budget::Stop::Unconfirmed(_)) = recovery.failure {
        a.meter.failure = recovery.failure;
    }
    if recovery.failure.is_none() {
        rewrite::prepared(
            &mut a.program,
            &mut a.map,
            &a.scopes,
            &a.facts,
            &a.selection,
            &mut recovery,
            &mut a.rewrites,
        );
        if reportable(recovery.failure) {
            a.reports.rewrite(
                &a.program,
                &a.selection,
                &a.scopes,
                &a.rewrites,
                &a.facts,
                &a.map,
            );
        }
    }
}

/// Find the reads inside a body that no call can ever let through.
fn check_reads(mut a: Analysis, id: graph::Instance) -> Analysis {
    let around = signature::References {
        scopes: &a.scopes,
        facts: &a.facts,
        map: &a.map,
    };
    let (denied, meter) = a
        .exposure
        .check(&a.program, around, &a.selection, id, a.meter);
    a.meter = meter;
    if reportable(a.meter.failure) {
        a.reports.denials(&a.program, &denied);
    }
    a
}

/// A stop is reported once, after everything that was found before it. An
/// equation without confirmation is no limit, and its notice says so.
fn check_limits(a: &mut Analysis) {
    let reason = match a.meter.failure {
        None | Some(budget::Stop::Cancelled) => return,
        Some(budget::Stop::Unconfirmed(i)) => reports::Reason::Unconfirmed(i),
        Some(
            budget::Stop::Source
            | budget::Stop::Work(_)
            | budget::Stop::Reads(_)
            | budget::Stop::Entries(_)
            | budget::Stop::Storage(_)
            | budget::Stop::Alternatives(_),
        ) => reports::Reason::StaticLimit,
    };
    a.reports.error(reports::Phase::Analysis, None, reason);
}

/// Derive what each declaration of the program requires.
fn classify(mut a: Analysis, selected: bool) -> Analysis {
    let (access, meter) = exposure::derive(
        &a.program,
        &a.scopes,
        &a.facts,
        &a.map,
        a.root,
        selected && a.structural.is_none(),
        a.meter,
    );
    a.exposure = access;
    a.meter = meter;
    if a.reports.errors == 0
        && a.selection.finished
        && a.exposure.complete
        && let Some(id) = a.root
    {
        a = check_reads(a, id);
    }
    a
}

/// Construct the rootless recovery state without passing the refused
/// source, host operations or resource table to any front-end walk.
fn aggregate_refusal(
    length: usize,
    limit: usize,
    capacity: usize,
    profile: Profile,
    policy: budget::Policy,
) -> Analysis {
    let capacity = if capacity > lexer::MAX_NOTICES {
        lexer::MAX_NOTICES
    } else {
        capacity
    };
    let document = raw::Document {
        tokens: Vec::new(),
        numbers: Vec::new(),
        tree: raw::Tree::new(),
        root: None,
        diagnostics: diagnostics::Notices::new(capacity),
        first_reserved: None,
        height: None,
    };
    let loaded = acquire(&[], document, profile, &[], policy, None);
    let (mut a, _, _) = begin(loaded);
    a.modules.enabled = true;
    a.reports.error(
        reports::Phase::Loading,
        None,
        reports::Reason::AggregateRoot(length, limit),
    );
    a
}

fn begin(input: Loaded) -> (Analysis, Option<reports::Reports>, Option<graph::Instance>) {
    let Loaded {
        document,
        program,
        root,
        region,
        prelude,
        initial,
        modules: units,
        deferred,
    } = input;
    let provisional = units.missing;
    let (notices, original) = if provisional {
        (
            reports::Reports::with_capacity(document.diagnostics.capacity),
            Some(initial),
        )
    } else {
        (initial, None)
    };
    let mut meter = budget::Meter::new(&program, deferred.policy).for_source();
    if units.cancelled {
        meter.stop(budget::Stop::Cancelled);
    }
    if budget::overgrown(&program, deferred.policy) {
        meter.stop(budget::Stop::Source);
    }
    let structural = preflight::source(&program, root, units.enabled);
    let admitted = if structural.is_some() || meter.failure.is_some() {
        None
    } else {
        root
    };
    let scopes = scope::build(&program, prelude, admitted);
    let a = Analysis {
        deferred,
        clause: None,
        admission: None,
        document,
        program,
        root,
        region,
        prelude,
        scopes,
        facts: structure::Facts::empty(prelude),
        meter,
        map: overlay::Map::empty(),
        selection: signature::Selection::empty(),
        provisional,
        structural,
        modules: units,
        withheld: None,
        reports: notices,
        rewrites: rewrite::Rewrites::empty(),
        exposure: exposure::Exposure::withheld(),
    };
    (a, original, admitted)
}

fn passes(input: Loaded) -> Analysis {
    let recovery = input.deferred.recovery;
    let (mut a, original, admitted) = begin(input);
    resolve(&mut a, admitted);
    if a.meter.failure.is_none() {
        a.deferred.identify(&mut a.program, &a.scopes, &[]);
    }
    if a.structural.is_none() && a.meter.failure.is_none() {
        a.structural = preflight::source(&a.program, a.root, false);
    }
    let selected = a.rewrites.complete && !a.reports.refused;
    if a.structural.is_none() && a.meter.failure.is_none() {
        a.scopes.complete(&a.program);
        a.reports
            .validate(&a.program, &a.scopes, &a.facts, selected);
    }
    a = classify(a, selected);
    if a.structural.is_some() || a.meter.failure.is_some() {
        a.root = Some(recovery);
    }
    if let Some(prefix) = original {
        a.withheld = Some(a.reports);
        a.reports = prefix;
    }
    // Limits belong to the operation, even when its semantic reports wait.
    check_limits(&mut a);
    if let Some(refusal) = a.structural {
        a.reports.structure(refusal);
    }
    a
}

/// A blocked analysis cannot have an execution result. An unsupported
/// execution remains distinguishable from a front-end diagnostic.
pub struct Delivery {
    pub input: Analysis,
    pub execution: Option<Result<Report, source::Limit>>,
}

/// The only path from source analysis to evaluation. An input gate
/// that requires a prefix is left for a later execution milestone.
fn project_execution(
    text: &[u16],
    input: &Analysis,
    id: graph::Instance,
) -> Result<Report, source::Limit> {
    if !matches!(
        input.exposure.gate(&input.program, id),
        exposure::Gate::Ready
    ) {
        return Err(source::Limit::Binding);
    }
    let program = supported!(elaboration::elaborate(text, input, id));
    evaluation::execute(program)
}

fn deliver(text: &[u16], input: Analysis) -> Delivery {
    let execution = if matches!(input.admission, Some(admission::Verdict::Admitted))
        && let Some(root) = input.root
    {
        Some(project_execution(text, &input, root))
    } else {
        None
    };
    Delivery { input, execution }
}

/// Process the whole UTF-16 input before considering execution eligibility.
pub fn run(text: &[u16]) -> Delivery {
    deliver(text, analyze(text, lexer::MAX_NOTICES, Profile::Native))
}
