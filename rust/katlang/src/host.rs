//! Public admission for a prebuilt [host program][law]. No parser,
//! lowering or evaluator is called. Handles are local to one submission.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache

mod spelling;

use crate::diagnostic;
use katlang_kernel::{
    admission::{self, Conflict, Error, Field, Verdict, Violation},
    budget::Stop,
    graph::{Definition, Graph, Site, Spelling},
    host::{self as kernel},
    preflight::Rejection,
    source::{self, Limit},
};

pub use katlang_kernel::host::{
    Access, Algorithm, Body, Branch, Builtin, Comparison, Declaration, Entry, Expr, Head, Identity,
    Instance, Level, Mode, Name, Node, Number, Offset, Operator, Parent, Patterns, Requirement,
    Rows, Span, Submission, literal, submission,
};

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Phase {
    Encoding,
    Structure,
    Incoming,
    Admission,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Difference {
    AliasTarget,
    AliasKind,
    AliasOpens,
    AliasDeclarations,
    Declarations,
    Opens,
    Kind,
    Parameters,
    Output,
    Branches,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Reason {
    MalformedGraph,
    AstCycleDetected,
    AstDepthLimitExceeded(usize),
    Declaration {
        field: Difference,
        first: usize,
        conflicting: usize,
    },
    DuplicateProperty(String),
    ExplicitParametersRequireOutput,
    BranchArityMismatch {
        name: String,
        expected: usize,
        actual: usize,
    },
    BranchOutputArityMismatch {
        name: String,
        expected: usize,
        actual: usize,
    },
    IllegalInEval(String),
    /// This implementation gave up before it found an answer.
    ResourceLimitExceeded,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Refusal {
    pub phase: Phase,
    pub reason: Reason,
    /// Half-open UTF-16 offsets when the host recorded the relevant location.
    pub range: Option<(usize, usize)>,
    pub message: String,
}

/// A refused program that was read from a text, and its place there.
#[derive(Debug, PartialEq, Eq)]
pub struct SourceRefusal {
    pub refusal: Refusal,
    pub span: Option<crate::Span>,
}

/// Owns the identified program. No API admits a tree and then accepts
/// a replacement program under that verdict.
pub struct Admitted(kernel::Decision);

impl Admitted {
    pub fn parent_token(&self, handle: Parent) -> Option<usize> {
        self.0.parent_token(handle)
    }
}

/// Consume a tree and check its actual graph, including unreachable declarations
/// and host parents of reachable nodes.
///
/// # Errors
/// Returns the first structural, incoming or admission refusal. A dangling
/// handle or an unrepresentable payload is a malformed host encoding.
pub fn admit(program: Submission, entry: Entry) -> Result<Admitted, Refusal> {
    let d = kernel::submit(program, entry);
    match refusal(&d.program, d.result) {
        Some(error) => Err(error),
        None => Ok(Admitted(d)),
    }
}

pub(crate) fn name(g: &Graph, n: Name) -> String {
    match g.names.words.get(n.0) {
        Some(Spelling::Text(units)) => String::from_utf16_lossy(units),
        _ => String::new(),
    }
}

fn range(site: Option<Site>) -> Option<(usize, usize)> {
    site.filter(|s| s.in_document())
        .map(|s| (s.span.start.0, s.span.end.0))
}

fn variant(kind: Definition) -> &'static str {
    match kind {
        Definition::Family => "a clause family",
        Definition::Alias { .. } => "a callable alias",
        Definition::Inferred | Definition::Written | Definition::Branch | Definition::Native(_) => {
            "an algorithm with output rows"
        }
    }
}

fn target(g: &Graph, id: Instance) -> String {
    if let Definition::Alias { target, .. } = g.body(id).kind {
        spelling::alias(g, target)
    } else {
        String::new()
    }
}

fn conflict(g: &Graph, c: Conflict) -> (Difference, String) {
    let (field, part, change) = match c.field {
        Field::AliasTarget => {
            return (
                Difference::AliasTarget,
                format!(
                    "callable aliases with targets {} and {} share one declaration identity; give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)",
                    target(g, c.first),
                    target(g, c.next)
                ),
            );
        }
        Field::AliasKind => {
            let description = if matches!(
                g.body(c.first).kind,
                Definition::Alias {
                    reference: true,
                    ..
                }
            ) {
                "kind (the first is a transparent reference, the other a structural forwarding carrier)"
            } else {
                "kind (the first is a structural forwarding carrier, the other a transparent reference)"
            };
            (Difference::AliasKind, description.to_owned(), "its kind")
        }
        Field::Kind => (
            Difference::Kind,
            format!(
                "kind (the first is {}, the other {})",
                variant(g.body(c.first).kind),
                variant(g.body(c.next).kind)
            ),
            "its kind",
        ),
        Field::Parameters => (
            Difference::Parameters,
            "their parameters".into(),
            "its parameters",
        ),
        Field::Output => (
            Difference::Output,
            "their output rows".into(),
            "its output rows",
        ),
        Field::Branches => (
            Difference::Branches,
            "their branches".into(),
            "its branches",
        ),
        Field::AliasOpens => (
            Difference::AliasOpens,
            "their open targets".into(),
            "its open targets",
        ),
        Field::Opens => (
            Difference::Opens,
            "their open targets".into(),
            "its open targets",
        ),
        Field::AliasDeclarations => (
            Difference::AliasDeclarations,
            "their own declarations".into(),
            "its declarations",
        ),
        Field::Declarations => (
            Difference::Declarations,
            "their own declarations".into(),
            "its declarations",
        ),
    };
    let message = if c.field.rank() < 2 {
        format!(
            "callable aliases with target {} share one declaration identity but differ in {part}; give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing {change})",
            target(g, c.next)
        )
    } else {
        format!(
            "algorithms that share one declaration identity differ in {part}; one algorithm declaration must denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm instead of copying one and changing {change})"
        )
    };
    (field, message)
}

fn illegal(g: &Graph, v: Violation) -> (Reason, String) {
    if let Violation::Declaration(c) = v {
        let (field, text) = conflict(g, c);
        return (
            Reason::Declaration {
                field,
                first: c.first.0,
                conflicting: c.next.0,
            },
            format!("Illegal in eval: {text}"),
        );
    }
    let text=match v{
        Violation::HostMisplaced=>"a host scope identity may only mark an ownerless host-built parent scope level".into(),
        Violation::HostIncoherent(t)=>format!("host scope identity {t} marks two different scope levels"),
        Violation::InvalidAlias(n)=>format!("callable alias target {} is not a name or a declared member path",spelling::open(g,n)),
        Violation::AliasCycle(_)=>"callable alias cycle: an alias target leads back to an alias already on its chain".into(),
        Violation::SingletonSequence=>"A sequence pattern with exactly one non-collecting item is invalid: KatLang has no one-item sequence value. Bind the whole value with a plain name, or use the list pattern `[x]` for a one-element list.".into(),
        Violation::MultipleCollecting=>"Only one collecting binding is allowed per pattern level.".into(),
        Violation::RepeatedCollecting=>"Repeated parameter names cannot include collecting bindings.".into(),
        Violation::DirectCollector=>"A clause family has one fixed call arity, so a collecting binding cannot stand directly among its call arguments. Collect inside a list pattern `[head, *rest]` or a sequence pattern `(head, *rest)`, or gather the arguments in an ordinary single-clause definition.".into(),
        Violation::InvalidMeta|Violation::MetaClause=>"`meta` may modify only a plain, fixed parameter name written once at the top level of an ordinary parameter list.".into(),
        // Each of these has an error of its own.
        Violation::Declaration(_)|Violation::Duplicate(_)|Violation::MissingOutput|Violation::BranchArity(..)|Violation::BranchOutput(..)=>String::new(),
    };
    let message = format!("Illegal in eval: {text}");
    (Reason::IllegalInEval(text), message)
}

fn diagnostic(g: &Graph, v: Violation) -> (Reason, String) {
    match admission::translate(g,v){
        Error::Illegal(detail)=>illegal(g,detail),
        Error::Duplicate(n)=>{
            let property=name(g,n);
            let message=format!("Property '{property}' is already defined.");
            (Reason::DuplicateProperty(property),message)
        }
        Error::MissingOutput=>(Reason::ExplicitParametersRequireOutput,
            "This algorithm declares explicit parameters but does not define an output. Remove the algorithm parameters if it is only a container, declare parameters on the relevant property instead, or define an algorithm output.".into()),
        Error::Arity(n,expected,actual)|Error::Output(n,expected,actual)=>{
            let name=n.map(|key|name(g,key)).unwrap_or_else(||"conditional".to_owned());
            let (kind,what)=if matches!(v,Violation::BranchOutput(..)){("output","output ")}else{("pattern","")};
            let text=format!("All branches of conditional algorithm '{name}' must have the same top-level {kind} arity. Expected {expected} (from first branch), but a branch has {what}arity {actual}");
            let reason=if matches!(v,Violation::BranchOutput(..)){
                Reason::BranchOutputArityMismatch{name,expected,actual}
            }else{Reason::BranchArityMismatch{name,expected,actual}};
            (reason,text)
        }
    }
}

/// The same admission limits apply to all submitted graphs, including
/// those that contain only expressions and lists.
fn bound(reason: Stop) -> String {
    let (kind, limit) = match reason {
        Stop::Work(n) => ("work", n),
        Stop::Storage(n) => ("storage", n),
        Stop::Reads(n) => ("read", n),
        Stop::Entries(n) => ("entry", n),
        Stop::Source => return "The program is too large to check for admission".to_owned(),
        Stop::Alternatives(n) => ("alternative", n),
        Stop::Cancelled => return "The admission check was cancelled".to_owned(),
        Stop::Unconfirmed(_) => {
            return "The admission check found a signature that its callees do not confirm"
                .to_owned();
        }
    };
    format!("Checking this program exceeded the {kind} limit of {limit} units")
}

pub(crate) fn refusal(g: &Graph, v: Verdict) -> Option<Refusal> {
    let (phase,site,reason,message)=match v{
        Verdict::Admitted=>return None,
        Verdict::Malformed=>(Phase::Encoding,None,Reason::MalformedGraph,"The submitted graph contains an invalid handle or payload.".to_owned()),
        Verdict::Structure(Rejection::Cycle(site))=>(Phase::Structure,site,Reason::AstCycleDetected,
            "The program tree contains a reference cycle, so it is not a valid KatLang program structure. KatLang ASTs must be acyclic: shared subtrees are allowed, but no node may reach itself through its own children".into()),
        Verdict::Structure(Rejection::Depth(limit,site))=>(Phase::Structure,site,Reason::AstDepthLimitExceeded(limit),
            format!("Structural AST depth limit of {limit} weighted units was exceeded: the program tree is nested too deeply to process safely. This is separate from the runtime recursion limit on algorithm invocations. Split the program into smaller properties")),
        Verdict::Incoming(v)=>{
            let (reason,message)=diagnostic(g,v);
            (Phase::Incoming,None,reason,message)
        }
        Verdict::Limit(reason)=>(Phase::Admission,None,Reason::ResourceLimitExceeded,bound(reason)),
        Verdict::Refused(f)=>{
            let (reason,message)=diagnostic(g,f.violation);
            (Phase::Admission,f.site,reason,message)
        }
    };
    Some(Refusal {
        phase,
        range: range(site),
        reason,
        message,
    })
}

impl SourceRefusal {
    pub(crate) fn new(refusal: Refusal, text: &[u16]) -> Result<Self, Limit> {
        let mut span = None;
        if let Some((start, end)) = refusal.range {
            let place = source::Span {
                start: source::Offset(start),
                end: source::Offset(end),
            };
            span = Some(diagnostic::span(text, place)?);
        }
        Ok(Self { refusal, span })
    }

    pub fn terminal_message(&self) -> String {
        crate::frontend::terminal(self.span, &self.refusal.message)
    }
}
