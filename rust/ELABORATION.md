# Elaboration and admission

The library and CLI use one source route. [`run`](katlang-kernel/src/lib.rs)
consumes UTF-16 text, obtains an analysis and gates execution on that
analysis. The [host route](katlang/src/host.rs) accepts a graph whose names
and parameter occurrences the host has already distinguished. It joins
the source route at [program admission](katlang-kernel/src/admission.rs).
Only the [execution fragment](FRAGMENT.md) can return a computed value.

## Four observations

These examples use the public library alone. They run as documentation
tests. The first call returns the value of its argument.

```rust
use katlang::{Outcome, View, eval};

let result = eval("Id(a) = a\nId(true)");
let Outcome::Success { value, emitted } = result.outcome else { panic!("expected true") };
assert_eq!(value.view(), View::Boolean(true));
assert_eq!(emitted, 1);
```

The next worksheet is valid. Its formula infers the parameters `a, t, b`
in that order. The receiver precedes the fallback name and arguments.
[`prepare`](katlang/src/modules.rs) reaches the handoff with no missing
root input. Evaluating a number is outside this fragment. The [semantic
observer](katlang/tests/semantic) separately checks the actual parameters.

```rust
use katlang::{Outcome, eval, modules::{Inputs, Limits, RootInputs, Status, prepare}};

let text = "K = a.t(b)\n0";
let inputs = Inputs { resources: vec![], limits: Limits::standard() };
let analysis = prepare(text, inputs, 1000);
assert_eq!(analysis.status(), Status::Admitted);
assert_eq!(analysis.root_inputs(), Some(RootInputs::Ready));
assert!(analysis.requests().is_empty());
assert!(matches!(eval(text).outcome, Outcome::Unsupported { .. }));
```

An explicit empty parameter list closes the declaration. The parser
accepts the name, then detection rejects it. A front-end failure leaves
no publication.

```rust
use katlang::{DiagnosticCode, Outcome, Phase, eval};

let result = eval("F() = typo");
let Outcome::SyntaxErrors(notices) = result.outcome else { panic!("expected refusal") };
assert_eq!(notices.len(), 1);
assert_eq!(notices[0].code, DiagnosticCode::UndeclaredIdentifier);
assert_eq!(notices[0].phase, Phase::Detection);
assert!(result.publication.is_none());
```

Two host occurrences of declaration 14 have different written outputs.
The same numerical value can have two stored representations. Admission
compares all 128 bits. The [host tests](katlang/tests/host.rs) also compare
`1000` with `1e3`, and accept `1e3` beside `1E+3`.

```rust
use katlang::host::{Algorithm, Body, Difference, Entry, Expr, Identity, Level, Node,
    Patterns, Phase, Reason, Rows, Submission, admit, literal, submission};

fn occurrence(p: &mut Submission, spelling: &str) -> Node {
    let text: Vec<u16> = spelling.encode_utf16().collect();
    let number = literal(&text, false).unwrap();
    let expr = p.expression(Expr::Number(number), None);
    let output = p.rows(vec![expr]);
    let body = p.algorithm(Algorithm {
        identity: Identity(14),
        scope: Level { parent: None, opens: Rows(0), declarations: vec![] },
        body: Body::User { parameters: Patterns(0), explicit: false, output },
    });
    p.expression(Expr::Block(body), None)
}

let mut p = submission();
let left = occurrence(&mut p, "1");
let right = occurrence(&mut p, "1.0");
let both = p.rows(vec![left, right]);
let entry = Entry::Expression(p.expression(Expr::List(both), None));
let Err(error) = admit(p, entry) else { panic!("expected a conflict") };
assert_eq!(error.phase, Phase::Admission);
assert!(matches!(error.reason, Reason::Declaration { field: Difference::Output, .. }));
```

## From a document to a program

When the loader has a configured aggregate, the per-source size check
has priority. A root within that size bound that exceeds the aggregate
gets one `AggregateSourceLengthExceeded` before parsing. No module is
requested. The [root reservation proof](proofs/Proofs/M4/RootReservation.lean)
describes the empty recovery record of a returned refusal, including the
count and overflow marker when the internal report capacity is zero.

1. [Parsing](SYNTAX.md) produces a document, including recovery, source
   extents, ordered groups, reports and a blocking bit. [Lowering](katlang-kernel/src/lower.rs)
   preserves written occurrences, branch heads and the distinctions among
   slots, captures, lists and blocks. [Prelude installation](katlang-kernel/src/prelude.rs)
   supplies identities used for shadowing, Math and host operations.
   In `F(0) = ({ 1 })` redundant grouping can leave an unused body in
   parser storage. The [clause projection](proofs/Relations/M4/CoreBridge.lean)
   checks rows reached from the root, blocks, properties and arms.
   [Stored examples](proofs/Proofs/M4/ClauseWrapper.lean) distinguish
   discarded grouping bodies from a second use of the clause block.
   A proof of this separation for every parser result remains open.
2. [Acquisition](katlang-kernel/src/modules.rs) considers the root syntax
   decision before any host request. A [structural check](katlang-kernel/src/preflight.rs)
   measures the combined graph. [Scopes](katlang-kernel/src/scope.rs)
   distinguish physical ancestry, parameters, properties, branches and
   the isolated ancestry of inline and imported providers.
3. [Static structure](katlang-kernel/src/structure.rs) resolves owners
   before open providers and promotion. Each structural dot edge has
   its own receiver, declaration or miss, possible fallback and role.
   An inaccessible selected declaration never authorizes an extension.
   The [overlay](katlang-kernel/src/overlay.rs) keeps the correspondence
   with the written term and the separate identity of a shared signature.
4. [Signature selection](katlang-kernel/src/signature.rs) groups the real
   reads into systems and components. Reads see a complete prior round.
   A waiting read records the guard that prevented a decision. A split
   uses its position when that position is still free in the current
   component. Either choice partitions the same admissible assignments.
   Reporting a rejected group before selection requires a fixed verdict
   for every member. Guard choices need support.
   A cycle in an inferred answer or ambiguity
   among grounded answers differs from exhausting a host budget.
   [Rewriting](katlang-kernel/src/rewrite.rs) uses the selected table.
   A transparent `A = P` and a forwarding carrier `A = { P }` preserve
   different structure. A closed declaration forwards by binding name.
   A marked call can generate a spread. A bare value read stays one value.
   A marked reference in a pending clause can still depend on a loaded
   declaration. Its role and the next argument's position use the same
   [call decision](katlang-kernel/src/signature/roles.rs) until that
   reference is decided.
5. The transformed graph passes a second structural check. Completed
   signatures feed validation and [exposure](katlang-kernel/src/exposure.rs).
   A required name includes its owner. Root requirements are computed
   separately for each output row. The [diagnostic passes](katlang-kernel/src/reports.rs)
   retain order, including reports anchored to an earlier site.
6. Publication requires a root for admission, no raw or later blocking
   error, no unresolved eager import, no structural or resource failure,
   a complete rewrite and a complete exposure result. Only the resulting
   admitted graph can reach the [execution projection](katlang-kernel/src/projection.rs).
   The raw shape and spelling are checked against the resolved body.
   Execution reuses the parsed document. The binder compares the
   reference text with the parameter names. The projection checks
   the resolved owner and the corresponding parameter position.

In `tick()\n1 / 0\nx + y + x\nz`, [`root_inputs`](katlang/src/modules.rs)
returns `Before { row: 2, names: ["x", "y"] }`. An evaluator would first
have the opportunity to tick and fail on division. Row 2 uses zero-based
numbering. This is a gate, with no simulation or credit for those effects.
The [handoff tests](katlang/tests/materialization.rs) inspect the gate.

[The gate proof](proofs/Proofs/M4/SourceGate.lean) starts at a returned
source verdict. It follows the original root through the scope builder,
resolution and scope extension. For a decoded inferred root with valid
acyclic physical parents it distinguishes all three results. An empty
supply can bind the root, a row first requires input, or the root needs
input but no row requires any root binder. In that last case the gate
reports the whole signature before evaluation. The [admission proof](proofs/Proofs/M4/GateAdmission.lean)
preserves the gate when the program gains its final wrapper.
[With saved row metadata](proofs/Proofs/M4/SourceDelivery.lean), an
admitted native analysis reaches the M2 binding limit before projection.
This part needs no assumption about parent links or decoding.
The [observation proof](proofs/Proofs/M4/RootObservation.lean) follows
Lean's empty-supply test on the wired root. Any earlier rows retain their
state changes, errors and incomplete outcomes.

Collection gives each
output occurrence its own slot, even if the row repeats the same node.
The [four-row example](proofs/Proofs/M4/MovedRow.lean) uses one stored
`true` twice, followed by `x` and `false`. Moving `x` to the front
moves the first input from row 2 to row 0. Changing just the second
`true` to `false` preserves the index but fails the decoding check.

For `Id(a) = a\nId(true)` with right padding, 4,095 and 4,096 UTF-16
units are executable. At 4,097 the same admission precedes a length
limit. A misspelling in a closed body still fails before execution at
all three sizes. The older public limit text “elaboration or execution
outside the single-row fragment” now denotes an unavailable execution
projection on this route.

## Reports, modules and deferred clauses

The code, phase, severity and half-open span of a [notice](katlang/src/frontend.rs)
are separate. The same code can arise in different phases. A bare
`open "here"` followed by LF and `2` first reports
`UnsupportedDoubleQuotedString` at line 1, columns 6–12. With no
downloader the later report is `LoadElaborationUnavailable` at the
same location. Neither path requests the invalid URL. Other recovered
trees can still contribute diagnostics. A cap applies to retained reports
in order, including warnings. Counted errors beyond that prefix still
block admission. See [retention](SYNTAX.md#text-and-limits).
Name rendering counts UTF-16 units. The 512-unit name limit and the
4,096-unit message limit apply separately. For an anonymous block
whose inference fails without a name span, its source unit identifies
the module. The first import supplies the primary position.

The default library and CLI have no downloader. [`prepare`](katlang/src/modules.rs)
accepts a finite table of allowed spellings, canonical keys and responses.
The host supplies the grant and canonicalization decisions, source units,
failures or cancellation. Use `prepare_with_operations` for pre-admitted
operation signatures and a profile. No network request, filesystem access
or user callback occurs in this model. An observed request is a lookup
of an authorized key. A cached unit keeps one declaration per parse.
A cache hit charges the distinct units of its resolved closure, excluding
directives in an unselected clause. A primary diagnostic stays in the root
document. Module origin preserves the canonical URL and any separate
parser coordinates.

A provisional document withholds pass reports. A selection limit is
still an operation error, after the visible prefix. Cancellation adds
no diagnostic. A limit in a pending unit stops at that unit's turn
in the rewrite. The selector follows the [same traversal](katlang-kernel/src/signature/select.rs)
as completion. An output row precedes an assignment right side and
dot arguments precede their receiver on this walk. Stable region numbers
identify clauses. The separate turn number orders completed systems.
A failed unit discards its answers. Later units have no selected result.

Detection can publish an independent error before a selection limit.
A report that depends on a rewrite waits for completion. An earlier
access denial survives a resource stop. If selection stops at a pending
clause before the eager rewrite, [diagnostic recovery](katlang-kernel/src/lib.rs)
prepares earlier units with a separate meter. Its counters start at zero
with the same maxima. This adds bounded work outside the failed meter.
It never retries the failed selection, changes the original stop or sets
the completion bit. A second limit during recovery can prevent the earlier
rewrite reports from being recovered. Cancellation skips this recovery.
A stop during the rewrite itself preserves the ordered prefix already
visited. The [forwarding pass](katlang-kernel/src/rewrite/forward.rs)
indexes ordinary sibling demands with common parameters. The diagnostic
pass expands only the visible names and counts the remaining occurrences
for truncation. A partially processed demand contributes only the part
that was visited. See the [work cases](katlang-kernel/tests/work.rs)
and [ordered reports](katlang/tests/roles.rs).

For a 65,536-byte envelope, a closed declaration reading `typo` followed
by 300 linked definitions and a final zero stops during settlement.
Both observers report only `StaticStructureLimitExceeded`. C# reports
the storage bound of 1,024 slots and Rust the entry bound of 64. The
[comparison](scripts/semantic/ReviewCompare.py) keeps both messages.

A skipped eager load makes the analysis provisional. A pending clause
can coexist with admission. For example, the following program is ready
without a request. Explicitly requiring the second clause reads `m`.
This operation exercises preparation for a selected clause without
dispatching it or evaluating any expression.

```rust
use katlang::modules::{Inputs, Limits, Resource, Response, Status, prepare};

let text = "H(0) = 42\nH(n) = {\nopen 'm'\nn + Missing\n}\nH(0)";
let url: Vec<u16> = "m".encode_utf16().collect();
let unit = Resource {
    canonical: url.clone(),
    aliases: vec![],
    response: Response::Source("public Missing = 42".encode_utf16().collect()),
};
let prepared = prepare(text, Inputs { resources: vec![unit], limits: Limits::standard() }, 100);
assert_eq!(prepared.status(), Status::Admitted);
assert!(prepared.requests().is_empty());
let pending = prepared.pending();
assert_eq!(pending.len(), 1);
let selected = prepared.require(pending[0]).expect("pending clause");
assert_eq!(selected.status(), Status::Admitted);
assert_eq!(selected.requests(), [url]);
assert!(selected.pending().is_empty());
```

The [initial scan](proofs/Proofs/M4/DeferredSites.lean) starts at the
document root. Follow opens, members, rows and expression operands but
stop at the arms of a family. When those operands are present and there
is no call of the directive on any such path, every discovered site lies
in a pending branch. For example, [a root with literal outputs](proofs/Proofs/M4/FamilySites.lean)
and only families as members satisfies this condition if the root and
families have no opens. The arms can contain arbitrary code. Moving a
load to the root output breaks the condition.

For any [returned analysis with loading enabled](proofs/Proofs/M4/PendingOffer.lean)
the proof follows the actual document, graph, resource table and scan.
Under this condition the initial analysis records no requests, sources
or splices and stays definite. Admission requires a root, no blocking
reports, no structural or budget failure, and completed rewriting and
exposure. These conditions suffice even with pending branches. The graph
condition still needs to be established for a given source.

[Materialization](katlang-kernel/src/materialization.rs) resumes from the
saved declarations, bindings and completed signatures. It gives the
selected clause its own report budget. A provisional read and its enclosing
body still belong to one inference operation. For the D2 call check a lift
within that operation can rely on the declaration's written head. A later
operation can use a signature the earlier operation finished. See the
[paired controls](katlang/tests/continuation.rs) for the refusal before a
request, a written call and both sides of that timing distinction.

The selected body must also respect the enclosing requirements recorded
for its family. `DeferredBranchForwardsEnclosingParameter` identifies an
implicit forwarding that would add one. The new body cannot use a
provisional answer to pass that check.

The [joining check](katlang-kernel/src/admission/joining.rs)
also permits a host to submit copies of members from that parse and
checks the submitted version against the declaration that joins it.
An invalid selection has no continuation. A newly required body must
complete its own checks before it is usable. A pending inner clause
remains pending. The [fixed verdict cases](scripts/semantic/DeferredCases.py)
and [selection tests](katlang/tests/materialization.rs) separate preselection,
a deferred decision, cache reuse, a cycle and a changed copy.

## Host graph and first refusal

Handles belong to a single [submission](katlang-kernel/src/host.rs).
A declaration identity can occur more than once. Give a changed written
declaration a new identity. A level handle denotes a particular parent,
including when another level has exactly the same contents. A repeated
handle shares that parent. Zero is the empty rows and patterns handle
in a fresh submission. `Entry` designates an algorithm or an expression.

The adapter checks the encoding and registers host levels. [Preflight](katlang-kernel/src/preflight.rs)
checks the reachable graph for cycles and excessive weighted depth.
Admission checks incoming tokens before clearing runtime activations.
It then checks identified descriptions, conflicting written declarations,
duplicate names and local body and alias invariants. [Declaration
comparison](katlang-kernel/src/admission/declarations.rs) uses the first
occurrence of each identity. A nested block is compared by identity and
wiring. A host level can acquire a token only through registration, so
the public builder cannot supply the private token and activation
combinations exercised by [internal tests](katlang-kernel/src/admission/tests.rs).
[Refusals](katlang/src/host.rs) carry a phase and structured reason.
Admission does not accept an evaluator state or call the evaluator.

Only an alias chain that can continue needs a lexical context for cycle
detection. A [single pass](proofs/Proofs/M4/AliasNames.lean) over the
property arena indexes the names of all declarations that are aliases.
A bare name outside this index can be absent or select an ordinary body.
[Either outcome ends the chain](proofs/Proofs/M4/AliasTransfer.lean).
A dotted path keeps its head because an ordinary receiver can declare
an alias. This affects only the key for reusing a successful check.
The owner walk, the written target and the first cycle site are unchanged.

A declaration hides its own name and a module or host parent starts a
separate path. After a
successful [region pass](proofs/Proofs/M4/RegionExact.lean) each reached
part lists exactly its [external names](proofs/Relations/M4/ExternalHeads.lean).

A shared part uses a [key](proofs/Proofs/M4/RegionKey.lean) made from its
handle and the suffix of the incoming path that starts at the nearest
owner declaring any listed name. With no match the suffix is empty.
When any region depends on a name, the walk memoizes even a part with
only one incoming edge. Its parent can be entered in many contexts.
When every region is empty, only shared parts need an entry.
Adding unrelated owners before that match on either side of a diamond
gives the same key. Completed visits retain it. Two different owners
of the same name can [change an alias from valid to cyclic](proofs/Proofs/M4/RegionPair.lean).
There is at most one temporary index entry per physical property.
The initial scan is a separate linear pass over the existing member
array. The work meter applies to region unions, visits and alias chains.
An unreachable property can add a name to the index. The number of
distinct paths can still grow when a head can reach another alias.
A limit stops validation and gives no language verdict.

[The size check](proofs/Relations/M4/ChargeLimits.lean) applies once
declaration and duplicate checks pass. At that stage a source limit occurs
exactly above 33,554,432 node units or 134,217,728 link units. All other
limits there carry the configured work or storage bound. No language
fault can produce those limits. Proving the bound on the payload leaves
the question of which charge failed first.

[The survey](proofs/Proofs/M4/DeclarationsRun.lean) counts the root
and every outgoing position of each reached handle once. A handle
is shared when this gives it at least two incoming occurrences. When
only expressions and bundles are reachable, [the final check](proofs/Proofs/M4/HostSpace.lean)
agrees in both directions with the [independent charge sequence](proofs/Relations/M4/PlainLedger.lean).
It spends one unit per stack inspection, including the last empty one.
A shared part uses three storage units on insertion. Looking up
an existing key uses no further storage.
The first failed charge wins. The [shared-list example](proofs/Proofs/M4/SharedBill.lean)
reuses one number in two positions, with eleven work charges and
one storage charge. Its controls vary the remaining balances before the
walk. [The submission theorem](proofs/Proofs/M4/DataSubmission.lean)
starts with name, expression, bundle and pattern requests under the
builder size bound. It allows invalid handles. After the handle and
structural checks, admission is equivalent to meeting both source bounds
and fitting the [work and storage counts](proofs/Relations/M4/DataEntry.lean).
For a traversal of `v` distinct parts with `e` outgoing positions and `k`
shared parts, work is `v + 2e + 2` and storage is `3k`. Parent parameter
names are stored metadata. The parent depth walk follows its child
edges without descending into an additional parameter list.
The same criterion applies to [other requests](proofs/Proofs/M4/DataSubmission.lean)
that leave all algorithm bodies unreachable. The graph's full size still
counts at initialization. [The same graph](proofs/Proofs/M4/UnusedConflict.lean)
admits an isolated boolean and rejects a list that reaches two conflicting
bodies. The [public API tests](katlang/tests/host.rs) exercise both entries.
[Host.progress](proofs/Proofs/M4/SubmittedMeter.lean) starts at the caller's
requests under `Room` and `FitsKeys` and proves that submission returns.
Every resource stop uses the declaration order of that packed graph after
the conflict and duplicate checks have passed. [Measured](proofs/Proofs/M4/HostValidation.lean)
follows initialization, region construction and the loop from its first
stack entry. A limit is reported exactly when the returned meter records
that failure. The [eager source theorem](proofs/Proofs/M4/PublicationDecision.lean)
gives the same trace for its appended block under `Prepared`.
With a reachable body, independently deriving the first failed charge
from the graph remains open. The arithmetic relation permits additional
charge histories. The trace alone cannot show that the budget suffices.

The [host statements](proofs/Relations/M4/Obligations.lean) separate the
two input boundaries. [`submission_verdict`](proofs/Proofs/M4/SubmittedVerdict.lean)
starts with caller requests
satisfying `Host.Input.Room` and relates each returned handle to the
recorded contents. `host_verdict` starts with a built submission satisfying
`Host.Compact`. For a well-formed graph within the depth bound the verdict
field needs space for names and either distinct declaration identities or
room for the declaration tapes. The request theorem supplies name space
and derives tape space under `Host.Input.FitsKeys`. On the very same
packed graph, `HostAnswer.written` supplies the table and visit sequence
and the first written conflict or its absence. This field uses the
stored number bits even where the canonical image loses them.
[`Host.BooleanPair.refused`](proofs/Proofs/M4/BooleanConflict.lean)
uses that field through `submission_verdict` from the caller requests.

For a [representable entry](proofs/Relations/M4/HostImage.lean), canonical
agreement concerns the image of the same submitted graph. Program entries
use `checkProgramAdmission`. Only these entries have the
`withAdmittedProgram` result for evaluation and unchanged state on refusal.
Algorithm entries use `checkAlgorithmAdmission` with their label.

A declaration conflict with repeated identities needs two extra premises
for canonical agreement. `HostTree.Plain` requires all occurrences of an
integer in the graph to have the same stored record. `HostTree.Printed`
assumes that printing distinguishes different expressions, parameter lists
and clause patterns. This printer assumption remains unproved. In the
identity 14 example, `1` and `1.0` both project to the integer one, so
`Plain` fails. Their output conflict follows the
[full-record rule](proofs/Relations/M4/Written.lean).

The printer dependency remains an **open M4 blocker** by the owner's
decision of 2026-12-26. The [canonical comparison](../lean/KatLang.lean)
uses `reprStr` for written expression views (15158), clause patterns
(15209) and parameter lists (15382). The layout function is opaque to
the proof. [Executable controls](proofs/Proofs/M4/HostWitness.lean)
call `declarationConflict?` on equal and changed copies. Two bodies
with the same shared identity 14 and respective rows `true` and
`false` must conflict on output. Distinct identities do not conflict.
Changing a single binder or a branch literal tests the other two
comparisons. Passing these finite checks cannot prove the three
injectivity statements in [`HostTree.Printed`](proofs/Relations/M4/HostImage.lean).
The M4 proof of structural differences retains the written records.
Canonical Lean remains unchanged. See E-18.13 and RS-37 in the
[proof ledger](../docs/design/formal-correspondence-ledger.md).

## Bounds

[Syntax limits](SYNTAX.md#text-and-limits) apply before any execution
bound. Composition checks 640 weighted source levels, then 300 before
and after elaboration. Evaluation preflight uses its own weights and
a limit of 300. Shared subgraphs can have different incoming depth.
The traversal memo records the height of a finished subgraph. Revisiting
an active node reports a cycle. The [ordered traversal](proofs/Relations/M4/FirstRefusal.lean)
tracks the active path, earlier visits and nearest source site. It
distinguishes the first excessive depth and its bound from a cycle,
including the first failing row on a repeated bundle visit.

[Structural accounting](katlang-kernel/src/budget.rs) uses a local
envelope of at most 1,073,741,824 accounting bytes. Initial nodes cost
32 units each and initial edges 8 against separate bounds. Put `s` equal
to their combined count. Work is bounded by `1024s + 16384`, reads by
`4096s + 65536`, entries by the smaller of `128s + 4096` and the envelope
divided by 1024, and storage units by the envelope divided by 64. Bounds
saturate at the platform size. The first limit or deterministic cancellation
sticks. These charges do not measure allocator traffic or prescribe the
same numbers as a C# host. A 1,024-byte envelope and the standard envelope
distinguish exhaustion from a semantic refusal on the recursive-signature
witness. A partial table on failure is unavailable for admission or
execution. Host allocation, representable handles, input encoding and
native stack remain separate implementation concerns.

Three activities have separate counters with the same maxima. The
[agreement check](katlang-kernel/src/structure/agreement.rs) tracks
subscription storage separately and propagates exhaustion to the
operation. The [pending-clause check](katlang-kernel/src/exposure/clause.rs)
computes a separate set of paths and marks its answer incomplete if
that work stops. Diagnostic recovery has the limited role described
above. The extra counters start at zero and carry no cancellation
checkpoint of their own. These activities add bounded work outside
the main counter.

## Comparing the stages

Run from the checkout root with an unused output path. The differential
driver builds C# observers under the ignored validation tree. It runs
each Rust observer separately, including the ignored host test.

```powershell
$out = Join-Path ([IO.Path]::GetTempPath()) ("katlang-semantic-" + [guid]::NewGuid())
python -X utf8 -B ./rust/scripts/semantic/Measure.py $out
if ($LASTEXITCODE -ne 0) { throw "Semantic comparison failed" }
```

* [Corpus](scripts/semantic/Corpus.py) authenticates the reference inputs.
  [Inputs](scripts/semantic/Inputs) records the cases, probes, suites,
  front-end decisions and prebuilt graphs. [Reference](scripts/semantic/Reference)
  visits the actual C# passes. The [comparison](scripts/semantic/Compare.py)
  keeps raw errors, later errors, provisional inputs, host limits, skipped
  stages and admitted programs distinct.
* The 80,272 original observations include 11 programs requesting modules
  and 47 selected-body attempts. Seven attempts succeed. The original
  inputs cover no evaluator admission refusal, selected forwarding or
  never-passing-read refusal, or lowered module depth, count or aggregate
  limits. They miss four pass endings recorded as `structure`, `composition`,
  `rewritten-structure` and `selection-limit`. The first 83 [additional cases](scripts/semantic/ReviewInputs.py)
  cover these gaps and five refusals before parsing. Another 63 exercise
  fixed guards, pending order, interrupted diagnostics, long open paths,
  invalid targets and Grace. The [comparison](scripts/semantic/ReviewCompare.py)
  preserves the first 83, 146 and 163 inputs and reference observations as
  byte-identical prefixes. A further 17 inputs check guard relevance,
  the width limit, the timing of group refusal and the 64 KiB settlement
  limit. The comparison writes the
  field inventory, omissions and each selected outcome to `review-coverage.json`.
  Here `eligible` means the evaluator can check admission. The separate
  admission field records the verdict. Requiring a refused body twice
  counts as two attempts on one program.
* Fourteen further [MOD-10 cases](#mod-10-and-grace) bring the total
  to 177. Eight have a timing difference in addition to the earlier
  unmarked case. The original C# observations remain pinned.
* The [system comparison](scripts/semantic/Compare.py) preserves selection
  order on the initial document and on each later selection. Two controls
  remove the read of `Inc` from `K = Inc + 0` and exchange the pending
  systems of `fixed/pending/anchor/2-deferred`. Each must fail on the
  system itself.
* Six new work-limit inputs pair a one-report cap with a cap of 1,000.
  The first cap hides the terminal message behind the truncation marker.
  The uncapped observations differ in the printed work bound. C# counts
  reachable objects and edges. Rust counts graph tables or the entered
  region and its base. The comparison checks each full message against
  the corresponding bound, preserves both values and checks the native
  stop against the read and work maxima. These three payloads differ
  even though the codes, order and other text agree.

  | Operation | C# work bound | Rust work bound |
  | --- | ---: | ---: |
  | Initial program | 1,936,384 | 2,191,360 |
  | Pending clause | 1,973,248 | 2,236,416 |
  | Selected body | 1,940,480 | 2,144,256 |
* [Member corrections](scripts/semantic/MemberCases.py) add 68 independent
  observations of ordinal case equality and invariant spelling distance.
  For a two-letter name only the former applies. On longer names a pair
  such as `ſ` and `S` can compare equal during the distance calculation.
* [Direct submissions](scripts/semantic/AlgorithmEntries.py) reuse 23,729
  of the 24,855 expression graphs. Each has an enclosing block that passed
  C# preflight. Rust checks the body directly while C# checks the wrapper.
  The other 1,084 expressions have no outer block and 42 wrappers failed
  preflight. Those runs stay in the expression inventory. Four separate
  controls add a Boolean algorithm and shared aliases at 1, 8 and 16 levels.
  The 51-body graph at 16 levels has 65,536 paths to a shared holder.
  Its bare targets always end at ordinary declarations. The direct entry
  must admit it, just as C# admits its wrapper. Any resource stop in
  the 23,733 submissions fails the comparison.
* Five separate [host checks](scripts/semantic/Decisions.py) compare the
  full admission result at parent depths 298 and 299 with and without
  parameter names, and a shared holder whose ordinary sibling has 8,000
  list positions. Their records are in `sharing-coverage.json`.
* [Identities](scripts/semantic/Identities.py) checks correspondences in
  both directions, including shared versus split occurrences. [Phases](scripts/semantic/Phases.py)
  keeps diagnostic order and the actual pass boundary separate from the
  point at which a reserved report was filled. [Decisions](scripts/semantic/Decisions.py)
  reports mapped and missing decision observations. Its narrower trace
  omits fields such as the full family and slot-outcome records. Never
  count a skipped level, an unobserved role or a missing field as a match.
* [The lookup audit](scripts/semantic/Lookup.py) checks the selected owner, open
  level, provider and member position using the graph's declaration
  numbers. Both observers query the bound tree, including each joined
  clause. The native tape also retains each operation's result. It
  distinguishes a pending read from a miss, the signature of `load` from
  a recovered runtime binding, and a suppressed fallback from a selected
  one. When a published target differs from the earlier decision, both
  remain in the record. The control swaps only the inner `X` of two
  open levels. Agreement of signatures and exposure cannot hide that swap.
* [Witnesses](scripts/semantic/Witness.py) pin distinctions that a portable
  grade loses. The [raw driver](SYNTAX.md#comparing-the-raw-stage) has
  its own reference versions and inputs. [Execution](README.md#portable-conformance)
  grades a fresh run for every case and probe. A required rejection can
  pass without a value. A successful front end earns no runtime credit.

## Intrinsic misses and the canonical exposure gap

The owner resolved this discrepancy on 2026-12-24. M4 excludes the lexical fallback from exposure when dispatch cannot reach it. Keep the receiver, arguments and stored fallback binding. A declared structural member wins, including a member named `Algorithm`. On an intrinsic miss, both a certain miss and the missing arm of a dynamic choice bypass the fallback. On an extension miss, either kind of miss still charges it.

```katlang
F(string) = {
    public V = 1.string
    0
}
F.V
```

The binding stored on the dot is the parameter `string`. The repaired C# front end and Rust publish `V` as exported with no captured owner and admit this program. Changing both occurrences of `string` to `ext` makes the parameter reachable on the extension path. Then `V` needs `ext` from owner 0, and the final read reports `LocalOnlyProperty`. The comparison ends before evaluation. The same choice applies to `Invoke`, `Arguments` and `Algorithm`, regardless of whether a particular intrinsic would succeed at runtime.

The controlling rules are [Q-17 and E-18](../docs/design/language-rules/ownership-and-lookup.md) at lines 181 and 92. [AstHelpers.cs](../dotnet/src/KatLang/AstHelpers.cs) lines 679–716 distinguishes possible lexical selection from a structural miss. [PropertyDependencyGraph.cs](../dotnet/src/KatLang/PropertyDependencyGraph.cs) consumes that distinction. [LeanAstEncoder.cs](../dotnet/tests/KatLang.Tests/LeanAstEncoder.cs) lines 655–677 keeps the captured fallback.

[Canonical Lean](../lean/KatLang.lean) lines 16699–16703 and 16760–16768 return the combined receiver and fallback requirements on this miss. At lines 17348–17353 the judgment reaches a fixed point with `some [some [("string", some 0)], none]` for the two members' owners, and `neverPassingReads` returns the offending member `V`. The same extra requirement occurs for each other intrinsic above. The ordinary extension control has the expected charge in both models. No canonical definition or shared case changes here.

[Intrinsic.lean](proofs/Proofs/M4/Intrinsic.lean) records all five names both directly and inside a list using the imported judgment. Its guards are executable evidence. The separate theorem `RustM4.intrinsic_miss` checks the extracted miss route and the exposure predicate for every name and both miss kinds against the [M4 rule](proofs/Relations/M4/Intrinsic.lean). It does not show general agreement with canonical Lean. Any use of the exposure round bridge still needs the stated one-step agreement hypothesis, which fails on the differing inputs. [Variants.py](scripts/semantic/Variants.py) generates the minimized controls and [Witness.py](scripts/semantic/Witness.py) checks the selected route, retained binding, owner list and eligibility.

### Branch-only members and failed receivers

The owner extended the same exposure decision on 2026-12-26. A member
defined only in branches stops structural lookup. Its edge and each
subsequent edge above that failed receiver keep their written fallback
bindings. Neither can dispatch to a lexical extension. The receiver
and any written arguments are still visited. A genuine extension miss
still contributes its fallback requirements.

```katlang
G(x) = {
    Fam(1) = {
        Q = 1
        0
    }
    Q = x + 1
    public P = Fam.Q + 0
    0
}
G.P
```

For the second row of the table, rename the inner `Q` to `Hidden` and
write `Fam.Hidden.Q` in `P`. For the last row, keep `Hidden` and use `1.Q`.

| Expression in `P` | Owner requirement on `P` in M4 | C# and Rust `LocalOnlyProperty` sites | Canonical Lean `neverPassingReads` members |
| --- | --- | --- | --- |
| `Fam.Q` | none | `Fam.Q` | `Q`, `P` |
| `Fam.Hidden.Q` | none | `Fam.Hidden` | `Hidden`, `P` |
| `1.Q` | `x` from owner 0 | `G.P` | `P` |

All three programs are refused. The first stops at a branch-only member.
The second stops before the last dot can select anything. In both,
[canonical Lean](../lean/KatLang.lean) lines 16699–16703 and 16760–16768
charge the outer `Q`, which makes `P` depend on `x` and adds the refusal
of `G.P`. The control really can call that `Q`. Q-17 and
[`ChargeFallback`](../dotnet/src/KatLang/PropertyDependencyGraph.cs)
check whether a lexical fallback can be selected at each edge.

The [exposure collector](katlang-kernel/src/exposure/collect.rs) charges
only `Route::Extension`. [The kernel test](katlang-kernel/tests/consumers.rs)
checks the retained name on each dot, including the inner `Hidden`, and the
owner list for `P`. The [three comparison inputs](scripts/semantic/ReviewInputs.py)
use the IDs `review-limit/C6/branch`, `review-limit/C6/chain` and
`review-limit/C6/extension`. [The Lean controls](proofs/Proofs/M4/Intrinsic.lean)
use the imported exposure judgment on explicit trees. The theorem
`Lookup.failed_path` checks both structural routes and the exposure
predicate from the name tables. The [next-step proofs](proofs/Proofs/M4/DotExposure.lean)
`Lookup.exposure_step` and `Lookup.pending_step` follow that decision
inside the two production walks. Given the stored route and the indicated
reads, the receiver and arguments keep their ordinary treatment. The
additional work item for the fallback occurs only on extension dispatch.
The [production tests](katlang/tests/roles/required.rs) check both retained
fallbacks, the refused nodes and the report spans. The correspondence gap
concerns the canonical exposure walk and remains outside these theorems.

## Remaining differences from the C# passes

**Ineffective Grace on a fixed reference.** [Q-16](../docs/design/language-rules/ownership-and-lookup.md#grace)
restricts Grace to an owner's own inferred parameters. A marker on a
property gives `InvalidGraceMarker`. It cannot change which declaration
the name denotes or turn the reference into a calculation. For example,

```katlang
P(x) = x
A = ~P
B = A
C = B + A + 1
0
```

Both implementations report the marker and withhold admission. The
marked C# tree leaves `C` without parameters. The ordinary reference
`A = P` makes `C` infer `x` and supply it to both callees. Rust preserves
those bindings in the recovered tree.

The [Q-16 controls](scripts/semantic/Grace.py) identify 23 such inputs.
They replace the single marker with a space so every identifier keeps its
coordinates. The reference stage freezes the original and additional C#
answers before running Rust. The comparison requires the exact marked
reports, pass positions and refusal. It also checks the signature system
against the plain control, and for the twelve unary cases the rewritten
graph and names as well. Every other shared field must agree. Keep the
original tapes and `grace-differences.jsonl`. Those 23 comparisons rely
on the rule and the controls, and are excluded from raw agreement.

**Two further contrasts outside those controls.** The
[structural tests](katlang-kernel/tests/structural.rs) pin both.

* With `A(x)* = x, x`, the marked `Closed() = A(u).f(3)` has the
  same order as `Closed() = A(u)*.f(3)`. The lowered call reaches `f`
  before `u`. C# reports `u` first for the marked spelling.
* In `R = p`, `R` is a runtime alias. With `Use() = { open R\n0 }` and
  `1, p` at the root, C# reports `UnresolvedOpenTarget`.
  Rust can open the alias's own namespace. Opening `p` directly still
  fails. The later demand for a missing root input remains separate.

**Exposure of a repeated name.** `DuplicateProperty` refuses every program
that declares a name twice at one level. The C# passes still publish
exposure facts for it, from tables keyed by name:

```katlang
F(n) = {
    k = 1 + N
    k = 1 + M
    public t(x) = k
    t(1)
}
F(1), N, M
```

Here C# records that `t` needs `M` and that `F` needs `N`, although `F`
reaches `k` only through `t`. Rust gives every read the last declaration
([collect.rs](katlang-kernel/src/exposure/collect.rs)), so both need `M`.
The reports and the refusal agree. Only the published requirements and
the root row inputs differ.

**Programs on which the C# front end throws.** Rust returns an ordinary
result for each of these. The message is that of the
`InvalidOperationException`.

| Program | C# message | Rust |
| --- | --- | --- |
| `B = ~A.Algorithm\nA = B\nA` | An invocation target must be conclusive after A1 admission. | `InvalidGraceMarker` at `~A` |
| `A* = ~A.Algorithm\nz, A.M.item(1).A(z)` | Q7 has unresolved occurrence ordering without an unresolved input classification. | `InvalidGraceMarker` at `~A`, then `OutputSpreadMarkerOnAlias` |
| `open Lib\nLib = { public q = B.M\n1 }\nB* = q.M\nB.M.item(1, 2).Algorithm.M` | A static query produced a value that is not an information refinement. | Admitted |

The first two contain a loop of references through a name that carries a
Grace marker. The C# passes leave such a loop undecided. Rust decides it
as if the marker were absent, and the marker is an error in any case. When
C# does not throw, its report list or its graph can still differ from the
Rust one on such a loop. Every such program seen is refused by both.

The third program is valid. Without the `*` after `B`, both front ends
admit it, and they record the same requirements as Rust does with the `*`.

### MOD-10 and Grace

Under the owner decision of 2026-12-27, report a closed
body's missing extension before selection when the written facts settle the inferred
signature, receiver structure, structural miss and absence of the
lexical fallback independently of every pending module. Grace on a
single inferred input cannot change that timing. A fixed parameter
list alone says nothing about the members available through a
reference or an extension that an open could supply.

```katlang
H(0) = 42
H(n) = {
Tmp = load('https://katlang.org/fixed-verdicts/a.kat')
A = x
G() = A.foo
n
}
H(0)
```

With loading enabled, `x` belongs to `A` in all three spellings
`x`, `~x` and `x~`. The [written path check](katlang-kernel/src/structure/deferred.rs)
identifies a calculation with its own namespace. It checks the
signature and the module dependence of the scope chain. The
[detector](katlang-kernel/src/reports/detection.rs) also needs a
certain extension route, a missing binding, fixed opens and a settled
occurrence. It reports one `UndeclaredIdentifier` on `foo` at line 5,
columns 9–12, during detection. The error blocks admission without a
request. [Materialization tests](katlang/tests/materialization.rs)
also exercise an open that can supply `x` or `foo`, a receiver reached
through a load, a captured input, a structural hit, an existing
extension and the provisional miss in `Box.R + R`. The latter reports
only `Box` initially. Bare forwarding has its own check.

**C# difference and follow-up.** At the repaired reference,
[WrittenProvider](../dotnet/src/KatLang/FixedVerdicts.cs#L599)
follows the unmarked name as a possible transparent reference. C#
admits the document and reports the same error only on selection.
Both marked forms already report it before selection. The
[supplementary comparison](scripts/semantic/ReviewCompare.py)
requires precisely this difference for
`review-limit/again/A3/plain/detect`. It retains the original
observations and both selection attempts. The postfix control
preserves even the column of `x`, so the entire recovered graph and
all other shared fields must agree. Count this as a timing
discrepancy, separate from the 23 Q-16 controls.

Align C# by consulting the fixed, own inferred binding when proving
receiver structure in the closed-body check. Extend
[FixedVerdictTests](../dotnet/tests/KatLang.Tests/FixedVerdictTests.cs)
with the three spellings, selection and fetch assertions, and the
module-dependent controls above. Clarify the interaction of
[MOD-10](../docs/constitution/constitution.md#law-mod-10) lines
4543–4545 and 4553 in the constitutional records and the
[source-loading rules](../docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules).
Only a miss that still needs implicit-argument resolution waits on
that ground. Other permitted reasons to wait remain in force. These
C# and constitutional edits are outside M4. Canonical Lean has no
deferred module form.

The [module tests](katlang-kernel/tests/modules.rs) inspect the owning
body, dot, fallback, span, report capacity and publication gate. The
[open report-history obligation](proofs/Relations/M4/Completion.lean)
requires [`ClosedTiming`](proofs/Relations/M4/RequiredViews.lean) for
both markers, the bare input and `A = Tmp` at every capacity on the
loading-enabled entry. The receiver theorem below covers only part of
that obligation.

**Which owner can bind the name.** The 2026-12-28 decision applies
the same absence check to bare names and extension fallbacks. Before
consulting opens, look for an enclosing list that could still gain
the name. The [lookup check](katlang-kernel/src/structure/deferred.rs)
uses the [chain flags](katlang-kernel/src/scope/deferred.rs), the
open levels actually consulted and detection's index of names read
in each inferring body's own rows. A change to an unrelated name in
that list cannot supply the missing name. Two fixed providers exclude
promotion at their own level and every level inside it. A more distant
owner can still shadow both providers. For example, in the
[two-provider regression](katlang/tests/materialization.rs), an open
in the enclosing clause cannot affect the two providers of `X` in
`C` and the clause's own parameters are written. Report the ambiguity
immediately even if that open could also provide `X`. A written parameter list and a clause pattern
are closed. A reserved `load` cannot be acquired as a parameter.

```katlang
open P
P = { public k = { public foo = 1
0 }
0 }
H(0) = 42
H(n) = {
A = x
Outer = {
Y = { open 'https://katlang.org/fixed-verdicts/a.kat'
public X = k
0 }
G() = foo
G() + Y.X.foo
}
n
}
H(0)
```

With loading enabled, the reader `G` does not consult the open in
`Y`. The later expression `Y.X.foo` does depend on it. If the module
provides `public k = 5`, that expression needs a fallback and `Outer`
acquires the parameter `foo`. Selection succeeds. If the module
provides only `public Other = 5`, the outer provider wins, the
expression selects its member and selection reports the missing name
in `G`. Neither case requires an initial request. The same timing
holds for `G() = A.foo` with `A = x`, `A = ~x` or `A = x~`. A genuinely
absent name still blocks entry beside an unrelated load.

**Other fixed dot errors.** On a certain extension route a settled
receiver is also sufficient to check a fixed ambiguity or reserved
directive during detection. For example, in the first loading clause
above let `P` and `Q` each export `foo`. Replacing the body of `G`
with `{ open P, Q` followed on the next line by `A.foo }` gives
`AmbiguousOpen`. With `G() = A.load` the error is `UnboundLoadReference`.
Both block selection for all three spellings of the inferred input.
An uncertain open through the deciding level can still delay the
ambiguity. With `A = Tmp` the structure depends on the loaded body
and both checks wait.

**Separate alignment work.** C# [checks the consulted opens](../dotnet/src/KatLang/FixedVerdicts.cs#L369)
for unbound names. It should also use the existing
[absence check](../dotnet/src/KatLang/FixedVerdicts.cs#L331) for a
potential earlier owner. In the example it currently rejects bare
`foo` and both marked dot cases before selection for either module.
It also delays the two fixed lexical errors on unmarked `A = x`.
The supplementary cases preserve these eight additional differences.
The comparison checks the original initial graph and the selected
observations of the unmarked dot control. For bare `foo` it removes
the dot and receiver, renumbers expression positions and keeps the
same owner. For prefix Grace it moves the two sites of `x` by one
column. The selected failure retains the original diagnostic.
A control that changes the binding, retry, site or timing must fail.

Extend the C# tests with both module answers, fixed and changeable
receivers and earlier-owner shadowing. Update MOD-10 lines 4539–4545
and 4552–4553 to require absence on the entire owner walk before an
undeclared verdict, and to cover fixed ambiguity and reserved names
on a certain miss. Keep deferral for the listed uncertainties. These
changes to C# and the constitutional records are separate work.

The [lookup proof](proofs/Proofs/M4/FixedMiss.lean) checks both gates
on the extracted scope walk given its level facts. The strengthened
report-history goal requires the initial outcomes and both selected
outcomes on submitted text. Proving the inference and module facts
and composing those outcomes through the entire front end remains open.

## Proof boundary

Read the [obligations](proofs/Relations/M4/Obligations.lean) with their
[public witnesses](proofs/Proofs/M4/Entry.lean), the [M3 name map](proofs/M3-claims.tsv)
and the [ledger](../docs/design/formal-correspondence-ledger.md#rust-elaboration-and-admission).
The conclusions refer to the [mechanical translation](proofs/Generated/KatlangKernel.lean).
A successful outer Aeneas result (`.ok`) can contain a language error.
An equation with that result as a premise does not establish progress.

| Decision | Named entry points under `RustM4` | What the reader must still check at the caller |
| --- | --- | --- |
| Source and scope | `sourced`, `source_guards`, `outer_lookup`, `eager_lookup`, `provider_order`, `row_ownership` | Lowering shape, separate use of clause and ordinary body slots, graph addresses, spelling correspondence, prelude, provider paths and context of shared bodies. `CoreView.view_one` proves uniqueness of a decoded view. [Braced clauses](proofs/Proofs/M4/ClauseWrapper.lean) can keep an unused wrapper after the parser transfers its contents. The eager scope theorem excludes pending bodies. |
| Signature and rewrite | `signature_reads`, `link_domain`, `complete_guards`, `selection_rule`, `grounded_selection`, `lifting_plans`, `Applied.join` | Correct installed heads, role paths, component partition, guarded reads, decoding, partial-assignment soundness and the defined reference comparison. The reference is the front-end signature kernel. Its completion fuel is separate from the Rust meter. |
| Exposure | `physical_owners`, `exposure_setup`, `exposure_rounds`, `intrinsic_miss`, `Lookup.failed_path`, `access_reports`, `Access.source_gate`, `Access.source_rows` | Correspondence with the imported judgment needs the meaning of collected edges and seeds, valid acyclic physical parents, a matching decoded body and one-step agreement where applicable. See the [intrinsic](#intrinsic-misses-and-the-canonical-exposure-gap) and [failed-path](#branch-only-members-and-failed-receivers) exceptions. |
| Root inputs | [`Rows.saved`](proofs/Proofs/M4/ActualRows.lean), [`Access.reached_rows`](proofs/Proofs/M4/ReachedRows.lean), `Access.root_inputs`, `Access.gate_from_passes` | From a returned source verdict and a saved table, the first occupied position and the length of the actual output require no decoding or forest. Reading the stored signature recovers its binder order. Given valid acyclic physical parents, the network determines each required list for the inferred root. Relating that network to arbitrary rewritten expressions remains open. |
| Fixed miss | [`FixedMiss.question`, `own_input`, `other_head`, `Opens.run`, `lookup`, `Receiver.miss`](proofs/Proofs/M4/FixedMiss.lean) | The [direct receiver criterion](proofs/Relations/M4/FixedMiss.lean) starts at graph, scope and detection records. It covers missing and ambiguous names on the owner walk and a pending receiver whose one row reads its own inferred input. An extension selecting the reserved directive is checked by member identity. [Candidate indexing](proofs/Proofs/M4/PromotionIndex.lean) proves the exact owner and name entries added by scanning an occurrence list, given valid nodes, index invariants and room. [The last inspection pass](proofs/Proofs/M4/FixedLists.lean) computes the chain flags for valid slots in parent-before-child order, after marking module dependencies. Construction of the order, marks and detection records, settlement of repeated uses and the complete report sequence remain open. |
| Clause selection | [`Clauses.requests`, `plain`, `paired`, `invalid`, `refused_host`, `unchanged`](proofs/Proofs/M4/ClauseRequest.lean) | The actual request is the first deferred item of the requested arm, after checking admission and the handle. An invalid request yields no body. A returned selection without admission preserves an admitted host's submission. These results leave the construction and admission of a loaded body open. |
| Source admission | [`SourceAdmission.check_root`](proofs/Proofs/M4/SourceAdmission.lean), [`SourceAdmission.published`](proofs/Proofs/M4/PublicationDecision.lean) | For any returned analysis, the decision to enter admission and the absence of execution on refusal follow from the configured consumer. The first-violation theorem requires `Prepared` on the graph before admission. This includes bounds for the root wrapper, the storage tables and declaration keys, no host levels and no pending bodies. Establishing these facts from arbitrary source and checking bodies on selection remain open. |
| Host and structure | `submission_verdict`, `Host.progress`, `host_literal`, `host_verdict`, `registered_levels`, `host_bounds`, `parent_order`, `host_preflight`, `incoming_tokens`, `structural_budget`, `structural_children`, `Host.AliasPair.submitted_verdict` | See [Host graph and first refusal](#host-graph-and-first-refusal) for the builder bounds, separate program and algorithm judgments, and the `Plain` and `Printed` premises. The host route does not cover materializing a body during a run. |
| Representations and refusals | `literal_records`, `stored_representations`, `admission_errors` | Stored records distinguish scale, signed zero, special values and payloads. An integer projection cannot justify written-number identity. Error translation takes an already selected violation. |
| Handoff | `admitted_execution`, `RustM3.Projection.classification`, `RustM3.result_from_graph`, `RustM3.integrated_observation`, `Sheet.source_worksheet`, `Sheet.run_diagnosed`, `Access.run_cutoff`, `Access.beyond` | The forward proof still requires the returned native analysis and, for execution, admission, the lowering budget and the [frame](proofs/Relations/M4/SheetFrame.lean) connecting lowered and published positions. Progress at the cutoff uses the inferred kind of the root after admission. The classification of returned deliveries covers every root kind. |

[The forward proof](proofs/Proofs/M4/SourceWorksheet.lean) follows M3’s
parsed worksheet through the declaration, body and argument positions
that lowering assigns. [The binder search](proofs/Proofs/M4/SheetIndex.lean)
compares interned names at the same positions where M2 compares source
text. Lowering proves that two handles agree exactly when the names do.
Both handles come from its initial dictionary, so names added later
cannot change the selected parameter. [Scope construction](proofs/Proofs/M4/SourceReady.lean) establishes
the capture index invariant. For a graph satisfying the frame, the public
run produces the original M2 result, state and demand trace. The two
historical diagnostic families require no graph hypothesis. A returned
analysis with either diagnosis reaches neither admission nor execution.

### What survived the M3 change

The guarantee M3 proved about `run` on every input remains **open** on M4’s
production route. [`RunCoverage`](proofs/Relations/TotalExecution.lean)
now has two parts. Every source has a result in the
[`Projected` relation](proofs/Relations/Observation.lean). If the actual
`run` returns a delivery, that delivery has a
[`Projection.Case`](proofs/Relations/Reports.lean), including the case
where syntax succeeds and a later check refuses the program. The second
part assumes a return. It cannot supply one. Likewise,
[`Examples.Covered`](proofs/Proofs/Examples.lean) and
[`Application.Rejected`](proofs/Proofs/Theorems.lean) use the projection
for their witnesses. The 15 example theorems and three arity refusal theorems
therefore leave production execution open. [`integrated_observation`](proofs/Proofs/M4/Handoff.lean)
requires both a returned delivery and a successful report from it.

The [M3 comparison](scripts/ClaimSurface.py) reads theorem types and
the local declarations those types use, transitively. A row is eligible
for `replayed` only if both digests agree. The map uses `transport` for
a proof over an updated definition, including a change to generated
helper names, and `replaced` for the split guarantees on delivery.
Read the basis of each row for its premises. Neither status certifies
equivalence of the two evaluators. The older [M1 and M2 map](proofs/M2-claims.tsv)
records the earlier transition.

[The completion checks](proofs/Relations/M4/Completion.lean) start at
submitted inputs. They require a production result, fragment agreement,
source progress, parser storage, owner and provider queries, recorded
signature reads, plans, physical access layout, report counts, admission
and a host decision bound. The [source witnesses](proofs/Relations/M4/RequiredViews.lean)
include a public provider, a lifted call and the exact three dot paths
above. The access goal also requires the canonical classification and
refusal for `G(x) = { public P = x + 1\n0 }\nG.P`. For `1\nx\n0` it
requires the first input at the second row on the decoded program.
The report goal requires both errors on `open "here"\n2` at every
capacity, even when truncation hides one or both. These witnesses do
not establish completeness of all reads, classifications or reports. The [printer correspondence](proofs/Relations/M4/HostImage.lean)
is a separate requirement. The default verification command checks for
a compiled witness to each proposition. The [development option](README.md#read-only-verification)
permits inspection of a partial build. Passing an individual stage
theorem or a finite comparison never discharges these requirements.

[The proposition check](scripts/GoalSurface.py) discovers the eleven
requirements, 33 observations and `SavedRows` from the compiled relations.
It compares each declaration and the complete set of local definitions
it reaches with [the pinned table](proofs/M4-surfaces.tsv). A fresh run
also weakens `SourceVerdict` to `True` in a temporary copy and supplies
a proof by `trivial`. Another copy removes the required site from a
report. The first must change the declaration digest. The second must
change the dependency digest of `ReportHistory`. A third copy exchanges
the modules installed at two sites. Only the dependency digest of
`SourceLookup` may change. The [required theorem inventory](proofs/M4-theorems.tsv)
also pins each statement and its local dependencies. Adding a false
premise to `FixedMiss.Receiver.miss` must change its direct digest.
Review still has to establish the adequacy of the statements.

The configured source goals quantify over [caller tables](proofs/Relations/M4/CallerTables.lean)
that could coexist in one address space. A slice of `Usize.max` operations
cannot do so. Even one body per operation would fill the arena before
adding the builtins. Count at least 16 bytes per operation, parameter,
resource and alias on the 64-bit target and two per owned UTF-16 unit,
including failure text. The check omits capacities, unused allocation
and the possibly borrowed root. It does not depend on a kernel outcome.
[`CallerTables.room`](proofs/Proofs/M4/CallerTables.lean) proves arithmetic
headroom for the input counts. The actual installation and intermediate
storage proofs remain open.

`ProductionCoverage` requires the padded identity program to reach
admission at all three boundary lengths. It must return one true value
at 4,095 and 4,096 units and the execution length refusal at 4,097.
This remains an obligation. In addition to a minimum size guarantee,
`HostDecisionBound` requires a decision for every graph satisfying
the [context and alias path bounds](proofs/Relations/M4/ContextCost.lean).
The bounds count visits by part and relevant context, plus alias paths,
member steps and parent chains. Their sufficiency for the actual walk
remains open. So does admission on joining and selecting bodies.

[SourceLookup](proofs/Relations/M4/Completion.lean) requires each imported
document to correspond to its text and the installed graph, including
an acyclic order and canonical reuse. The two-module example requires
the exports at the right holders in either table order. The
[splice theorem](proofs/Proofs/M4/SpliceSite.lean) handles one replacement
at an already valid site. Deriving all those sites, the full loading
history and the provider summaries from the submitted text remains open.

The semantic comparison, numeric and identity controls, child-process
stack checks and fault injections can falsify these contracts. They
cannot discharge a universal premise. The finite module and operation
tables are inputs. Host authorization and canonicalization, conversion
from Rust strings, diagnostic and terminal rendering, process I/O,
native allocation and stack, and compilation to the native target are
outside the extracted reasoning. The replay trusts the recorded Rust
toolchains, Charon, Aeneas and its standard-library models, the imported
definitions and Lean's kernel. See [tool pins and replay](README.md#reference-and-tools).
The CLI and test-only C# and Python observers are outside that kernel.
