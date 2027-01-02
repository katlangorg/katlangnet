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
   [Parser storage](proofs/Proofs/M4/ParserLedger.lean) reduces the initial
   budget to one sum, the shifted list addresses, literal indices, source
   extents and member obligations. All numeric records on a bounded input
   are representable, including the records of discarded syntax.
   [The parser trace](proofs/Proofs/M4/ParserTrace.lean) identifies the
   actual arena after the stack finishes or stops early. The completed
   stack gives a bound on table lengths.
   [The parser record proof](proofs/Proofs/M4/ParserRecords.lean) covers
   every returned parse, every profile and every diagnostic cap. It follows
   the actual [stack steps](proofs/Proofs/M4/ParserSteps.lean) through
   [expressions](proofs/Proofs/M4/ExpressionParser.lean),
   [patterns](proofs/Proofs/M4/PatternParser.lean) and
   [declarations](proofs/Proofs/M4/BodyParser.lean). Number indices,
   identifier and content spans in expressions and patterns, and the
   offsets shifted by one in these records and scopes are valid even
   for discarded entries.
   [Assignment target storage](proofs/Proofs/M4/AssignmentTargets.lean)
   covers the same domain. Each assignment names a distinct list of
   binders. A repeated spelling within a list is allowed by this storage
   invariant. An unfinished assignment reserves its list on the active
   stack until the declaration takes it. Pattern writers have separate
   destinations, including during recovery.
   [ShellRecords](proofs/Proofs/M4/ShellRecords.lean) proves that each
   assignment has a distinct, nonzero holder in the body table. No
   holder contains an assignment. The root, properties, expression
   blocks and all clause arms use other bodies. This discharges the
   assignment member check and the address check on other members.
   [FamilyRecords](proofs/Proofs/M4/FamilyRecords.lean) settles the
   remaining member checks, including the one-slot offset for clause
   parameters. Each pending scope owns the indices in its table order.
   Publication transfers each index once. Every declared group has a
   first arm and an ordinary group has exactly one. Pending groups may
   remain unfinished when parsing stops.
   The [cost proof](proofs/Proofs/M4/AssignmentCost.lean) bounds lowering
   by the table count plus thirteen units per raw pattern and four per
   declaration. [BlockReached](proofs/Proofs/M4/BlockReached.lean)
   proves all property and clause body addresses are distinct on every
   parser return. The active stack holds each pending destination.
   A callback can reuse the block of a sole row only once. Parentheses
   can copy a block, and recovery can strip spreads and return their
   operand. Both preserve this accounting. The argument works even
   when a stopped reader leaves an unfinished stack.
   [BlockBudget](proofs/Proofs/M4/BlockBudget.lean) proves that no two
   lowering edits overlap and the declaration count is at most the
   body count. Clean parses also require separation from ordinary
   uses. A block
   wrapper left in the arena does not by itself establish an ordinary
   use. The use check is independent of the region offset.
   [JournalDispatch](proofs/Proofs/M4/JournalDispatch.lean) proves that
   every parser action preserves the two cursor bounds, accumulated
   errors and terminal stops. [JournalTrace](proofs/Proofs/M4/JournalTrace.lean)
   relates the published table and reader to one actual terminal state.
   On a clean parse all earlier readers were clean, even at diagnostic
   limit zero. [UseFree](proofs/Proofs/M4/UseFree.lean) recovers the
   ordinary-use condition from the stronger table and stack conditions
   in [UseSpace](proofs/Proofs/M4/UseSpace.lean).
   [UseTrace](proofs/Proofs/M4/UseTrace.lean) connects the live stack
   prefix to the result register. A direct block stays available for
   adoption until an operand or row takes it for ordinary use. Pending
   declarations reserve their destinations until publication.
   [UseDispatch](proofs/Proofs/M4/UseDispatch.lean),
   [UseNested](proofs/Proofs/M4/UseNested.lean) and
   [UseExpressions](proofs/Proofs/M4/UseExpressions.lean) prove
   preservation across the three action families. Consequently
   [Uses.separate](proofs/Proofs/M4/UseBudget.lean) holds at every
   region offset on every clean return within the source bound.
   [Meter.parser_storage](proofs/Proofs/M4/MeterStorage.lean) proves
   the complete storage obligation for every input, diagnostic capacity
   and reader profile. The [cost](proofs/Proofs/M4/MeterCost.lean)
   covers the raw tables, the total pattern widths and four extra
   slots per body. A suspended open list reserves up to 256 additional
   nodes per item, the parser's maximum receiver chain. The
   [stack proof](proofs/Proofs/M4/MeterCredit.lean) counts only active
   frames. An item without a separator can borrow 288 units only at
   the front of the stack, where its producer must consume input,
   transfer that credit or stop. The [clock](proofs/Proofs/M4/MeterClock.lean)
   counts significant tokens and charges recovery only against
   [skipped tokens](proofs/Proofs/M4/MeterGaps.lean). These disjoint
   counts fit in the source length. [Every reached state](proofs/Proofs/M4/MeterRoute.lean)
   costs at most 380 times that clock plus 296. The
   [resulting bound](proofs/Proofs/M4/MeterDocument.lean) is 796,918,056
   even with errors or a stop. Oversize input takes the tokenless
   refusal before allocating a root and contributes zero.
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
   [Support search](katlang-kernel/src/signature/select.rs) retains the
   full guard limit and diagnostic links. A guard for a settled read
   that cannot contribute a binding can be omitted. For the other
   guards, build the components with every local edge available.
   Start at the equations that determine a relevant guard, the cycles
   and the readers of unresolved external answers. Include their
   dependencies. Only guards used inside that set require a choice.
   Outside it, the acyclic readers can change the patterns published
   without changing the support decision. Replay those readers with
   the chosen classifications before publishing the answers in order.
   A pending guard inside the search still requires a split.
   [Independent groups](katlang-kernel/src/signature/regions.rs)
   that share only settled dependencies can combine their answers
   when every blocked reader is acyclic, has no guards and introduces
   no link. Such readers extend each consistent choice uniquely.
   An undetermined group can have one grounded answer or none.
   That distinction matters when combining refusals.
   The [bounded examples](proofs/Relations/M4/RequiredViews.lean)
   exercise 1 to 40 irrelevant guards and 1 to 30 independent groups in
   both declaration orders. A general proof of the search and its cost
   on systems constructed from source is still open.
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
Adding unrelated owners before that match on either side of a diamond
gives the same key. When any region depends on a name, the walk also
memoizes parts with one incoming edge. A shared ancestor can send
many contexts down that edge. Its key uses the same suffix rule.
A [precomputed bit](proofs/Proofs/M4/RegionScreen.lean) per free-name
list identifies lists for which no submitted property can answer any
name. That guarantees an empty suffix even for a long dotted path
below many unrelated owners. The list still records each head.
When every region is empty, only shared parts need an entry.
For each parent, the [union](katlang-kernel/src/admission/regions.rs)
includes a stored child list on its first appearance. A repeat of the
same slot contributes no new names, including when other slots intervene.
The [host tests](katlang/tests/host.rs) exercise 120 dotted heads under
290 levels with one or two links per level, a body with 11,300 heads
shared by 11,300 declarations, and siblings with different free names
below a shared ancestor. Both host entries are covered. When a name
is declared somewhere, repeated suffix searches can still be expensive.
The [bound for these families](proofs/Relations/M4/DottedRequests.lean)
and the general decision bound remain open. Two different owners
of the same name can [change an alias from valid to cyclic](proofs/Proofs/M4/RegionPair.lean).
Each of two temporary name indexes has at most one entry per physical
property. One collects alias names. The other checks the stored lists
against all declarations, including host parents. Each scan encounters
each member once. The second also scans the stored names once.
The work meter applies to region unions, visits and alias chains.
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

For declaration conflicts the [structural proof](proofs/Proofs/M4/TreeCompared.lean)
uses three results from the pinned canonical package at `c7bf4f8a`.
[WrittenTargetView.agree_iff](../lean/KatLangArityLaws/WrittenTargetView.lean)
characterizes expression comparison by the written target view. A nested
block contributes its identity. The separate wiring check still applies.
[WrittenDeclarationLaws](../lean/KatLangArityLaws/WrittenDeclarationLaws.lean)
gives `parameterPatternListsAgree_iff` and `clausePatternsAgree_iff` for
the ordered parameter list and clause head. `HostTree.structural_agreement`
proves all three equivalences without hypotheses. The host verdicts use
these laws directly. Rendering diagnostic labels needs no injectivity.

On a declaration refusal the [canonical guarantee](proofs/Relations/M4/Obligations.lean)
retains `HostTree.Distinct g e ∨ HostTree.Plain g`. For repeated identities
`Plain` requires one stored record per represented integer across numeric
expressions and clause patterns. In the identity 14 example, `1` and `1.0`
both project to the integer one, so `Plain` fails. Their output conflict
follows the [full-record rule](proofs/Relations/M4/Written.lean).
The [boolean conflict and equality controls](proofs/Proofs/M4/HostWitness.lean)
exercise the canonical comparisons. See E-18.13 and RS-37 in the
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
saturate at the platform size. Source elaboration also bounds work by the
platform maximum divided by 16. Host admission retains the full allowance.
The first limit or deterministic cancellation sticks. These charges do
not measure allocator traffic or prescribe the same numbers as a C# host. A 1,024-byte envelope and the standard envelope
distinguish exhaustion from a semantic refusal on the recursive-signature
witness. A partial table on failure is unavailable for admission or
execution. Host allocation, representable handles, input encoding and
native stack remain separate implementation concerns.

Source analysis checks the retained graph before the passes. Selection
returns a cached refusal immediately. Otherwise it checks the graph before
starting an attempt and again after successful loading, before compilation.
The original cell count and the number of member records must each fit
in one quarter of the effective envelope. A failed selection can renew many members that share a single
module body. The next selection of an oversized graph keeps the waiting
clause, makes no request and publishes nothing. See the [address bounds
and retry witness](proofs/M4-source-addresses.md).

[Entry](proofs/Proofs/M4/Route.lean) retains the original root even
when a failure withholds it from the scope builder. The [selection
proof](proofs/Proofs/M4/SourceClauseTail.lean) handles an oversized
graph before the copy and load steps. When a copy fits, the
[loader capacity proof](proofs/Proofs/M4/SourceGraphRoom.lean)
also needs the spelling index, identity and size bounds. A request
that fails after interning a name still spends its reserved space.

Rewriting charges each newly created expression and row container once
per occurrence. The [last storage request](proofs/Proofs/M4/SourceOccurrencePrice.lean)
counts the net increase in both tables given address space. Reuse
leaves this counter unchanged. An earlier stop survives a later
storage failure. The [arithmetic](proofs/Proofs/M4/SourceRewriteCharge.lean)
covers partial as well as complete construction given the bounds
on expanded patterns and the costs of earlier steps.

Outside occurrences, [publication](proofs/Proofs/M4/SourcePublishPrice.lean)
maps the open targets and the output in turn. Each changed bundle
adds one row. Even when the original rows coincide, each unchanged
bundle reuses its own input address. Two free slots suffice for valid
inputs. [Each new row](proofs/Proofs/M4/SourcePublishIndex.lean) still
indexes the same node table. A holder can be visited again. The
[three loops](proofs/Proofs/M4/SourceHolderPrice.lean) agree on the
graph and the number of additions for a given input. They skip rows
of the owner and adjacent repetitions of one holder.

For [one level](proofs/Proofs/M4/SourceLevelPrice.lean), reserve two
rows for the owner and two for each turn to a holder. The number of
turns is at most the number of declarations, and at most the number
of written rows. The reserve still covers publication if the final
occurrence stops the meter. This result uses the bounds on the last
construction and the written rows, and requires valid addresses
after that construction.

The [actual visit order](proofs/Proofs/M4/Reverse.lean) is a prefix
of the reversed row order. A failure during installation skips every
visit. A failure in a visit stops the loop before the next one.
In either case [the body](proofs/Proofs/M4/SourceBodyPrefix.lean)
still publishes its holders and owner. Under the per-visit growth
bound, [paid visits](proofs/Proofs/M4/SourcePrefixPrice.lean) leave
room for all unused storage. One final visit can grow the graph
before its last charge fails.

The [publication count](proofs/Proofs/M4/SourcePublicationBound.lean)
also follows every returned call, including reuse of an unchanged
row. The [body budget](proofs/Proofs/M4/SourceBodyReserve.lean)
reserves two rows per holder and owner. Under the initial size,
site and construction bounds, the [whole rewrite](proofs/Proofs/M4/SourceRewriteSpace.lean)
keeps the node and row total within both word sizes. The conversion
of a body to an alias adds no record to either table. Installation,
publication and alias conversion preserve the pattern table.

Exposure charges before storing edges, pending work, open targets,
holders and owners.

Four activities have separate counters with the same maxima. The
[agreement check](katlang-kernel/src/structure/agreement.rs) tracks
subscription storage separately and propagates exhaustion to the
operation. The [pending-clause check](katlang-kernel/src/exposure/clause.rs)
computes a separate set of paths. Exhaustion marks its answer incomplete
and stops the operation before it can admit the source. The two
[diagnostic evidence tables](katlang-kernel/src/structure/gain.rs) share
one meter. An interrupted search cannot justify a diagnostic. Completed
reports remain in order. Diagnostic recovery preserves the original
failure. An unconfirmed equation, including one discovered in recovery,
reports its equation number and reaches the public boundary as an
invariant failure. The extra counters start at zero and carry no cancellation
checkpoint of their own. These activities add bounded work outside
the main counter.

## Comparing the stages

[Evidence.py](scripts/syntax/Evidence.py) takes the original M4
manifest with `--m4-start`. It checks the merge `90b7a0c9` and its mainline
parent `4438a02e`. For a later checkpoint or merge, also supply
`--m4-checkpoint` with its full commit ID. The seven checkpoints from
`cf5b4de8` through `33bfe1ec` each require the preceding commit as
their sole parent. Each step may change only files under `rust/` and
the proof ledger. The merge `1ff70e4b` must have parents `33bfe1ec`
and `b9e8299c`. Its complete change from the first parent must match
the mainline change from `4438a02e` to `b9e8299c`, including paths,
modes and blob IDs. The separate owner edit to the command instructions at
`2270c658` is pinned by its parent, tree and only changed path. The
second mainline merge `1b5c8b41` must have parents `e420f8a5` and
`8cc686ac`. Its change from the first parent must match the mainline
change from `b9e8299c` to `8cc686ac`, with two exceptions. Main ignores
`rust/`, so its `.gitignore` rule stays out. Both sides changed
`AGENTS.md`, so the merge has one pinned version of its own. Every old
hash still comes from the original M4 manifest.

Run from the checkout root with an unused output path. The differential
driver materializes the repaired C# revision `3db93d45` in that directory.
It runs each Rust observer separately, including the ignored host test.
The second command compares the merged C# revision `b9e8299c` on the same
80,272 source and 177 review inputs. It also measures the 14 new cases
and nine probes separately. It checks the merged compiler and corpus
before and after observation and allows none of the historical Grace or
MOD-10 differences. The original source, host and control tapes stay intact.
The checkout now holds the C# sources of `8cc686ac`, so `Merged.py`,
`SuiteDelta.py` and `Current.py` without `--historical` refuse it. They
still have to be updated and run for that revision. Their recorded
results belong to `b9e8299c`.
The third command checks [owner-sensitive ambiguity](#when-an-enclosing-owner-can-resolve-an-ambiguity)
separately at `288a6dd1`. Its fresh archive includes that revision's
Constitution and compiler. The fourth command measures additional C#
suite programs and replays the same 32 owner cases across four revisions.
It reads the older dictionary from the Git object at `c7bf4f8a` and builds
that compiler in its own archive. The fifth command runs the focused
MOD-10 comparison on the merged compiler. To reproduce the earlier
comparison, run `Current.py --historical` with a separate unused output
path. It builds `4438a02e` in an isolated archive. Keep every output
directory. The commands need the named Git objects.

```powershell
$out = Join-Path ([IO.Path]::GetTempPath()) ("katlang-semantic-" + [guid]::NewGuid())
python -X utf8 -B ./rust/scripts/semantic/Measure.py $out
if ($LASTEXITCODE -ne 0) { throw "Semantic comparison failed" }
python -X utf8 -B ./rust/scripts/semantic/Merged.py $out
if ($LASTEXITCODE -ne 0) { throw "Merged comparison failed" }
python -X utf8 -B ./rust/scripts/semantic/Mod10.py "$out-mod10"
if ($LASTEXITCODE -ne 0) { throw "MOD-10 comparison failed" }
python -X utf8 -B ./rust/scripts/semantic/SuiteDelta.py $out "$out-mod10"
if ($LASTEXITCODE -ne 0) { throw "Additional comparisons failed" }
python -X utf8 -B ./rust/scripts/semantic/Current.py "$out-current"
if ($LASTEXITCODE -ne 0) { throw "Mainline MOD-10 comparison failed" }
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

## Intrinsic misses and canonical exposure

The owner resolved this discrepancy on 2026-12-24. M4 excludes the lexical fallback from exposure when dispatch cannot reach it. Keep the receiver, arguments and stored fallback binding. A declared structural member wins, including a member named `Algorithm`. On an intrinsic miss, both a certain miss and the missing arm of a dynamic choice bypass the fallback. On an extension miss, either kind of miss still charges it.

```katlang
F(string) = {
    public V = 1.string
    0
}
F.V
```

The binding stored on the dot is the parameter `string`. The repaired C# front end and Rust publish `V` as exported with no captured owner and admit this program. Changing both occurrences of `string` to `ext` makes the parameter reachable on the extension path. Then `V` needs `ext` from owner 0, and the final read reports `LocalOnlyProperty`. The comparison ends before evaluation. The same choice applies to `Invoke`, `Arguments` and `Algorithm`, regardless of whether a particular intrinsic would succeed at runtime.

[Q-17 and RES-08](../docs/design/language-rules/ownership-and-lookup.md)
specify when a fallback can be read. The historical Lean package at
`572356de` charged the unreachable fallback for all four intrinsic names.
At `c7bf4f8a`, [`dotRequirements`](../lean/KatLang.lean#L16851) keeps
the receiver requirements alone on these misses. The direct and
list-wrapped [canonical guards](proofs/Proofs/M4/Intrinsic.lean) check
the owners and `neverPassingReads` for all four names and for `ext`.

`RustM4.intrinsic_miss` proves the extracted route and exposure decision
for every name and both miss kinds against the [M4 rule](proofs/Relations/M4/Intrinsic.lean).
`Lookup.canonical_miss` connects those decisions to `dotRequirements`
given name identity, the prelude catalogue, the spelling and a canonical
miss or runtime result. The general round correspondence still requires
agreement of the other steps. [Variants.py](scripts/semantic/Variants.py)
generates the examples and [Witness.py](scripts/semantic/Witness.py) checks
the selected route, retained binding, owner list and eligibility.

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
| `Fam.Q` | none | `Fam.Q` | `Q` |
| `Fam.Hidden.Q` | none | `Fam.Hidden` | `Hidden` |
| `1.Q` | `x` from owner 0 | `G.P` | `P` |

All three programs are refused. The first stops at a branch-only member.
The second stops before the last dot can select anything. In both, the
historical Lean judgment at `572356de` charged the outer `Q` and added a
refusal of `G.P`. The merged judgment excludes that unreachable path.
The control really can call that `Q`. Q-17 and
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
fallbacks, the refused nodes and the report spans. The guards exercise the merged canonical walk on these
trees. The production step theorems retain their table and route premises.

## Historical differences from the C# passes

Here and in the historical MOD-10 observations below, C# denotes the
repaired reference at `3db93d45`. These observations describe that
revision only. The [merged comparison](scripts/semantic/Merged.py)
checks the answers at `c7bf4f8a` separately, with no inferred results for
programs outside its input set.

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

**Two further contrasts with the historical compiler at `3db93d45`.** The
[structural tests](katlang-kernel/tests/structural.rs) pin both.

* With `A(x)* = x, x`, the marked `Closed() = A(u).f(3)` has the
  same order as `Closed() = A(u)*.f(3)`. The lowered call reaches `f`
  before `u`. C# reports `u` first for the marked spelling.
* In `R = p`, `R` is a runtime alias. With `Use() = { open R\n0 }` and
  `1, p` at the root, C# reports `UnresolvedOpenTarget`.
  Rust can open the alias's own namespace. Opening `p` directly still
  fails. The later demand for a missing root input remains separate.

**Exposure of a repeated name at `3db93d45`.** `DuplicateProperty` refuses every program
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
reaches `k` only through `t`. Rust charges the last declaration's equation for a value
([collect.rs](katlang-kernel/src/exposure/collect.rs)), so both need `M`.
The reports and the refusal agree. Only the published requirements and
the root row inputs differ.

The [additional comparisons](scripts/semantic/SuiteDelta.py) check
the newer rules separately. In the marked call the original fallback
site supplies the member diagnostic even after lowering.
A [path](katlang-kernel/src/exposure/paths.rs) through a repeated
name selects the first declaration. A block stops the crossing.
A bare reference follows its lexical target. A value crossing that
reaches a terminal reference charges the last equation of the
terminal name, while an open follows the target it selected. With
`k = Box.D1` then `k = Box.D2`, the terminal charge for `k.v` is
that of `D2`. Opening `k` follows `D1`. The
[recovery tests](katlang-kernel/tests/exposure.rs) check both
`F.t` and the inputs of each root row.
A possible lifting use must still account for both declarations
when determining the role of a subsequent read. The duplicate itself
continues to block admission.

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
extension and the provisional miss in `Box.R + R`. Bare forwarding has
its own check.

**First certain use.** The closed-body check implements the decision
in [41ea6d2f](https://github.com/katlangorg/katlangnet/commit/41ea6d2f4022e444dde98ad2098ddf1c9a00f345).
In `Box.R` the unknown receiver is certain and the member miss waits.
In `Box.R + R` the separate bare `R` is also certain. The first use that
requires an absent binding sets the position, wording and order of each
report. Only that use consumes a diagnostic slot. A provisional edge
cannot reserve the name even if a later pass confirms the miss. A
computed value declares no member. A module replacing a direct load can
still supply one. A written path also needs evidence for its receiver.
The [receiver and owner checks](katlang-kernel/src/structure/gain.rs)
are separate. The latter applies to bare uses and dot fallbacks alike.

**Historical C# difference.** At the repaired reference,
[WrittenProvider](https://github.com/katlangorg/katlangnet/blob/3db93d45781636cf946cc66d0ab10f64eb14dc04/dotnet/src/KatLang/FixedVerdicts.cs#L599)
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

The merged [MOD-10](../docs/constitution/constitution.md#law-mod-10)
and [source-loading rules](../docs/design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules)
distinguish a fixed miss from one that still needs implicit-argument
resolution. The merged comparison requires the early verdict for all
three spellings and retains the module-dependent controls. Canonical
Lean has no deferred module form.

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

**Two comparison baselines.** The historical C# implementation checks
consulted opens for absence. It rejects bare `foo` and both marked dot
cases before selection for either module. It also delays the two fixed
lexical errors on unmarked `A = x`. The historical comparison retains
these eight differences, the original initial graph and the selected
observations of the unmarked dot control. For bare `foo` it removes the
dot and receiver, renumbers expression positions and keeps the same
owner. For prefix Grace it moves the two sites of `x` by one column.

The merged [FixedVerdicts](../dotnet/src/KatLang/FixedVerdicts.cs)
checks whether an earlier owner could acquire the missing name.
The merged comparison checks the actual initial and selected answers
for either module and both fixed lexical errors across Grace spellings.

The [lookup proof](proofs/Proofs/M4/FixedMiss.lean) checks the initial occurrence and open gates
on the extracted scope walk given its level facts. The [owner walk](proofs/Proofs/M4/FixedGain.lean)
starts with a clear evidence meter. Given the level facts, an aligned
index and enough slots, it proves both immediate outcomes and the
exact list of remaining questions. A stopped lookup returns false
and preserves the cache even when the owner list is empty.
It also checks the final conjunction of the stored answers and the
ambiguity report site given participation and the receiver decision.
The [propagation proof](proofs/Proofs/M4/GainDrain.lean) starts at a
[rule graph](proofs/Relations/M4/Propagation.lean) with its initial seeds,
work stack, edges and remaining counts. It proves that the extracted
worklist terminates and establishes exactly the least consequences of
those rules. [A repeated premise and a self-edge](proofs/Proofs/M4/GainExample.lean)
exercise both a supported claim and a cycle without a seed. Given the
lookup, participation and graph construction facts and a successful
reservation for the questions, [`Propagation.ambiguity`](proofs/Proofs/M4/GainAnswer.lean)
connects the nonempty owner case to the actual report site for both
spellings. A refused reservation leaves the table unchanged. A positive
answer requires both the least closure and a clear final evidence meter.
It remains to show that construction from the source supplies these
graphs and counts, including after reuse, and that their conclusions
capture which owners can gain the name.

The report-history goal requires the initial outcomes and both selected
outcomes on submitted text. Proving the inference and module facts
and composing those outcomes through the entire front end remains open.

**Markers on a lone name.** A marked name can be the body's own
input. Detection needs a binding to justify looking through the marker.
In an eager circular chain such as `R = C1`, `C1 = { b = 1\nCb }`,
`Cb = ~b`, `R.b`, the unmarked reading cannot decide who owns `b`.
The marked row ends the reference chain. The body then infers `b`.
Before a loading clause is selected, only a written declaration or
binder can establish that the marker is ineffective. In particular,
a provisional opened name cannot make a family capture a parameter
through an inserted call. Publication uses the recovered row after
detection. Selection checks the marker again with the loaded module.
[Materialization tests](katlang/tests/materialization.rs) cover the
eager and deferred forms, their unmarked controls and an inline open.

### When an enclosing owner can resolve an ambiguity

The ownership walk records each occurrence once. Pending inspection
keeps [module-dependency marks](katlang-kernel/src/scope/deferred.rs)
in a separate table indexed by node. Missing entries mean no mark.
[The growth proof](proofs/Proofs/M4/ModuleBits.lean) bounds the prefix
by the site table and preserves its earlier bits. Selecting a clause
preserves the earlier marks. A pending open can mark `Y`, both dots
and the sum in `G() + Y.X.foo` without changing the owner or parent
of any expression. [The control](katlang-kernel/src/structure/tests.rs)
also checks `G() + P.k.foo`, whose right-hand path stays independent.

The owner decision of 2026-12-28 follows
[MOD-10 at `288a6dd1`](https://github.com/katlangorg/katlangnet/blob/288a6dd1ee8d147fc8dfc33257e1440a02011380/docs/constitution/constitution.md#law-mod-10).
A parameter on the owner walk takes precedence over every open. Two
providers at one level settle an ambiguity when no module can intervene
through that level and no farther owner can still gain the name. Use
the same test for a bare name and a certain extension fallback.

```katlang
open P
P = { public k = { public foo = 1
0 }
0 }
H(0) = 42
H(n) = {
    A = x
    U = { public foo = 2 }
    V = { public foo = 3 }
    Outer = {
        Y = { open 'https://katlang.org/fixed-verdicts/a.kat'
            public X = k
            0 }
        G() = { open U, V
            foo }
        G() + Y.X.foo
    }
    n
}
H(0)
```

With loading enabled, initial admission makes no request. If selection
loads `public k = 5`, the last edge of `Y.X.foo` falls back and `Outer`
infers `foo`. That parameter wins inside `G`. If the module supplies only
`public Other = 5`, the edge selects the member from `P.k` and the read
in `G` reports `AmbiguousOpen` on selection. Changing the read to
`A.foo` gives the same timing for `A = x`, `A = ~x` and `A = x~`.
Changing the last edge to `P.k.foo` fixes the hit, so the ambiguity
blocks initial admission without a request.

The [detection check](katlang-kernel/src/structure/gain.rs) examines
only uses in an inferring level's own rows. A direct read of a free
name would already have bound it. On a structural miss, `.string`,
`.Algorithm`, `.Invoke` and `.Arguments` never take the stored fallback.
A bare use of one of those names still counts. In `A = D.bar` a
certain ordinary fallback can give `A` its own input. That can settle
the structure of `A` in `A.foo`. It can also keep an enclosing
parameter in place even when another occurrence depends on a module. For a member use, follow the
receiver's dependencies, including the binding of an inferred head and
the reference rows that decide its structure. A braced carrier has its
own members, but a reference through it still needs the target's cycle
check. A cycle by itself establishes no fixed fact.

An owner beyond the two providers may have opens of its own. Any
stable supply on that owner's chain prevents promotion. Check the
original paths even if several reach one provider. In `open Ref, P`,
`P` can still supply the name after `Ref` changes. Repeating `Ref`
cannot provide that guarantee. Provider identity and diagnostic order
still come from the original open selection.

The lookup index visits the original occurrences of each consulted
level once. For a provider it retains every written target, even
when several targets were combined for ordinary resolution. It consults
the shorter of the provider list and the index of bodies declaring the
name before testing those targets. The [growth case](katlang-kernel/tests/modules.rs)
varies the number of competing names from 16 to 512. Building this
index, following distinct supply paths and propagating the resulting
claims have no separate work meter. The control bounds scans of the
tested shapes. A general bound on all dependencies remains open.

**Historical comparison.** The C# snapshot at `c7bf4f8a` reported the
two-provider ambiguity before selection in both provisional forms for
both module responses. Its original observations remain separate. The
[later comparison](scripts/semantic/Mod10.py) checks C# at
[`288a6dd1`](https://github.com/katlangorg/katlangnet/commit/288a6dd1ee8d147fc8dfc33257e1440a02011380)
against the owner cases and that revision's fixed and changeable
provider examples. It verifies source bytes, diagnostics, requests,
admission and explicit clause selections. The observer can request
a clause even when the last row says `H(0)`. These are front-end
observations. They imply no evaluator result.

The [three-revision check](scripts/semantic/SuiteDelta.py) holds all
32 sources and module responses constant. With two providers and no
way to gain `foo`, the older `3db93d45` compiler delayed the plain dot
form. It also rejected the bare and marked forms when the owner could
gain the name. At `c7bf4f8a` all 32 ambiguities were immediate. At
`288a6dd1` exactly the 16 fixed cases were immediate, and the 16
changeable cases waited. The Rust controls demand the latter behavior
for a bare name, an unmarked receiver and either position of Grace.

The same driver extracts 1,726 added literal occurrences across 28
changed test suites. It adds 86 fixed-verdict dictionary controls,
two receiver controls, 81 Grace controls, 32 imported-name controls,
eight alias-chain inputs and 32 stable paths including the bare read
without any declaration of `A`. It checks the reference front end
and Rust with the same modules. The imported examples use permitted
URLs of the same UTF-16 lengths in both observers. This measures
front-end observations, leaving evaluation, internal C# query counts
and execution of the C# test methods separate.

### When Grace names an opened property

The owner decision of 2026-12-29 applies to both `~foo` and `foo~`.
Report `InvalidGraceMarker` before selection exactly when the reason
is fixed. The [detector](katlang-kernel/src/reports/detection.rs)
uses the same test for either position. A closed list cannot gain
its own input, but its reason can still change.

```katlang
open P
P = { public k = { public foo = 1
0 }
0 }
H(0) = 42
H(n) = {
    U = { public foo = 2 }
    Outer = {
        Y = { open 'https://katlang.org/fixed-verdicts/a.kat'
            public X = k
            0 }
        G() = { open U
            ~foo }
        G() + Y.X.foo
    }
    n
}
H(0)
```

With a loader, the program initially makes no request and leaves
the clause eligible. If selected with `public k = 5`, the miss
at `Y.X.foo` gives `Outer` the parameter `foo`. The marker names a
parameter of an enclosing algorithm. With `public Other = 5`,
`Y.X` still exposes the member of `P.k` and the marker names an opened property.
Either selection reports the marker at its own written span.

Replace `Y.X.foo` with `P.k.foo` and the reason is fixed. It is
also fixed with just a farther module open in `Outer` and a nearer
`open U` in `G`. A module may sometimes change which provider wins
without changing the binding kind. In that case the
[lookup](katlang-kernel/src/structure/gain.rs) checks that some
supply must survive and that no enclosing owner can acquire the name.
The detector decides independently whether it must also report an
ambiguity. A marked dot fallback also requires evidence about its
receiver. The [controls](katlang/tests/materialization.rs) inspect
the reason, span, timing, requests and admission.

**Historical Grace comparison.** At
[`288a6dd1`](https://github.com/katlangorg/katlangnet/blob/288a6dd1ee8d147fc8dfc33257e1440a02011380/dotnet/src/KatLang/ParameterDetector.cs#L2835-L2875)
`DescribeFixedGraceBinding` uses `FixesOpened`. It reports immediately
in the example where the owner can acquire `foo`. It waits in the
farther-open example where the reason cannot change. The original
C# observations remain pinned.

**Historical provider-only difference.** At
[4438a02e](https://github.com/katlangorg/katlangnet/blob/4438a02e87dc08854a60e46625575358340fd5aa/dotnet/src/KatLang/ParameterDetector.cs#L2859-L2871)
the C# check uses the deciding open level and considers enclosing
inference. It still waits for a nearer or same-level pending provider
when the reason must remain “opened property”. The Rust owner decision
fixes that reason for both `~foo` and `foo~`. A possible enclosing
parameter changes the reason and requires deferral. A farther open
that cannot displace the deciding level leaves the error immediate.
[Current.py](scripts/semantic/Current.py) preserves the 184 historical
inputs. At that revision, 12 provider-only reports and the two
marked-receiver reports below waited in C#.

**Merged Grace rule.** At
[b9e8299c](https://github.com/katlangorg/katlangnet/blob/b9e8299ce8cbf03cd42fd5675aa52f54a3f169ae/dotnet/src/KatLang/FixedVerdicts.cs#L655-L719)
C# checks whether any supply lasts and whether a farther owner can
gain the name. Like Rust, it reports the marker immediately if only
the provider can change. Losing the last supply can make the marker
valid, so that decision waits. Ambiguity still depends on which
providers participate. An extra provider can change that verdict
without changing the marker's reason.

**Remaining receiver difference on both revisions.**
With `A = z` in `Far`, a certain `A.x` in its output can keep
`x` bound even beside a provisional `T.other`. In a nested body
containing `G() = foo` and `x.foo`, Rust reports the fixed absence
of `foo` before selection for `z`, `~z` and `z~`. C# delays the
two marked rows. With `T.x` in the same position, the possible
change concerns the input itself and both engines wait for all three
spellings. Moving `A` outside `Far` gives immediate reports in all six
controls. Rust retains the owner's fixed-absence rule.

The [focused mainline comparison](scripts/semantic/Current.py) covers
242 inputs. The engines agree on 32 owner cases, 108 mixed first-use
cases, eight receiver controls and 20 Grace cases. They also agree on
38 lasting-supply cases, 12 cases where a module can remove the last
supply, and eight checks of ambiguity and repeated providers. Of 16
additional controls, 14 agree. The two marked `T.other` cases above
retain their original timing difference. All 12 earlier provider-only
differences are resolved on these inputs.

[GraceReason](proofs/Proofs/M4/GraceReason.lean) connects a stored
bare occurrence of either weight to the extracted reporting path.
The fixed case uses the owner walk and the open levels through the
provider. A stopped search cannot confirm that open. With a clear
initial meter and room for the questions, the nonempty case follows
propagation given the constructed graph, initial counts and ordered
roots. The uncertain-open case also requires a surviving supply.
[Evidence checks](proofs/Proofs/M4/SourceReasonClock.lean) prove that
every positive answer from the table has clear meters on entry and
return. A fixed enclosing binding or a retained input can decide
its own check independently of that table. The proof does not derive
these inputs from text. [ReportHistory](proofs/Relations/M4/Completion.lean)
requires the initial and selected outcomes from source at every
diagnostic capacity. This obligation is open.

## Diagnostic history

[The source trace](proofs/Proofs/M4/NoticeSource.lean) starts at the
actual parser history and follows loading, resolution, recovery,
validation, exposure and publication when the configured call returns
on the ordinary route. A missing module restores the original reports.
In both cases [the final writes](proofs/Proofs/M4/NoticeEnding.lean)
place a static limit before any structural refusal. A hidden limit still
belongs to the history. Cancellation produces no static-limit entry.
A syntax error blocks admission and causes the loader to skip imports.

[Forwarding](proofs/Proofs/M4/NoticeScan.lean) reports missing positions
in order until the prefix fills. [The bulk update](proofs/Proofs/M4/NoticeBulk.lean)
then has the same effect as the individual remaining writes, including
saturation of either counter. [The count proof](proofs/Proofs/M4/NoticeRows.lean)
checks both the general argument walk and the shared ranges for flat
written signatures. It relies on the capture directory for the written
rows, the absence of inferred bindings on those rows and the index
invariant on entry. Repeated local names remove a position only once.

[The rewrite proof](proofs/Proofs/M4/NoticeStages.lean) establishes
the index invariant through the normal pass and interrupted recovery.
It needs the written capture directory and absence of inferred entries
on written rows at the solver outputs used by these passes.
[The returned analysis](proofs/Proofs/M4/NoticeWitness.lean) needs this
solver property only for a nonprovisional result whose rewrite log
contains an unsupplied argument. The visible summary also requires a
final count strictly below the machine maximum. The count equation
itself covers saturation. Establishing these premises on the remaining
calls, general progress and most support programs remain open.

## Proof boundary

Read the [obligations](proofs/Relations/M4/Obligations.lean) with their
[public witnesses](proofs/Proofs/M4/Entry.lean), the [M3 name map](proofs/M3-claims.tsv)
and the [ledger](../docs/design/formal-correspondence-ledger.md#rust-elaboration-and-admission).
The conclusions refer to the [mechanical translation](proofs/Generated/KatlangKernel.lean).
A successful outer Aeneas result (`.ok`) can contain a language error.
An equation with that result as a premise does not establish progress.

| Decision | Named entry points under `RustM4` | What the reader must still check at the caller |
| --- | --- | --- |
| Source and scope | `sourced`, `source_guards`, `outer_lookup`, `eager_lookup`, `provider_order`, `row_ownership` | Lowering shape, separate use of clause and ordinary body slots, graph addresses, spelling correspondence, prelude, provider paths and context of shared bodies. `CoreView.view_one` proves uniqueness of a decoded view. [Braced clauses](proofs/Proofs/M4/ClauseWrapper.lean) can keep an unused wrapper after the parser transfers its contents. The eager scope theorem excludes pending bodies. For a returned scope table, [`returned_origins`](proofs/Proofs/M4/Origins.lean) preserves the entire site table and all level fields except the three inspection flags, even with pending bodies, given the graph and traversal hypotheses. It does not establish that inspection returns on every input. |
| Signature and rewrite | `signature_reads`, `link_domain`, `complete_guards`, `selection_rule`, `grounded_selection`, `lifting_plans`, `Applied.join` | Correct installed heads, role paths, component partition, guarded reads, decoding, partial-assignment soundness and the defined reference comparison. The reference is the front-end signature kernel. Its completion fuel is separate from the Rust meter. |
| Exposure | `physical_owners`, `exposure_setup`, `exposure_rounds`, `intrinsic_miss`, `Lookup.canonical_miss`, `Lookup.failed_path`, `access_reports`, `Access.source_gate`, `Access.source_rows` | Correspondence with the imported judgment needs the meaning of collected edges and seeds, valid acyclic physical parents, a matching decoded body and one-step agreement where applicable. See the [intrinsic](#intrinsic-misses-and-canonical-exposure) and [failed-path](#branch-only-members-and-failed-receivers) controls. |
| Root inputs | [`Rows.saved`](proofs/Proofs/M4/ActualRows.lean), [`Access.reached_rows`](proofs/Proofs/M4/ReachedRows.lean), `Access.root_inputs`, `Access.gate_from_passes` | From a returned source verdict and a saved table, the first occupied position and the length of the actual output require no decoding or forest. Reading the stored signature recovers its binder order. Given valid acyclic physical parents, the network determines each required list for the inferred root. Relating that network to arbitrary rewritten expressions remains open. |
| Fixed miss | [`FixedMiss.question`, `own_input`, `other_head`, `Opens.run`, `lookup`, `Receiver.miss`](proofs/Proofs/M4/FixedMiss.lean) | The [direct receiver criterion](proofs/Relations/M4/FixedMiss.lean) starts at graph, scope and detection records. It covers missing and ambiguous names on the owner walk and a pending receiver whose one row reads its own inferred input. An extension selecting the reserved directive is checked by member identity. [Candidate indexing](proofs/Proofs/M4/PromotionIndex.lean) proves the exact owner and name entries added by scanning an occurrence list, given valid nodes, index invariants and room. [The last inspection pass](proofs/Proofs/M4/FixedLists.lean) computes the chain flags for valid slots in parent-before-child order, after marking module dependencies. The [least closure](proofs/Proofs/M4/GainDrain.lean) covers a supplied graph with its initial counters. Construction of the order, marks, detection records and dependency graph, reuse of stored answers and the complete report sequence remain open. |
| Clause selection | [`Clauses.requests`, `plain`, `paired`, `invalid`, `refused_host`, `unchanged`](proofs/Proofs/M4/ClauseRequest.lean) | The actual request is the first deferred item of the requested arm, after checking admission and the handle. An invalid request yields no body. A returned selection without admission preserves an admitted host's submission. These results leave the construction and admission of a loaded body open. |
| Source admission | [`SourceAdmission.check_root`](proofs/Proofs/M4/SourceAdmission.lean), [`SourceAdmission.published`](proofs/Proofs/M4/PublicationDecision.lean) | For any returned analysis, the decision to enter admission and the absence of execution on refusal follow from the configured consumer. The first-violation theorem requires `Prepared` on the graph before admission. This includes bounds for the root wrapper, the storage tables and declaration keys, no host levels and no pending bodies. Establishing these facts from arbitrary source and checking bodies on selection remain open. |
| Host and structure | `submission_verdict`, `Host.progress`, `host_literal`, `host_verdict`, `registered_levels`, `host_bounds`, `parent_order`, `host_preflight`, `incoming_tokens`, `structural_budget`, `structural_children`, `Host.AliasPair.submitted_verdict` | See [Host graph and first refusal](#host-graph-and-first-refusal) for the builder bounds, separate program and algorithm judgments, the structural proof and the `Plain` numeric condition. The host route does not cover materializing a body during a run. |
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
[Sheet.agreement](proofs/Proofs/M4/FragmentDelivery.lean) proves both
directions of the reduction to analyzer progress and successful admission
and elaboration on the clean part of the original domain. A successful
projection forces the root's stored signature to be empty. This gives
the ready gate before using the M2 execution theorem. Proving all clean
historical inputs reach that elaboration remains open.

[The closed-body proof](proofs/Proofs/M4/FirstUse.lean) derives an
ordered, duplicate-free list of missing names from each returned scan.
Only a certain occurrence claims a position. [The report proof](proofs/Proofs/M4/FirstNotices.lean)
counts the full list and computes the retained prefix and severity of
omitted messages from the prior history. It requires room in the total
counter. [Each report](proofs/Proofs/M4/SourceNoticePosition.lean),
even beyond the retained prefix, comes from a distinct first claim
with a clear meter before the receiver check, at the owner lookup
and after it. [Entering the scan after a stop](proofs/Proofs/M4/SourceClosedClock.lean)
preserves both the failure and the report sink. Proving the semantic
correctness of the receiver and owner answers from source remains open.

[The initial loader](proofs/Proofs/M4/PendingSource.lean) supplies a
pending table free of earlier refusals. [Selection](proofs/Proofs/M4/ClauseResult.lean)
uses the original clause address throughout copying and compilation.
An invalid handle makes no request. Successful admission removes the
matching pending entries in one pass. A rejected body cannot change
the admitted host submission. [Configured.progress](proofs/Proofs/M4/ConfiguredProgress.lean)
still requires total initial analysis, the support examples at every
capacity and profile, and totality for valid requests and applicable host
joins. The configured and ordinary calls for those examples coincide.

### Native parameters and storage

[NativeContents](proofs/Relations/M4/NativeContents.lean) checks a binder
twice. The vector passed to the allocator contains the exact `New` record.
The stored binder carries `Formal(listId, ordinal)` with the signature ID
of its body and a zero-based ordinal. The spelling, mode and other fields
are unchanged. For example, the `step` parameter of `while` has mode
`Meta` and ordinal zero.

[The original check](proofs/Proofs/M4/NativeBinders.lean) would reject
every nonempty signature built from those inputs. The owner approved the
two-stage correction. [Registration](proofs/Proofs/M4/NativePosition.lean)
uses the actual input and allocation result. [Publication](proofs/Proofs/M4/NativeSlot.lean)
ties that result to the fresh body's parameter field. For a given output
[the original vector is unique](proofs/Proofs/M4/NativeCoordinates.lean).
[Preservation](proofs/Proofs/M4/NativePreserved.lean) transfers these facts
when a later graph preserves the earlier program.

[Installation](proofs/Proofs/M4/NativeInstall.lean) returns for every
supplied operation vector when the initial graph is prepared with the
stated capacity. The bound reserves 358 slots per table for fixed entries,
four per external operation and one per external parameter. It overcounts
when names repeat or a step grows only one table. The result preserves the initial graph and the reserved
tail capacity. [Initial metering](proofs/Proofs/M4/InitialCharge.lean)
returns on every graph and policy, including cancellation at zero.

The change to the checked relation affects the dependency closure of
`Completion.SourceLookup`. The theorem `Allocation.catalogue` checks the actual
installer for every operation slice when the graph has the stated room
and the reserved empty rows and signature at zero. The [builtins](proofs/Proofs/M4/FixedPrelude.lean),
[load directive and Math declaration](proofs/Proofs/M4/NativeCore.lean),
[paired Math names](proofs/Proofs/M4/NativeMath.lean) and
[caller operations](proofs/Proofs/M4/NativeOperations.lean) retain their
exact publication order. Both names of each Math operation lead to one
body, distinct from every other catalogue entry. The proof follows
the actual [argument construction](proofs/Proofs/M4/NativeArguments.lean)
and registration before reading the completed lists.

[Lowering](proofs/Proofs/M4/Lowering.lean) now carries unused capacity
through every member insertion. [Initial construction](proofs/Proofs/M4/InitialImage.lean)
proves the prelude and all linked source fields from the raw lowering
budget and a combined capacity bound. That bound suffices for arbitrary
caller operations satisfying `CallerTables.Fits` when `4 * (allocationCount d + 360) ≤ 3 * Usize.max`. [Standalone acquisition](proofs/Proofs/M4/StandaloneImage.lean)
derives all fields of `Acquired` when acquisition returns without a
module table. [The parser bound](proofs/Proofs/M4/MeterSource.lean)
discharges both storage and prelude capacity for all parsed inputs.
The loaded history and general progress remain open.

[Resource registration](proofs/Proofs/M4/ResourceStart.lean) starts
from the actual caller table and the indexed native graph. It constructs
the loader, including every cold cache position and all three clamped
limits. [Lookup](proofs/Proofs/M4/ResourceLookup.lean) connects its
index to the first resource that advertised each spelling. If a later
entry reuses a known canonical spelling, its new aliases lead to the
earlier target. A miss means no resource advertised the queried text.
The [capacity calculation](proofs/Proofs/M4/IdleLoader.lean) includes
all canonical names and aliases under the joint bound above.

[Rootless acquisition](proofs/Proofs/M4/IdleSource.lean) constructs
the full source image from a raw budget and that bound. With
[no surviving tokens](proofs/Proofs/M4/Tokenless.lean), including
every overlong source, both conditions follow from the parser and
caller bounds. For every admitted operation and resource table, profile,
policy and diagnostic cap, the extracted acquisition returns with no
requests or pending clauses and the initial analysis step succeeds.
A proof of the subsequent passes and publication is still required.

For a nonempty syntax tree the loader may mark clauses even if it
makes no requests. [The scan](proofs/Proofs/M4/RowlessSites.lean)
excludes a body from enclosing a discovered directive if every body
in its member tree, including itself, has empty open and output rows
and a kind other than a clause family. [Catalogue preservation](proofs/Proofs/M4/RowlessCatalogue.lean)
applies this to all prelude bodies including Math, the owner and
caller operations. [The loading trace](proofs/Proofs/M4/FlagLoad.lean)
identifies the exact writes behind the appended deferred list.

[Acquisition without a fetch](proofs/Proofs/M4/Unfetched.lean) proves
the full source image when syntax blocks loading or the installed
graph satisfies `OnlyInClauses`. It uses the actual acquisition return,
initial graph and URL capacity. [Configured analysis](proofs/Proofs/M4/InactiveAnalysis.lean)
connects a returned ordinary analysis to acquisition on the same
document for an absent table, absent root or parser error.
[SourceImage.inactive_image](proofs/Proofs/M4/MeterSource.lean) needs
only the caller table bound on that path. With no module table,
[owner queries and placement](proofs/Proofs/M4/MeterConsumers.lean)
also discharge acquisition. Traversal safety and location facts remain
explicit. Eager imports still require their source and splice histories.

With no module table, the [visitor](proofs/Proofs/M4/AbsentStart.lean)
starts with fresh body and expression flags. Every first visit reduces
the unseen count. For the other steps the remaining sibling positions
and stack work decrease. The [size bound](proofs/Proofs/M4/AbsentLowered.lean)
charges three slots per body and one per expression. Each assignment
target adds two bodies and four expressions. [Prelude installation](proofs/Proofs/M4/AbsentInstall.lean)
counts the two spellings of a Math function against one body.
[Absent.visitor_room](proofs/Proofs/M4/AbsentFinal.lean) gives enough
room for any parsed document and fitting caller operations.
[Absent.closed](proofs/Proofs/M4/AbsentFinal.lean) derives an actual
acquisition and the ordered, untruncated unavailable-module writes.
[Extent.indices](proofs/Proofs/M4/ExtentComplete.lean) supplies the
[raw indices and widths](proofs/Proofs/M4/AbsentIndex.lean) for every
parse. Each output and open list has an allocated address. The
[width bound](proofs/Proofs/M4/ExtentCore.lean) counts nodes, bundles
and bodies. A pending open list reserves its width before the parser
copies it. The [stack invariant](proofs/Proofs/M4/ExtentFrames.lean)
also reserves space for the expression register and delayed writes.
Both bounds survive a stop with unfinished frames.
[Extent.parse_acquire](proofs/Proofs/M4/ExtentComplete.lean) combines
the parser and acquisition proofs for any input, diagnostic cap, reader
profile, policy and fitting operations when there is no module table.

[Absent.submission_space](proofs/Proofs/M4/AbsentCoverage.lean) also
proves structural storage capacity for the resulting graph. Each row
and pattern list has two traversal positions. [The declaration bound](proofs/Proofs/M4/AbsentCharges.lean)
charges every published arm and every assignment target. [Construction](proofs/Proofs/M4/AbsentSpace.lean)
accounts for the empty sentinels, the prelude, supplied operations and
the recovery body. [All comparison vectors](proofs/Proofs/M4/AbsentChains.lean)
fit, including unused ones. [The depth check](proofs/Proofs/M4/SourceWalk.lean)
derives the exact refusal or success for an addressed graph with an
in-range root.

[Operands.parsed](proofs/Proofs/M4/OperandReached.lean) proves that
every stored expression operand, row entry and comparison link refers
to an allocated expression. The proof follows [suspended operands](proofs/Proofs/M4/OperandStack.lean)
and the value register, including the receiver after spread stripping.
[Open normalization](proofs/Proofs/M4/OperandPath.lean) checks both the
rebuilt receiver and the stored fallback. The conclusion includes
partially recovered documents. [Source sections](proofs/Proofs/M4/SourceOrigins.lean)
place the original nodes, rows, links and bodies at the translated
offsets. [Acquisition without a module table](proofs/Proofs/M4/AbsentAvailable.lean)
preserves every original row and node at its index. It supplies the
root bound, a nonempty pattern table, the space bound, row and
link operands and the edges of projection helpers. For a new name read
it identifies the term and leaves the name index to be checked.

[The parser](proofs/Proofs/M4/PatternSlotReached.lean) bounds every
nested list and each clause signature, including unfinished groups.
[The declaration proof](proofs/Proofs/M4/WiringConnected.lean) carries
those bounds through registration, including unpack lists, native
parameters and host operations. It covers body signatures, parent and
alias fields, arms and member targets on the acquired graph.

[Absent.submission_walk](proofs/Proofs/M4/WiringWalk.lean) now proves
the first structural check for every submitted source without a module
table under the caller operation bound. It supplies the parse and
acquisition and relates the actual preflight to the ordered checks
at 640 and 300. No graph hypothesis or syntax success is required.
[The traversal proof](proofs/Proofs/M4/HostReach.lean) uses the fact
that a name read has no child and a pattern follows only its subgroup.
The full address relation still requires `Wiring.Contents` for read
names and stored patterns. Host admission retains every field check.
Progress with a module table and the later passes remain open.

[The initial meter](proofs/Proofs/M4/AbsentPolicy.lean) reads the submitted
policy. If no root is presented to the scope builder because of an
empty root, a structural rejection or a stopped meter, [the entry
proof](proofs/Proofs/M4/AbsentEmpty.lean) constructs both prelude levels
and proves their lookup results. This includes cancellation at zero,
with either diagnostic sink. It stops before resolution.

For a nonempty root, [the queue invariant](proofs/Proofs/M4/ScopeQueue.lean)
keeps the lexical owner and container available for every pending task,
including an inline open or clause arm. [The visit counts](proofs/Proofs/M4/ScopeTally.lean)
pay for one occurrence per fresh expression and one child per fresh
level. [Ownership.safe_iff](proofs/Proofs/M4/ScopeLimits.lean) reduces
`SafeGraph` to the remaining space and pattern expansion requirements
under the structural and prelude facts. It proves both directions.
[The no-table construction](proofs/Proofs/M4/AbsentScopes.lean)
also proves that every acquired body has no module owner and no
pending flag. The unavailable-module scan can still make the analysis
provisional. A completed traversal requires no deferred inspection.

[Property counts](proofs/Proofs/M4/WiringCount.lean) show that the
sum of all property vector lengths equals the member table length.
[The traversal](proofs/Proofs/M4/ScopeWidth.lean) charges each owner
once, including the two prelude namespaces. [Written rows](proofs/Proofs/M4/ScopeRowsCost.lean)
contribute each ordinary output once and each holder's complete right
side. [The work stack](proofs/Proofs/M4/ScopeStack.lean) reserves one
extra slot for a child cursor. Only a fresh occurrence can introduce
a cursor. [Absent.required_space](proofs/Proofs/M4/AbsentRoom.lean)
reduces the no-table traversal bound to the total graph cost and
space for expanded signatures. [The actual registration](proofs/Proofs/M4/InstalledLevel.lean)
keeps the binder index unchanged when several deconstruction helpers
share one unpack signature. [The new bound](proofs/Proofs/M4/ScopeCredits.lean)
charges an expanded head on first insertion and reserves another copy
for the permission check. [The generated loop](proofs/Proofs/M4/ScopeRun.lean)
retains the original event and prefix at every step. This distinction
matters because the general event relation only bounds the growth
of the binder index on reuse.

[Absent.submission_scopes](proofs/Proofs/M4/AbsentStatic.lean) reaches
scope construction and lookup under two static graph bounds when a
root is scheduled. Neither bound mentions an intermediate scope.
[The entry meter and graph shape](proofs/Proofs/M4/ScopeLayout.lean)
suffice for both. [The work stack](proofs/Proofs/M4/ScopeRowSpace.lean)
counts each nonempty row once for its owner and at most once more at
an assignment. Each clause arm uses a separate body.
[Signature expansion](proofs/Proofs/M4/ScopeForestBudget.lean)
charges a shared head once. Nested pattern lists must occupy distinct
slots and be separate from the heads. Under these conditions, removing
one level leaves enough slots for every child, so the total expansion
of the heads fits in the number of stored patterns.
[Pending clauses](proofs/Proofs/M4/UnloadedSupport.lean) preserve
the body count, references and total number of properties when no
requested module has a root. [The 64-bit bound](proofs/Proofs/M4/UnloadedArms.lean)
uses the meter and parser allocation counts to cover repeated rows
and arms. On 32-bit platforms the separate row and arm charges still
apply.

[Each raw scope](proofs/Proofs/M4/BundleReached.lean) has distinct
open and output bundles. The parser reserves addresses for pending
callbacks and accounts for them when the callback publishes a scope.
This covers error recovery and a property that adopts an existing
block. [In declaration order](proofs/Proofs/M4/BundleBodies.lean),
a raw body can occur at most once as a property destination, an
assignment holder or a clause arm.

[Lowering](proofs/Proofs/M4/BillSource.lean) translates the bundle
addresses past the sentinel at zero. It counts arm and member uses
separately because an ordinary clause uses one body in both roles.
[Deconstruction](proofs/Proofs/M4/BillProjection.lean) allocates new
rows for helpers and wrappers. [The two names of a Math function](proofs/Proofs/M4/BillNative.lean)
can share a body. Its sentinel output contributes no assignment row.
[Each nonempty splice](proofs/Proofs/M4/BillSeparate.lean) determines
a unique body, member and owner. [Marking pending bodies and adding
the recovery slot](proofs/Proofs/M4/BillHistory.lean) preserve those
bounds when no requested module has a root.

[The parser](proofs/Proofs/M4/PatternClaimReached.lean) tracks an
address held by a closing pattern or a clause callback until the
callback passes it on or publishes it.
[Counting these uses](proofs/Proofs/M4/PatternClaimLists.lean) proves
that nested lists are distinct and never double as clause heads,
including in a parse that stops with callbacks pending.
[Lowering](proofs/Proofs/M4/ForestSource.lean) shifts the addresses
past the initial empty list. [Registration](proofs/Proofs/M4/ForestSigns.lean)
preserves child addresses when it updates a binding record.
A deconstruction adds one edge between two fresh lists. Ordinary
and conditional declarations can share a head without using it as
a child. [The acquired graph](proofs/Proofs/M4/ForestLoaded.lean)
retains these facts through prelude registration and recovery.

[The pattern forest](proofs/Proofs/M4/ForestLookup.lean) and
[the row and arm bounds](proofs/Proofs/M4/BillLookup.lean) give
initial lookup evidence after a successful entry check on either
pointer width when no module root is imported. This includes pending
clauses. [Without a module table](proofs/Proofs/M4/BillStart.lean)
the production entry constructs the scope table and initial queries
from the submitted source and bounded operations alone. This includes
syntax recovery and stopped entries. A successful entry also constructs
the scopes with a caller table when the loader recorded no source or
pending clause.

[Enrollment order](proofs/Proofs/M4/FlagTraversal.lean) places each
lexical parent outside the unprocessed suffix of the fixed-list scan.
[Inspection](proofs/Proofs/M4/FlagInspection.lean) retains this order
through the flag changes. Given the seed and work scans and preservation
of scope data at the seed boundary, the final scan returns and its
classification uses the parent flags on that returned table.
The [seed scan](proofs/Proofs/M4/FlagReserve.lean) returns with the
same owners and sites. It charges one occurrence at most once to
the initial work stack or a reader list. Distinct region and name
pairs use distinct lists. Holder splices fit the traversal budget.
[Routes](proofs/Proofs/M4/FlagRoutes.lean) derives valid owner, arm
and member addresses from enrollment and the source property lists.
[Propagation](proofs/Proofs/M4/FlagWork.lean) reserves each reader
list until its first forward. A new mark can replace the popped job
with one parent. This uses one previously unmarked body or site.
The sum of these remaining first visits and the outstanding work
bound decreases on every pop. Inspection now returns with the actual
seed and propagation results and a classified final order.

[Initial scope construction](proofs/Proofs/M4/FlagLocal.lean)
therefore covers pending clauses even with a caller table when
no imported source contributed a root. Given the acquisition image
and a clear initial meter, the builder returns the declarations,
lexical lookup answers and empty promotion index. An entered program
also reaches the production entry result. The stronger bound for every
abstract prefix remains a separate conditional result.

[Imported.place](proofs/Proofs/M4/ImportBudget.lean) lowers a
parsed document with a root after a populated prefix. The prefix
needs indexed names, bounded property counts, room for the allocation
count and a separate bound for comparison vectors. All five arena
offsets can be nonzero. The proof obtains the new root and its body
from the actual append and preserves the earlier records, including
assignment tags. [Placed.install](proofs/Proofs/M4/ImportInstall.lean)
extends the acquisition history at a previously unrooted unit and
carries the remaining capacity through the module mark.

[ImportLimit](proofs/Proofs/M4/ImportLimit.lean) and
[ImportOrigin](proofs/Proofs/M4/ImportOrigin.lean) cover the length
and aggregate refusals before a file is saved. After both checks,
[ImportAccept](proofs/Proofs/M4/ImportAccept.lean) relates the actual
UTF-16 copy and parse to the next unit, including an invalid document.
[Files.received](proofs/Proofs/M4/ImportReceived.lean) preserves the
source history and the order of requested URLs. The loader relays
diagnostics before checking the height of a valid document. Given a
successful site scan, space on the stack and a fitting placement,
[Placed.schedule](proofs/Proofs/M4/ImportScheduled.lean) puts the
child's visits before its completion and the caller's pending work.
[Imported.fetch](proofs/Proofs/M4/ImportFetch.lean) covers a fresh
registered target, including cancellation and fetch failure. It needs
a valid holder, indexed names and space for the actual response.
A failed fetch may intern a name. An accepted child may add tasks,
but doing so consumes a request slot.

[Imported.reuse](proofs/Proofs/M4/ImportReuse.lean) handles a hit on
a completed unit with an earlier splice. It needs a valid literal and
destination, room for the receipt and direct import, and an aggregate
limit below the saturating maximum. Refusal reports the cached weight
without changing the graph. Success charges that weight, installs the
root and records a cached splice. Inside a module each occurrence also
appends a direct import. Both paths preserve the file history and the
graph and stack reserves, and decrease the rank without another request.

[Imported.complete_unit](proofs/Proofs/M4/ImportFinish.lean) clears
the active slot and records the first splice of a rooted unit. A change
in the error count leaves it uncached. If the count is unchanged,
[Imported.resolve](proofs/Proofs/M4/ImportWeight.lean) charges the unit
and the union of its direct imports' recorded closures once per handle,
saturating the sum of their text lengths. Completion writes that closure
and weight, publishes the cache entry and links the parent. The proof
requires the live slot, first splice, literal and destination, and space
for the splice. The clean path also requires a vacant cache slot, no
other completed unit for this URL, recorded children and closure entries,
and source and parent capacity. Deriving these facts throughout the
loader loop remains open.

[Distinct completed units](proofs/Proofs/M4/ImportPayload.lean) use
distinct canonical resources when the name table identifies words.
Their total text length therefore fits under the caller's address-space
bound. Given exact closures of the completed children, the recorded unit,
a free URL, the file history and source capacity,
[resolved_closure](proofs/Proofs/M4/ImportTransitive.lean) proves that
the actual cache operation computes exactly the units reachable through
direct imports. Its saturated weight equals their ordinary sum. The
proof covers overlap, repeated imports and the initial unit itself.
[Closures](proofs/Proofs/M4/ImportClosed.lean) requires each direct
import to be complete and each completed source to store precisely
its reachable units and their total charge. Adding a fresh source,
installing its root and attaching a completed child to an unfinished
parent preserve these facts. Under the loader step hypotheses,
[close_unit and reuse_unit](proofs/Proofs/M4/ImportCompletion.lean)
carry them through the production completion and cache hit calls.
The loader loop must still establish those hypotheses, including
that each parent accepting a child is unfinished.

[ExactImports](proofs/Proofs/M4/ImportOccurrences.lean) compares each
source's direct imports with the splice log, retaining order and
multiplicity. [Publication and reuse](proofs/Proofs/M4/ImportReceipt.lean)
preserve this comparison. A failed completion still has a receipt.
Only a completed child adds a direct import. When the parent differs
from the child and has no earlier splice of its own,
[SpliceOrder.splice](proofs/Proofs/M4/ImportOrdering.lean) extends the
strict completion order, including for a cache hit. The order,
physical source addresses, direct lists and completed closures imply
`Imports`. Address and scheduling facts for the full loop remain open.

[Imported.execute](proofs/Proofs/M4/ImportLoop.lean)
proves termination of the actual loop given preservation and a
decreasing rank for each live step. Cancellation returns after the
pop.

[Imported.launch](proofs/Proofs/M4/ImportLaunch.lean) reserves
unused aggregate length and request slots after charging the
submitted source once. [Fetch.funds](proofs/Proofs/M4/ImportFunds.lean)
preserves space for every fresh request and a final recovery body.
[The parser and scan estimates](proofs/Proofs/M4/SourceNarrowRates.lean)
charge 380 slots per UTF-16 unit plus 296 per document. Together with
[Imported.narrow](proofs/Proofs/M4/ImportCeiling.lean) these rates
cover the full aggregate and request allowances on both target widths.
Using that reserve still requires the root graph and loader invariants.
[Imported.clean_start](proofs/Proofs/M4/ImportBoot.lean) composes
acquisition and recovery given that space, discovery and a
preserving, terminating walk. [Imported.without_sites](proofs/Proofs/M4/ImportWithout.lean)
needs no such aggregate reserve when the submitted root's scan
returns no sites.

[Each discovered waiting address](proofs/Proofs/M4/ImportLocations.lean)
comes from a clause whose body was read before the directive.
[Postponement](proofs/Proofs/M4/ImportPostpone.lean) adds at most
one pending record per encounter. Repeated encounters still run the
spelling check. When syntax blocks fetching, [the loader](proofs/Proofs/M4/ImportBlocked.lean)
can diagnose a missing or active target before stopping.
[The visit loop](proofs/Proofs/M4/ImportSilent.lean) terminates in both
cases using the remaining visits to bound the pending records.
Given successful discovery and either a syntax error or confinement
of directives to clauses, [acquisition](proofs/Proofs/M4/ImportSkipping.lean)
returns with no requests, sources or splices. [Initial lookup](proofs/Proofs/M4/ImportEntry.lean)
then returns the first queries and an empty promotion index or a
complete entry refusal. The rootless case needs no discovery.

[Discovery](proofs/Proofs/M4/DiscoverLoop.lean) terminates for a
[finite forest](proofs/Proofs/M4/DiscoverForest.lean) of occurrences
that fits the machine limit. Each stack task consumes an occurrence.
The count includes child cursors and charges repeated visits separately.
A dot cursor advances past the stored fallback without traversing it.
A directive stops descent and records exactly one site. The bound thus
covers both the work stack and the site vector. [The scan inputs](proofs/Proofs/M4/DiscoverInput.lean)
satisfy the address checks before adding the recovery slot.
[Discovery.quiet](proofs/Proofs/M4/DiscoverEntry.lean) uses these facts
in place of a successful scan premise.

[The storage bound](proofs/Proofs/M4/DiscoverCompact.lean)
counts the live slots separately from the steps. A cursor can use
one slot for a whole list. [An occurrence count](proofs/Proofs/M4/DiscoverCount.lean)
therefore suffices even when the number of scan steps exceeds a
machine word. The count must cover the roots and all the children
with their exact multiplicities. [Distinct addresses](proofs/Proofs/M4/DiscoverDistinct.lean)
are sufficient for the size bound. [Initial discovery](proofs/Proofs/M4/DiscoverSource.lean)
takes this count before the prelude and proves the size limit from
the parser bound. [Discovery.entry](proofs/Proofs/M4/DiscoverOrigin.lean)
reduces this count to distinct addresses among the root and the
incoming edges of reachable records on the lowered graph. Normalizing
`open A.B` can leave a disconnected dot pointing at the same receiver.
[Discovery.sufficient](proofs/Proofs/M4/DiscoverLinks.lean) counts
the edges of the reachable dot only.

For a new module, [Discovery.local_count](proofs/Proofs/M4/DiscoverSuffix.lean)
counts the fresh body and expression addresses if all reachable
addresses are fresh and the incoming edges satisfy the same condition.
[Discovery.region](proofs/Proofs/M4/DiscoverGrowth.lean) bounds the
size of that region by the parser charge for the actual response.
[The initial stack](proofs/Proofs/M4/DiscoverReserve.lean) reserves
the unspent aggregate allowance, a constant per remaining request
and one recovery slot.
[A fresh fetch](proofs/Proofs/M4/DiscoverAcquire.lean) preserves
the graph and work stack bounds and decreases the loader rank, given
the initial reserve, the inactive target and source table facts, the parser
and scan rates and the structural premises for each placed response.
[The completion task](proofs/Proofs/M4/DiscoverResponse.lean) uses
the slot freed by popping the visit. The admitted child's visits use
its own allocation allowance. Refusals, failures and cancellation
preserve the bound too. [Clean acquisition](proofs/Proofs/M4/DiscoverAcquire.lean)
now derives the initial scan and reserve under the source address
condition and price bounds. Establishing these structural premises
in general, the remaining walk invariant including reuse and splicing,
import closure and traversal of loaded programs still require proofs.

With no module table, [initial metering](proofs/Proofs/M4/SourceEnvelope.lean)
checks cancellation at zero before the source size. The byte envelope
is capped at 1,073,741,824. A node count above the effective bytes
divided by 32, or an edge count above the effective bytes divided by
8, triggers the source limit. [Cancellation](proofs/Proofs/M4/CancelledSource.lean)
and [excess size](proofs/Proofs/M4/SourceStops.lean) both reach a
returned analysis from the submitted units. The preflight result
survives. [The structure tables](proofs/Proofs/M4/IdleFacts.lean) cover
all bodies and expressions. Only the two prelude namespaces publish
names. [Selection](proofs/Proofs/M4/ReopenSelection.lean) initializes
native signatures with the external head and other bodies with absent
signatures when it reopens the system. [Stopped passes](proofs/Proofs/M4/StoppedPasses.lean)
restore the original sink before the final reports. Cancellation adds
no static-limit report. A source-size refusal adds one before any
structural report. Neither route admits, publishes or executes.

[Configured.outstanding](proofs/Proofs/M4/ActiveProgress.lean) proves
the remaining progress requirements equivalent to the original one.
They include active no-table inputs, regular inputs with a caller
table, selected bodies and the required support cases.

[Structural refusal](proofs/Proofs/M4/StructuralSource.lean) with no
caller table and a running meter now reaches the returned analysis
as well. The available prelude is settled, detection has no root to
visit, and the structural report is written to the restored sink.
The result has a recovery root and cannot execute.

[Requested clauses](proofs/Proofs/M4/RequestedClause.lean) require
successful admission and the exact first pending record of an entered
arm. This equivalence includes the family, ordinal and import site.
[No syntax root](proofs/Proofs/M4/RootlessResult.lean) rules out
requests with either loader configuration. Resource names can still
be interned. An initial meter failure reaches the returned analysis.
With a clear meter [resolution](proofs/Proofs/M4/RootlessResolve.lean)
visits the empty order, constructs and selects one empty unit, and
preserves the graph, meter, original notices and native signatures.
[The scope completion and validation checks](proofs/Proofs/M4/IdleValidation.lean)
also preserve their inputs on this path. [Exposure](proofs/Proofs/M4/IdleExposure.lean)
constructs empty requirements for every member. With no syntax root
[the integrated return](proofs/Proofs/M4/RootlessSource.lean) preserves
the syntax document, issues no requests and prevents execution.
[The exact history](proofs/Proofs/M4/RootlessReport.lean) needs one
spare parser count only for an additional static-limit notice. Every
oversized source has that room. [The public entry](proofs/Proofs/M4/RootlessRun.lean)
returns the diagnosed case without executing, including every slice
over 2,097,152 units.

[The progress decomposition](proofs/Proofs/M4/RootProgress.lean)
keeps scheduled no-table sources, regular table submissions with
roots, support witnesses and every eligible selection and host join.
[After loading](proofs/Proofs/M4/LoadedMeter.lean), an acquired graph
with valid edges completes on entry failure, including loader
cancellation. [Every completed rewrite](proofs/Proofs/M4/PassedEntry.lean)
passed both entry checks. [The shared progress and lookup proof](proofs/Proofs/M4/EntryProof.lean)
still requires acquisition with a caller table, the history for clean
syntax and edge bounds after imports. [Scheduled roots](proofs/Proofs/M4/ScheduledRoots.lean)
split into [five stages](proofs/Proofs/M4/SourceScheduleStages.lean).
[Entry](proofs/Proofs/M4/SourceScheduleOpening.lean) follows from the parser
actions. It constructs the actual initial scopes for both local and
imported roots. [The first table extension](proofs/Proofs/M4/SourceScheduleInitial.lean)
returns on this same analysis. Structural descent bounds Grace chains,
and the member slots and recorded occurrences bound insertions.
[Queue creation](proofs/Proofs/M4/SourceScheduledQueue.lean) respects the
scope order, including repeated offers. [Solver entry](proofs/Proofs/M4/SourceScheduleSolver.lean)
uses that extension in both layers. The sweep is required only after
both charges succeed. [Settlement](proofs/Proofs/M4/SourceScheduleSettle.lean)
needs the sweep, its guarded finish, and input ordering and
opening checks on the clean path. [Draining the queue](proofs/Proofs/M4/SourceScheduledProcess.lean)
uses the remaining work as a decreasing measure even when the queue
grows. [Each funded visit](proofs/Proofs/M4/SourceScheduleDrain.lean)
pays for the one waiting flag a read can clear.
[Listener registration and notification](proofs/Proofs/M4/SourceScheduleListeners.lean)
preserve readable rows and the queue capacity bound even if allocating a
registration fails. The bound of four storage units per key requires a
clean meter.
[Cycle passes](proofs/Proofs/M4/SourceScheduledCycles.lean) preserve
the supplied facts for all five paths when successors and updates
respect those facts. [Waking readers](proofs/Proofs/M4/SourceScheduleCycle.lean)
keeps the cursor, registration table and sum of queue entries and
clear flags. [The first round](proofs/Proofs/M4/SourceScheduledSettlement.lean)
meets these conditions from the actual entry. One invariant covers the
tables, the queue and all three layers through the first queue run and
its 14 cycle passes. In every state with that invariant,
[the marker pass](proofs/Proofs/M4/SourceScheduledSettlementMarkers.lean)
and [rescheduling](proofs/Proofs/M4/SourceScheduledSettlementReschedule.lean)
preserve it. [The whole loop](proofs/Proofs/M4/SourceReachedSettlement.lean),
with branch agreement and its finish, returns from the same entry.
Every name that a read stores is an interned word, and the Grace marks
above the reads of one scope fit into a counter. Every open target of a
body is one of its recorded expressions, except perhaps one, because no
[row, operand or open list](proofs/Proofs/M4/SourceScheduledResolutionAsideReached.lean)
of a parsed document takes the name after a dot as a value. So
[settlement returns](proofs/Proofs/M4/SourceScheduledResolution.lean)
on 64 bit without a premise, with the ordering and opening checks on the
clean path. On 32 bit it also uses two bounds that are proved below. The
first charge leaves room for the waits of agreement, and a scope has few
dots that store the same fallback name. [Resolution](proofs/Proofs/M4/SourceScheduleResolve.lean) makes
nine calls in turn. Each has a statement of its own on the values that
the earlier calls returned. Diagnostic detection preserves an existing
failure. When the meter was clear, the returned meter can record the
first evidence limit after a finished rewrite. [The recorded prefix](proofs/Proofs/M4/SourceRecordingSolved.lean)
recovers the earlier stages from a clear result.
[The argument builder](proofs/Proofs/M4/SourceScheduledRewritingWalks.lean)
bounds its source index, its index of ordinary names and its key length
by the number of supplies. [The occurrence proof](proofs/Proofs/M4/Consume.lean)
accounts for allocation after the call and receiver have been built.
[Detection and rewriting](proofs/Proofs/M4/SourceScheduledRewriting.lean)
return. A detection adds at most two expressions for each recorded one
and is proved under the same two bounds as settlement. The rewrite is
proved on 64 bit. It needs a finished selection that holds valid
addresses, adds a bounded number of parameter lists and orders only
bodies of the scope order. Signature selection is the longest call. Its
[two passes over the bodies](proofs/Proofs/M4/SourceChoosingClose.lean)
and the [order of its units](proofs/Proofs/M4/SourceChoosingOrders.lean)
return when the tables hold valid addresses and the detected rows are
finite trees of bounded total size. The first adds at most four reads for
each place of these trees, the second none. The [domain of a unit](proofs/Proofs/M4/SourceChoosingEdges.lean),
its [groups](proofs/Proofs/M4/SourceChoosingGroups.lean), the
[links between their regions](proofs/Proofs/M4/SourceChoosingLinks.lean)
and the [collected regions](proofs/Proofs/M4/SourceChoosingZones.lean)
also exist when the equations hold valid addresses and their reads fit
into the address space. A unit is solved on a program that only gets
[new parameter lists](proofs/Proofs/M4/SourceChoosingLists.lean), which
changes none of these facts. A list keeps
[its walk](proofs/Proofs/M4/SourceChoosingWeights.lean) while newer lists
are still open. [Every classification and the search over classes](proofs/Proofs/M4/SourceRounds.lean)
return on such a program for every meter. Their
[composition of lists](proofs/Proofs/M4/SourceChoosingComposing.lean) adds
each name and each stored group at most once, and their
[comparison of two lists](proofs/Proofs/M4/SourceChoosingComparing.lean)
finishes an item in each turn. [Every program that detection leaves](proofs/Proofs/M4/SourceSettling.lean)
after a clean settlement has these facts: the scope builder records each
loaded expression for one body only, so the detected rows are finite
trees of bounded total size. An operation then [gives each inferred body its equation and chooses its units in turn](proofs/Proofs/M4/SourceSelecting.lean).
Both parts return for every meter and keep stored answers.
[Selection and recovery](proofs/Proofs/M4/SourceReplayingOperation.lean)
now use the regenerated kernel. The input must satisfy `Awaited`. From
an empty selection, the [grouping proof](proofs/Proofs/M4/SourceRooting.lean)
supplies the facts about recursive groups. A finished selection has a
clear meter and no interruption. An interruption leaves a failed meter
and an unfinished selection. The [closing steps, plans and marks](proofs/Proofs/M4/SourceSealing.lean)
finish for every meter. The [selection of a parsed program](proofs/Proofs/M4/SourceReplayingStages.lean)
starts from this same empty selection. [The work cap](proofs/Proofs/M4/SourceExposing.lean)
leaves room for settlement. On a 32-bit target
[settlement](proofs/Proofs/M4/SourceScheduledResolutionSettle.lean)
also requires that at most six dots of an ordered level share a fallback.
[A parsed program](proofs/Proofs/M4/SourceSharedFallbacks.lean) has at
most one. Every copy of a dot keeps the receiver of the parsed dot, also
in a corrected open target. Two dots with the same fallback would
therefore hold the same receiver, but an expression in use has one holder.
[The source guard](proofs/Proofs/M4/SourceGraphBounds.lean) counts each row
container twice, including empty containers. A clean settlement therefore
starts with at most 134,217,728 containers. The host meter keeps its own
node and link counts.

[Resolution](proofs/Proofs/M4/SourceMeteredResolution.lean) now uses the
regenerated kernel throughout. [Selection and recovery](proofs/Proofs/M4/SourceReplayingAssured.lean)
supply [the limits for rewriting](proofs/Proofs/M4/SourceReplayingSuffices.lean).
[The rewrite](proofs/Proofs/M4/SourceRenewing.lean) returns for every meter
under those bounds. Even after a stop
[the reports can read what it leaves](proofs/Proofs/M4/SourceReplayingPrinted.lean).
[Saving the headers of waiting clauses](proofs/Proofs/M4/SourceScheduledReports.lean)
needs no further premise. [Settlement](proofs/Proofs/M4/SourceLocating.lean)
and [detection](proofs/Proofs/M4/SourceReplayingHandles.lean) give the
address facts used by reporting. [Diagnostic detection](proofs/Proofs/M4/SourceGainingReports.lean)
receives the meter returned by the rewrite. It preserves any earlier
failure and can record the first work or storage failure. A stopped
search cannot establish a positive answer.

[Validation and classification](proofs/Proofs/M4/SourceMeteredChecks.lean)
read a resolution with a clear final meter. The proof recovers the actual
selection and rewrite and bounds the import table, even when reporting
was skipped. [Counting each bound name once per list](proofs/Proofs/M4/SourceKeepingNames.lean)
suffices for [scope completion](proofs/Proofs/M4/SourceKeepingCovering.lean)
after identification. [Checking exposure](proofs/Proofs/M4/SourceCollecting.lean)
uses the metered collection and clause reader. A reader can return
incomplete evidence only with a failed operation meter.
On a 64-bit target `source_metered_stages_wide` proves that resolution,
validation and classification return. On 32 bits the fallback bound
above suffices for resolution. Validation and classification still need
[the space for parameter lists and captures](proofs/Proofs/M4/SourceKeepingStates.lean)
as a premise. The [list bound on 64 bits](proofs/Proofs/M4/SourceKeepingLists.lean)
uses the addresses of the resolved program.
A [reader edge](proofs/Proofs/M4/SourceScheduledChecksGrow.lean) pays one
unit of work before it adds the reader. A refused edge changes only the
clock. A [row](proofs/Proofs/M4/SourceScheduledReadingsWalks.lean) that is
new at its site pays one unit per item before any item is queued. A
refused row queues nothing and a repeated row is free. Visits to members,
arms and rows change only the clock of the path state, so that state is
unchanged if its clock is. [The exact charge](proofs/Proofs/M4/SourceExposureCharges.lean)
keeps an earlier failure. Otherwise it records the work limit if the
charge does not fit and a cancellation if one is due.
[One edge](proofs/Proofs/M4/SourceEdgeExhaustion.lean) and
[one row](proofs/Proofs/M4/SourceRowExhaustion.lean) without any work left
refute the former statements, in which the clock never changed.
[Publication](proofs/Proofs/M4/SourceScheduleSaves.lean) checks an eligible
root before recording fresh regions. [The admission proof](proofs/Proofs/M4/SourceScheduleBlock.lean)
uses storage bounds on the graph with its new root expression.
[The declaration scan](proofs/Proofs/M4/SourceSchedulePrefix.lean) needs
no prior verdict. A structural refusal ends the check before the scan,
and a declaration conflict or duplicate ends it before validation.
[Recording a fresh region](proofs/Proofs/M4/SourceScheduleAccess.lean)
needs interval bounds and valid addresses. The summary and operand reads
apply only to owners in fresh, unblocked regions.
[Validation of the new root](proofs/Proofs/M4/SourceSchedulePending.lean)
returns after clean declaration checks. [The region table](proofs/Proofs/M4/SourceCollectionRegions.lean)
is built or its charge fails. [The walk](proofs/Proofs/M4/SourceWalkReturns.lean)
ends at a refusal or with an empty stack, also while clauses still wait
for their modules. [One set of storage bounds](proofs/Proofs/M4/SourceScheduleBounds.lean)
serves the return proof and the verdict. [Identification](proofs/Proofs/M4/SourceScheduleStamp.lean)
preserves these bounds, so they are needed only on a
[completed rewrite](proofs/Proofs/M4/SourceScheduleSegment.lean).
[The combined proof](proofs/Proofs/M4/SourceScheduleApplications.lean)
gives the scheduled roots, totality and the source verdict together.
It still needs the interval and address facts above, the storage
bound after a completed rewrite and the 32-bit space for lists. The
[resolution trace](proofs/Proofs/M4/ResolutionTrace.lean) keeps the meter
of a complete rewrite apart from the meter after its reports.
[Reporting can exhaust the meter](proofs/Proofs/M4/ReportExhaustion.lean),
so a proof may take the final meter for that of the rewrite only after it
has shown that the final meter is clear.
[Installation](proofs/Proofs/M4/Install.lean) of the names that the
patterns of an owner bind charges once for each missing name. It installs
all of them if the storage allows. Otherwise the table gains
[exactly the names paid for](proofs/Proofs/M4/InstallExhaustion.lean)
before the first refusal. Earlier bindings stay as they are.
[Execution after preparation](proofs/Proofs/M4/RunPlan.lean) follows
from the actual parser and the historical projection. [The projection](proofs/Proofs/M4/ProjectionPlan.lean) checks the
actual published root, operands, callee and binding. [Production
coverage](proofs/Proofs/M4/ProductionEntry.lean) still requires scheduled
progress, the admission address bounds, source places for ready roots
through 4,096 units and agreement on the historical fragment.
[Fragment entrance](proofs/Proofs/M4/FragmentEntrance.lean) derives
the original graph. The [parser width bound](proofs/Proofs/M4/SourceSheetWidths.lean)
counts all entries of the raw bundles and comparison lists, including
scratch space. For an M2 input the total is at most the UTF-16 source
length, even when recovery fills a missing argument after a comma.
[Acquisition](proofs/Proofs/M4/SourceSheetSpace.lean) preserves those
widths and bounds the extra storage for declarations, the prelude and
the recovery body. Together these bounds [discharge the initial size
check](proofs/Proofs/M4/SourceSheetBudget.lean) for a clean worksheet.
[Admission and elaboration](proofs/Proofs/M4/SourceSheetPrograms.lean)
also require the worksheet to survive resolution. The general
`Resolving` premise permits erasing the auxiliary graph's spelling
table. In [a checked example](proofs/Proofs/M4/SourceSheetResolutionExample.lean),
`F(x)=x` followed by `F(true)` is admitted but the auxiliary graph
then lacks the word for `x`. The [dictionary equivalence](proofs/Proofs/M4/SourceSheetResolutionDictionary.lean)
separates this requirement from the result on the loaded graph.
The original lowering supplies every parameter spelling. The
[proof using that lowering](proofs/Proofs/M4/SourceSheetResolution.lean)
keeps the original fragment goal.

For a worksheet, the [solver loop](proofs/Proofs/M4/SourceSheetAnswersRounds.lean)
returns complete summaries for every entered level if the meter is clear.
The first queue step visits the root. Cycles, rescheduling and marker
retention preserve completion. The [parser](proofs/Proofs/M4/SourceSheetAnswersParser.lean)
bounds the number of distinct call targets, including in recovery.
[Lowering](proofs/Proofs/M4/SourceSheetAnswersLower.lean) preserves that
bound for targets which read a name. The [visited targets](proofs/Proofs/M4/SourceSheetAnswersCoverage.lean)
exhaust those reads. With the stated reserve, the [final table](proofs/Proofs/M4/SourceSheetAnswers.lean)
resolves the callee to the root declaration and a captured parameter
to its own body, even when both names have the same spelling.

Resolution still requires detection, the single unit and replay,
rewriting, the two diagnostic passes and bounds on the three stages of work.
Those bounds also supply the reserve for [exposure and read checking](proofs/Proofs/M4/SourceSheetExposure.lean).
Even without it, the returned read check preserves the validated report.
[Validation](proofs/Proofs/M4/SourceSheetProgramsChecked.lean) and
[the admission verdict](proofs/Proofs/M4/SourceSheetProgramsAccept.lean)
are proved under those premises. Totality supplies the returned
analysis on all inputs, including diagnosed ones. Under fragment agreement,
[the padded identity](proofs/Proofs/M4/IdentityBoundary.lean) delivers
true at 4,095 and 4,096 units. Its one body event and one demand
are [proved for the prepared call](proofs/Proofs/M4/IdentityBelow.lean).
At 4,097 units the exact admission and ready gate are still required.
A binding refusal cannot meet the length observation.

For every normal submission without a parsed root,
[lookup](proofs/Proofs/M4/RootlessLookup.lean) and
[signature construction](proofs/Proofs/M4/RootlessSignature.lean) now
include both module configurations and both initial meter outcomes.
Retained expressions still have to satisfy the role queries. [Grace
operands](proofs/Proofs/M4/GraceOrder.lean) point strictly backward.
[Lookup on an active root](proofs/Proofs/M4/RootedLookup.lean) still
requires acquisition for loaded inputs and the actual scope and
lookup records. [The scan bound](proofs/Proofs/M4/SettledTables.lean)
suffices under the table and lexical rank invariants.
[The provider answers](proofs/Proofs/M4/SourceAnswering.lean) follow
from the actual solver and the publication of its answers. Lookup and
access construction now follow from totality. Signature construction also
requires [rooted signatures](proofs/Proofs/M4/RootedSignatures.lean).
For a completed rewrite, [readiness and the plans of every
equation](proofs/Proofs/M4/SourceFinalPlans.lean) follow from the
returned resolution. The [query witnesses](proofs/Proofs/M4/SourceFinalSurvey.lean)
also follow from this resolution. Every such witness satisfies the
[written survey](proofs/Proofs/M4/SourceWrittenSurvey.lean) for its
injective spelling. This covers written functions and branch bodies
with the stated region, assignment and recovery guards. The proof
[recovers the order](proofs/Proofs/M4/SourceWrittenSurveyOrder.lean)
even for a body with no rows. [Repeated visits](proofs/Proofs/M4/SourceWrittenSurveyAgreement.lean)
agree on the role of each position. The
[transport proof](proofs/Proofs/M4/SourceWrittenSurveyTransfer.lean)
uses the same role inputs before and after the rewrite.

Those signatures and totality remain open. The concrete programs of
these goals [are proved](#example-programs-run-in-the-lean-kernel).

For `A=if` the solver records a callable read. The alias stores its
target separately and has no physical output after rewriting.
Computing the role with the empty list would yield a value read.
The [survey](proofs/Relations/M4/Completion.lean) checks the empty
list and the target address. It traces the sole original output
through detection and rewriting, then passes the singleton target to
the same role calculation. Assignment rows stay in their written
order. Other definitions keep using the physical list.

[Running the source](proofs/Proofs/M4/SourceAliasRun.lean) proves
both surveys on its resolved graph and admission on the public
route. The [dotted case](proofs/Proofs/M4/SourceAliasMoved.lean)
starts at node 2, reaches node 7 during detection and finishes at
node 8. The [runner](proofs/Proofs/M4/SourceRunsCopies.lean) proves
the source clamp preserves the work limit in these examples on
both word sizes. Its arithmetic covers the 64-bit vote weights.

[An alias trace](proofs/Proofs/M4/SourceAliasTrace.lean) follows both
publications and the alias step. It recovers the single original
output even when [assignments](proofs/Proofs/M4/SourceAliasOutputs.lean)
separate written rows. [Both passes](proofs/Proofs/M4/SourceAliasHolders.lean)
can replace a holder's rows without changing the owner's output.
The [role pass](proofs/Proofs/M4/SourceAliasLoop.lean)
supplies the recorded row and its writes under the reading, answer
and budget premises. When a node occurs more than once, the last
write supplies its role and callee if all visits agree on the role
and the lookup inputs survive.

[The equation survey](proofs/Proofs/M4/SourceAliasEquations.lean)
follows from these traces together with the empty row, the address
bounds, the consumer walks and the assembled eager reads. Constructing
these inputs for every resolution remains open.

[Lexical rank](proofs/Proofs/M4/OriginRank.lean) now follows from
scope construction. [The settlement trace](proofs/Proofs/M4/SettlementActions.lean)
distinguishes exclusions from promotions. [Publication](proofs/Proofs/M4/RankedScope.lean)
retains the parent chain and the declaration index even when
preflight refuses the rewritten graph. [Active lookup](proofs/Proofs/M4/ActiveIndexes.lean)
uses the [structural census](proofs/Proofs/M4/ExtentKeys.lean).
[Settlement](proofs/Proofs/M4/SolverKeys.lean) preserves the summary
count and the physical indexes through cycle detection, agreement,
meter stops and recovery. [The resulting lookup proof](proofs/Proofs/M4/ActiveKeys.lean)
still requires traversal space. [A provider scan](proofs/Proofs/M4/PostedResult.lean)
adds precisely the pairs on its new list to the existing index.
[Actual submissions](proofs/Proofs/M4/PostedSource.lean) have distinct
keys in each list and a posting for every listed key. The solver
preserves the declaration vectors built by the first census.
[Source acquisition](proofs/Proofs/M4/MemberSource.lean) preserves
distinct member slots in each body, even through module splices.
[The census](proofs/Proofs/M4/DeclaredTable.lean) includes every body
with a visible declaration once per spelling. This includes a public
member preceded by a private member of the same name.
[Remaining provider work](proofs/Proofs/M4/DeclaredLookup.lean)
includes the converse for earlier postings and the validity of
retained answers.
Given source lookup and its two
[proved examples](proofs/Proofs/M4/SourceRunsAccess.lean),
[physical placement](proofs/Proofs/M4/AccessByLookup.lean) still needs
the deconstruction records on eligible roots that contain a holder.

[Aggregate rejection](proofs/Proofs/M4/AggregateProgress.lean) proves
that every configured root over its aggregate allowance within the
source-size limit returns the required early refusal. This includes a
zero diagnostic cap and cancellation. The proof uses the empty raw tree,
the complete native installer, the actual empty-root module walk, both
prelude levels and the diagnostic sink. It discharges this part of
`Configured.Total` without any input-table or parser precondition.

### Scope and exposure construction after the merge

[Lowering.append_keep](proofs/Proofs/M4/Lowering.lean) preserves every old
row and pattern slot when appending a document within the existing storage
bounds. [Acquired.reserved](proofs/Proofs/M4/PreludeOrigin.lean) transports
the two empty zero slots through the acquisition history. Given the actual
acquisition image, the storage and caller bounds then give the prelude's
outer levels.
The [root position](proofs/Proofs/M4/AcquiredRoot.lean) precedes those two
levels. Deriving the complete acquisition history and traversal bounds
from arbitrary submitted text remains open.

[Ownership.queries](proofs/Proofs/M4/OriginQueries.lean) uses the returned
scope builder and the initial graph bounds. It derives the directory and
the entire ownership trace through pending inspection, then compares every
addressed name and both lookup modes under any injective spelling with
`KatLang.selectOwnedDeclaration`. The rank comes from the traversal.
[Applied.receipt](proofs/Proofs/M4/SelectionReceipt.lean) follows every
returned source analysis below the aggregate refusal threshold through
resolution. A complete rewrite used settled facts and a finished selection
with an unblocked eager region. This includes later refusals.
[The closing pass](proofs/Proofs/M4/SourceWrittenSurveyResult.lean)
supplies the recorded reads of closed bodies on these returns.

[Access.records](proofs/Proofs/M4/AccessRecords.lean) derives the layout,
root body and all stored row order and name claims of `AccessConstruction`
on returned eligible source with a root. [Access.lineage](proofs/Proofs/M4/AccessLineage.lean)
follows the original levels and sites through settlement and completion for
every returned admission verdict. Additional slots start vacant. The
[traversal](proofs/Proofs/M4/HolderSites.lean) records both the lexical owner
and the physical container of a hoisted assignment. [Physical placement](proofs/Proofs/M4/AccessSource.lean) reduces the
forest claim to the acquired graph. [Resolution](proofs/Proofs/M4/ResolutionPlacement.lean)
preserves every member, spelling, host level and original declaration
field used in this argument, including assignment and module tags. A
new identity can differ from the written identity. [Acquisition](proofs/Proofs/M4/MemberSource.lean)
starts with no host levels. Every key in an algorithm's property list
points back to that owner, including after a module replaces a property's
body. [Publication](proofs/Proofs/M4/MemberPublication.lean) retains both
facts for every admission verdict. The initial traversal bound and the
placement and unique writers of holders still need proof from the source,
as does totality.

### The two walks at source admission

[The structural walk](proofs/Proofs/M4/HostReach.lean) needs the addresses
of all children. A retained Grace node has one child and a recovery hole
has none. Preflight can inspect pending bodies. The original host theorems
still use their own stricter input conditions. [The source entry](proofs/Proofs/M4/AdmissionRecords.lean)
derives the final wrapper, empty access slice, absence of host levels,
member destinations and validity of listed keys on the returned graph.

[The decision proof](proofs/Proofs/M4/AdmissionAnalysis.lean) derives
the structural refusal under the remaining address and size bounds.
On a structural pass it constructs the filtered declaration network.
[The source walk](proofs/Proofs/M4/SourceDeclOrder.lean) follows the
actual child reads in a returned declaration scan. It marks a pending
body and skips its children. A child shared with a live path can still
be reached there. The absence of host levels and the parent bound rule
out an extra visit through a pending body's parent.

[Filtering the tour](proofs/Proofs/M4/ActiveNetwork.lean) keeps the
order of first visits. The proof gives the exact written declarations,
the equivalence between a clear repeated flag and distinct identities,
and the first same-level duplicate. [Composition](proofs/Proofs/M4/AdmissionSequence.lean)
supplies `Stages.order` to [the original decision](proofs/Proofs/M4/AdmissionCoverage.lean).

[The postorder proof](proofs/Proofs/M4/SourceSequence.lean) connects the
same scan to the actual comparison pass. Its postorder log contains
exactly the active parts in the first-encounter log. Each child finishes
before its owner. [When identities are distinct](proofs/Proofs/M4/SourceDistinct.lean),
the kernel skips the comparison table. Earlier addresses of each sort
still give labels that agree exactly on equal fields. This establishes
the absence of a conflict without assuming that an unused allocation
would have succeeded.

[A returned table insertion](proofs/Proofs/M4/SourceTracker.lean) preserves
earlier labels and their fields. [The returned visit](proofs/Proofs/M4/SourceKeyVisit.lean)
determines the exact words and numeric records of each class. A family
includes the identity and wiring of a pending arm without requiring its
body to have a class. [The fill loop](proofs/Proofs/M4/SourceKeyFill.lean)
retains these classes for the [written occurrences](proofs/Proofs/M4/SourceOccurrences.lean)
in encounter order. The proof uses successful reads and writes directly,
without a separate bound on the size of the keys.

[The comparison](proofs/Proofs/M4/SourceFirstConflict.lean) gives the
first conflicting field for repeated identities and covers the skipped
comparison when identities are distinct. [Composition](proofs/Proofs/M4/SourceChecks.lean)
supplies `Checks.inventory` on the same scan.

[The active alias index](proofs/Proofs/M4/SourceAliasIndex.lean) is
aligned on every returned declaration scan under those graph premises.
It contains exactly the submitted bodies that declare the first name
of a submitted alias target. The two bodies can differ. The walk records
heads on entry and tests declarations after all heads are known, so a
later alias can select an earlier declaration. Only argumentless dot
receivers continue the search for a leading read.

[The validator](proofs/Proofs/M4/SourceSelection.lean) can use the actual
index lookup on every handle. Its marks agree with `HostRules.Listed` in
both directions. For those marks `Validated` is equivalent to the separate
`Judges` result. This supplies selection in `Checks.rules`. Proving the
walk's verdict for general source graphs remains open.

[Retained paths](proofs/Proofs/M4/SourceKeptPath.lean) contain only
marked handles. This holds initially on the empty path and is preserved
by each child step, a module reset and a region cut. It also survives
[alias traversal and context extension](proofs/Proofs/M4/SourcePathStep.lean),
including an extension that stops at an allocation limit. The marks
therefore witness submission for every retained owner. An arbitrary
path code by itself makes no such guarantee.

[The shared index](proofs/Proofs/M4/SourceSharing.lean) counts the root
and all incoming positions from reached parents. The unfiltered marks
include any pending body reached twice. For every available part the
count agrees with the selected graph. This preserves a shared child
when a second path reaches it outside a pending body.

[The scan length](proofs/Proofs/M4/SourceScanBound.lean) is bounded by the
graph's part count, including with pending clauses. If no body is pending,
[the postorder](proofs/Proofs/M4/SourceDirectTable.lean) gives a table
for [the host validation walk](proofs/Proofs/M4/SourceDirectDecision.lean)
under the capacity bounds on parts, member occurrences and names.
The resulting decision records the exact marks of the active index.

[The host stop condition](proofs/Proofs/M4/SourceStopTable.lean) for a block
wrapper requires an exhausted meter and a table containing that root.
Without such a table the universal `DataRoot` condition holds vacuously
and `PlainResult` would have to supply one. Every table requires every
body in the graph to be nonpending.

The [source regression](katlang-kernel/tests/work.rs) has a waiting clause,
296 nested levels and 67 pairs of aliases. The front end completes with
no errors and one pending body. Validation reaches the work cap of
3,008,512. Removing one level or one alias pair admits the program.
This is a native regression. The earlier unfiltered requirement would
exclude this result. The [pending limit case](proofs/Relations/M4/PendingValidation.lean)
requires a pending body, structural success on the full graph, the absence
of a declaration conflict or duplicate on the selected graph, the actual
returned scan and the failure of the production validation clock.
[The unchanged cases](proofs/Proofs/M4/SourcePendingVerdict.lean) include
every non-limit verdict and every graph without pending bodies. The
host stop condition and both of its additional guarantees remain intact.

[The validation meter](proofs/Proofs/M4/SourceRegionTrace.lean) starts
from graph size and pays for the region scan over the actual postorder.
The proof reads the unfiltered child lists. A stop before the first
frame yields the exact limit and charge trace. Otherwise the graph
fits the initial node and link limits and the region scan returns with
a clean meter. [The validator loop](proofs/Proofs/M4/SourceLoopCharges.lean)
preserves the account through the first-visit probe, entry and child
steps, given the meter advance for an alias check. The returned meter
must record the same reason as the limit verdict. An outer successful
return from the validator alone says nothing about that meter.

[The actual entry](proofs/Proofs/M4/SourceValidationEntry.lean) of a
non-limit validation has a clean meter after building regions, a fresh
catalog, live contexts and the single root frame. Its returned meter
is clean too. For a graph with a pending body,
[pending_checks_iff](proofs/Proofs/M4/SourcePendingChecks.lean) separates
the absence of limits from the judgment on this walk. After preflight
and both naming checks, [source_threshold](proofs/Proofs/M4/SourceMeterThreshold.lean)
forces the source-size limit above 33,554,432 node units or 134,217,728
link units in the final graph, including its wrapper.
[wrapper_boundary](proofs/Proofs/M4/SourceWrapperUnits.lean) proves
that the wrapper adds one of each. A graph at either threshold and
within the other cap fits a standard meter just before wrapping and
fails the same size check afterward. For a pending publication that
passes preflight and both naming checks with bounded physical child
lists, [pending_headroom](proofs/Proofs/M4/SourceHeadroom.lean) shows
that excluding limits requires strict inequalities before wrapping.
[parameter_budget and operation_links](proofs/Proofs/M4/SourceLinkBudget.lean)
show why caller storage alone cannot provide this margin. With no
resources, a single host operation can satisfy the caller bound with
up to 134,217,728 one-letter parameters. Its registered parameter
list contributes one link per position, including repeated names.
This proves an input bound and a catalogue count. It leaves open
whether the remaining passes can publish a graph at the threshold.
[PendingSafe](proofs/Proofs/M4/SourcePendingLimits.lean) excludes a
limit on a graph with any pending body. The equivalence there concerns
the historical obligation `SourceOutcomes SourceDecision`. Its converse
requires configured totality, source graph bounds, capacity for the
unfiltered case and the clean walk judgment for pending graphs.

[The first-visit probe](proofs/Proofs/M4/HostMemo.lean) needs the sharing
mark and postorder membership of the part it visits. The host theorem
continues to derive them from the full survey. For a reached part on
the selected source network, [probe_at](proofs/Proofs/M4/SourceProbe.lean)
obtains both from the actual source scan.

[The member index](proofs/Proofs/M4/SourceMemberIndex.lean) is aligned.
For each submitted owner and each name, a miss agrees with absence.
A hit supplies a member handle whose record points to the body of the
first matching declaration. The active alias marks and the duplicate
diagnostic are independent of this lookup result. [The source region lookup](proofs/Proofs/M4/SourceRegionMembers.lean)
uses those rows pointwise for a submitted path. A path retained by the
actual alias marks is submitted, and cutting it preserves that property.
The first-visit probe then keeps its work and storage bounds given the
live state, path code, region storage, width and free-name agreement.

[Region construction](proofs/Proofs/M4/SourceRegionRows.lean) visits the
actual postorder. On a recorded prefix, [a child skipped by the declaration
scan](proofs/Proofs/M4/SourceRegionChildren.lean) reads slot zero. Discarding
those children preserves the set of free-name inputs. On a clean
validator entry the returned table has valid storage and every reached
part has exactly its external names. [The record write](proofs/Proofs/M4/SourceRegionPut.lean)
uses space from the actual prefix and handles module and parent resets.
[The collector step](proofs/Proofs/M4/SourceRegionCollectors.lean)
uses the same member index for the part's own level.
[source_region_collectors](proofs/Proofs/M4/SourceRegionGather.lean)
proves both returned operations. A body [seeds the union](proofs/Proofs/M4/SourceRegionGatherNames.lean)
with its alias dependency when required. [The union](proofs/Proofs/M4/SourceRegionGatherUnion.lean)
reads all physical children and joins each place once, even across
intervening children. A non-body reuses slot zero or the only nonzero
place unless distinct nonzero places require a union. Previous rows,
meter advancement and the origin of each stored name are preserved.
The exact characterization of visible inputs requires a clean meter.

[The source wrapper](proofs/Proofs/M4/SourceWrapperTurn.lean) enters on
an empty catalog. A clean final meter excludes a failed probe, so the
first visit schedules the wrapper's children. [The walk reduction](proofs/Proofs/M4/SourceWalkContinuation.lean)
uses the actual resulting state and catalog. The catalog can contain
only the wrapper itself. [Its single child](proofs/Proofs/M4/SourceWrapperChild.lean)
is scheduled even for a pending root. Resumption at index one ends
the walk. For an available body, [a smaller height](proofs/Proofs/M4/SourceWrapperHeight.lean)
excludes the unfinished wrapper as a prior visit. [walk_from_body](proofs/Proofs/M4/SourceBodyVisit.lean)
handles the pending case. [walk_with_collectors](proofs/Proofs/M4/SourceGatheredWalk.lean)
supplies the collector proof and leaves the original continuation.
The body reduction then needs only a visit of the nonpending body. It assumes no global sharing
property for pending bodies.

[VisitNames](proofs/Proofs/M4/SourceVisitNames.lean) connects the
actual active marks and selected free names to the physical walk.
A child with a free name has a selected edge. Every local declaration
that hides a needed head belongs to a retained level.
[VisitNames.reuse](proofs/Proofs/M4/SourceVisitReuse.lean) transports a
passing visit to a matching region across members and dotted paths.
The [ordered rewrite](proofs/Proofs/M4/SourceAliasAvailability.lean)
keeps alias definitions available given the pending branch and summary
facts at its input. [Stamping and wrapping](proofs/Proofs/M4/SourceRewriteWalk.lean)
preserve this property. The defining body can differ from its target.

[The initial table](proofs/Proofs/M4/SourceBranchInitial.lean) has no
row and a calculation link for each branch. The [last ordering
pass](proofs/Proofs/M4/SourceBranchOrder.lean) preserves those two fields.
[The solver proof](proofs/Proofs/M4/SourceBranchRounds.lean) preserves
them through [the primary layer](proofs/Proofs/M4/SourceLayerBranches.lean),
cycles, agreement, marker retention and [final projection and
recovery](proofs/Proofs/M4/SourceFinalBranches.lean). A link edit during
transport needs a row. A recovery edit needs a pending link. Neither
can replace the branch's calculation link. [Signature selection](proofs/Proofs/M4/SignaturePlacement.lean)
preserves every body's kind and pending flag.
[Discovery](proofs/Proofs/M4/SourceDiscoveryArms.lean)
gives an arm of a conditional family for each waiting site, even when
the clause handle is inherited. An ordinary written function stores
its own arm, but its body scan never enters the clause loop. [A delayed visit](proofs/Proofs/M4/SourceBranchVisit.lean)
preserves the branch facts for pending bodies and queued sites.
[Lowering](proofs/Proofs/M4/SourceBranchOwners.lean) gives each new
conditional arm an allocated branch body. [Assignment lowering](proofs/Proofs/M4/SourceAssignmentBranches.lean)
preserves every existing kind and arm vector. New slots start with a
clear pending flag in [document append](proofs/Proofs/M4/SourceAppendPending.lean)
and [prelude installation](proofs/Proofs/M4/SourcePreludeBranches.lean).
[The initial graph](proofs/Proofs/M4/SourceBranchStart.lean) therefore
has a branch at every conditional arm address. The [queue](proofs/Proofs/M4/SourceBranchQueue.lean)
retains that address through later appends and splices, and
[marking](proofs/Proofs/M4/SourceBranchMarks.lean) preserves it when
a visit postpones a clause. [Detection](proofs/Proofs/M4/SourceDetectedBranches.lean)
preserves the kind and pending flag in every slot, including slots outside
the scope order. [The rewrite input proof](proofs/Proofs/M4/SourceSettledRewrite.lean)
uses that equality to read the solver summary at the pending body's
original handle.

[visit_entry](proofs/Proofs/M4/SourceVisitEntry.lean) enters a selected
part. Its [catalog lookup](proofs/Proofs/M4/SourceVisitLookup.lean)
takes account of a module reset before reusing or recording a key.
Expressions clear the label and output bundles retain it. On a fresh
algorithm visit, [AlgorithmChecks](proofs/Proofs/M4/SourceVisitBody.lean)
requires the head and alias verdict, the extended chain and the
corresponding meter and storage invariants. [The algorithm step](proofs/Proofs/M4/SourceAlgorithmChecks.lean)
uses the [physical child order](proofs/Proofs/M4/SourcePhysicalOrder.lean)
for head and pattern checks, including skipped clauses, and
[the selected alias path](proofs/Proofs/M4/SourceAlgorithmField.lean)
for member lookups. Pending bodies have a separate entry proof.

[walk_with_algorithms](proofs/Proofs/M4/SourceGatheredWalk.lean)
applies the [traversal proof](proofs/Proofs/M4/SourceWalkLocal.lean)
to the proved collectors. [The source reduction](proofs/Proofs/M4/SourceTargetCoverage.lean)
uses the algorithm step and the alias definition proof. Its premises
include totality, address and storage bounds, a strict name bound in
the pending case, the alias charge trace and the facts before rewrite.
[The alias proof](proofs/Proofs/M4/SourceAliasCharges.lean) follows
work and allocation in lookup, receiver traversal and alias chasing.
[coverage_from_selection](proofs/Proofs/M4/SourceChargedCoverage.lean)
discharges the charge premise on every returned check.
[coverage_from_acquisition](proofs/Proofs/M4/SourceWaitingCoverage.lean)
reduces the rewrite premise to the branch kind of pending bodies in the
acquired graph. [coverage_from_loads](proofs/Proofs/M4/SourceBranchCoverage.lean)
uses eligibility to exclude syntax errors and prior aggregate refusal.
[The recovery allocation](proofs/Proofs/M4/SourceBranchLoad.lean) preserves
the branch invariant. [The supplied-table proof](proofs/Proofs/M4/SourceLoadPlan.lean)
uses the same loader plan for acquisition and for preservation of
branch handles. [The return invariant](proofs/Proofs/M4/SourceLoadResult.lean)
covers an interrupted walk as well as an empty queue. A fresh request
[records its history](proofs/Proofs/M4/SourceLoadFresh.lean) and
reserves room to close it. [Completion and reuse](proofs/Proofs/M4/SourceLoadPublication.lean)
preserve earlier splices. [The discovery facts](proofs/Proofs/M4/SourceLoadSites.lean)
link a directive to its holder and literal and a cache hit to its
completed source, even when the request uses an alternate spelling.

Each [pending node](proofs/Proofs/M4/SourceScanRows.lean) belongs to its
scan and occurs once on the stack. A [child scan](proofs/Proofs/M4/SourceScanChild.lean)
starts after the module tag is written. The caller stays below those
visits as a completion at the same address. [Waiting reads](proofs/Proofs/M4/SourceSiteRecords.lean)
quantify over later name tables, so extending the table cannot make a
previously untested spelling silently satisfy the invariant.
[Entry](proofs/Proofs/M4/SourceSiteEntry.lean) covers the original visits,
child visits and the extra name interned on a failed fetch.

[Walking.take](proofs/Proofs/M4/SourceLoadStep.lean) proves a returned step,
its effect, a valid stack and a strict decrease given the current task's
site facts. [Following.plan](proofs/Proofs/M4/SourceLoadRun.lean) uses
only histories of completed steps. It also covers cancellation between
the pop and dispatch. [root_scan](proofs/Proofs/M4/SourceRootScan.lean)
extends separation through the prelude and the resource names.
A [written call](proofs/Proofs/M4/SourceWrittenCall.lean) with a read
as its callee cannot be a generated projection. This places a static
load inside the [caller’s document](proofs/Proofs/M4/SourceChildAddress.lean),
even for an import nested under another request.

[Waiting frames](proofs/Proofs/M4/SourceWaitingFrames.lean) identify
the open owner and the child awaiting its first splice. The
[file records](proofs/Proofs/M4/SourceChildRecord.lean) retain the
literal and canonical target. [physical_sites](proofs/Proofs/M4/SourcePhysicalSites.lean)
proves that every waiting call remains readable. A cache hit retains the
source record and the precise root written by the splice.
[Journey.access](proofs/Proofs/M4/SourceGraphAccess.lean) uses that
root and the records for waiting completions to bound both kinds
of redirect.

A redirected member can acquire a different singleton output. If
that output is a waiting directive, [Journey.outputs](proofs/Proofs/M4/SourceRootOwners.lean)
makes its owner the imported unit. [The cache and completion cases](proofs/Proofs/M4/SourceHolderEvents.lean)
exclude that possibility. A cached unit has already been spliced.
The unit now closing is newer than the owners below it on the stack.
[Earlier members](proofs/Proofs/M4/SourceEarlierHolder.lean) can
only hold nodes in the earlier graph.

[holders_from_scans](proofs/Proofs/M4/SourceHolderRun.lean) reduces
the reverse holder test to discovery in the original document and
fresh children, plus a bound on output addresses of new holders.
[walk_at_sites](proofs/Proofs/M4/SourceWalkSites.lean) supplies the
site reads and source records to the plan at rate 380.

The [document walk](proofs/Proofs/M4/SourceDocumentWalk.lean)
now uses the [new holder bound](proofs/Proofs/M4/SourceNewHolder.lean),
[discovery at a reached owner](proofs/Proofs/M4/SourceDiscoveredHolder.lean)
and [exclusion of native members](proofs/Proofs/M4/SourcePreludeHolder.lean).
[Journey.slots](proofs/Proofs/M4/SourceSlotSteps.lean) carries a
reserve for structural storage through preceding loader operations.
A [fresh append](proofs/Proofs/M4/SourceChildFootprint.lean) pays
for both positions per row and pattern list. A cache hit needs no
new syntax. The [parser footprint](proofs/Proofs/M4/MeterDocument.lean)
counts the extra row and pattern positions within the same bound of
380 per source unit plus 296. [The slot price](proofs/Proofs/M4/SourceSlotPrice.lean)
also covers the fixed positions allocated at parser startup.

[The supplied-table proof](proofs/Proofs/M4/SourceDiscoveryCount.lean)
uses two remaining facts about a clean parse. The first is a list of
[original records](proofs/Proofs/M4/SourceWrittenImage.lean) with
distinct heads, balancing the root and all requested children. The
second is a [path from the root](proofs/Proofs/M4/SourceWrittenPaths.lean)
to each scope with declarations. The lowering proof inserts the
extra family and projection records and keeps their addresses
separate. [The scan](proofs/Proofs/M4/SourceScanPlan.lean) obtains
child addresses from the reached graph before tagging the module.

The [error path](proofs/Proofs/M4/SourceBlockedScan.lean) also needs
balanced occurrences when a partial parse has a root. Discovery can
still schedule a scan before an error prevents a fetch.

[Journey.recovered](proofs/Proofs/M4/SourceRecoveredSpace.lean) proves
that the extra recovery slot fits, preserves the bounds on owner edges
and provides room for traversal after the initial meter check. It uses
the [fresh module step](proofs/Proofs/M4/SourceRowMount.lean) and
[distinct member slots](proofs/Proofs/M4/SourceLoadedSlots.lean) to
keep row counts separate even when several cached imports name the
same root. [Initial lookup](proofs/Proofs/M4/SourceLoadedStart.lean)
now covers that path. [The completed lookup](proofs/Proofs/M4/SourceLoadedLookup.lean)
still needs the provider results after rewriting and totality. [Both of its examples](proofs/Proofs/M4/SourceRunsImports.lean)
are proved.

[Placement.appends](proofs/Proofs/M4/SourceTranslatedSites.lean)
locates the owners of deconstruction holders. Only the assignment
itself can write a holder. Arms, block references and generated
slots are excluded. [Placement.installs](proofs/Proofs/M4/SourceActualSites.lean)
now proves the prelude case. Access still needs the two clean parser
facts and lookup.

[Incoming.balanced](proofs/Proofs/M4/SourceBalancedJobs.lean)
constructs the reachable jobs and derives the distinct declaration
uses on every returned parse with a root. Live rows and blocks must
still have unique uses. A redundant group can copy a block form, so
counting all stored nodes would also count the retired form.

In a selected clause the original handle and the current arm may
differ. The [local scan](proofs/Proofs/M4/SourceScanZone.lean)
charges properties only on reachable bodies. Closure of the child
edges and the empty level table exclude a parent of a pending body.
[The second comparison](proofs/Proofs/M4/SourceCopyCatalog.lean)
uses the two table sizes from the original scan, the admission
meter and the actual postorder of the revealed view. The written
classes come from both scans. In any returned scan each finished part occurs at
most once. Every list of rows finished from a body root has an
incoming edge, so neither fact needs a separate caller premise.

[Selection](proofs/Proofs/M4/SourceClauseSelect.lean) starts a fresh
report sink with no remembered refusal. A failed load goes to the
refund. A successful load can still fail compilation or admission.
[The judgment](proofs/Proofs/M4/SourceClauseJudge.lean) restores the
original arm on refusal and records the result on every matching
pending row. The second depth measurement uses the full address
range. It suffices to bound the number of vertices on reachable
acyclic paths, even when the ordinary depth limit was exceeded.

[Source progress](proofs/Proofs/M4/SourceClauseSelect.lean) still
requires support decisions, scheduled roots, the live parser facts
and the rest of selection. Those include copying, module loading,
compilation, admission on the attached graph, recording, renewal
after rollback and the two local subtree certificates. The parser
[use count](proofs/Proofs/M4/SourceFrontier.lean) tracks the roots
of unfinished operations. Adopting a block retires its expression
and preserves the body. A singleton group can instead copy a form
and retire both the scope and the old expression. A
[call](proofs/Proofs/M4/SourceFrontierCall.lean) consumes its callee
or receiver followed by the supplied rows. A spread receiver comes
between the callee and the supplied rows. When the parser stops an
overlong chain it can already have copied the argument list, but
the register and the expression table stay unchanged.

The [parser stack](proofs/Proofs/M4/SourceParserRoots.lean) keeps
the outer scope and any operands saved by suspended actions. Only
the next consumer can use the result register. An invalid open can
lose its argument list while preserving the receiver. A comparison
can suspend with its new link or publish the complete chain. Both
paths preserve reachability of the declaring bodies in the operands
on clean input. [The parser trace](proofs/Proofs/M4/SourceParserFlow.lean)
reduces the document requirements to preservation by each action.
The occurrence count also applies when diagnostics block loading.
Only a clean parse needs the extra reachability result.

Each [unfinished clause group](proofs/Proofs/M4/SourceHeldGroups.lean)
keeps its branch bodies as live jobs until the declaration is
published. [Finishing a clause](proofs/Proofs/M4/SourceFrontierClause.lean)
transfers its rows to the new branch. On clean input a frame that
produces a result must have a waiting consumer below any nesting
exits. The [pattern parser](proofs/Proofs/M4/SourcePatternFrame.lean)
preserves the declaration tables and adds only pattern and exit
frames. [Closing a delimited body](proofs/Proofs/M4/SourceCloseAction.lean),
[negation and binary operations](proofs/Proofs/M4/SourceOperatorActions.lean)
return their result to the waiting consumer. On a declaration write,
[the enclosing owner](proofs/Proofs/M4/SourceDeclarationRoots.lean)
takes over the paths and the use count of the declared bodies,
wherever the owner's job occurs. A [property](proofs/Proofs/M4/SourcePropertyRoots.lean),
an [assignment](proofs/Proofs/M4/SourceAssignmentRoots.lean) and a
[completed family table](proofs/Proofs/M4/SourceFamilyPublication.lean)
use this transfer when that owner is waiting.
[Property and assignment frames](proofs/Proofs/M4/SourceOwnedWriters.lean)
retain their owner on the actual parser stack, even on a recovery path.
A [finished clause head](proofs/Proofs/M4/SourceOwnedHead.lean) joins or adds
a clause group and starts an empty row list. Neither leads to a body,
so the live jobs stay the same.
The [list action](proofs/Proofs/M4/SourceListStart.lean) schedules an
expression. [Its continuation](proofs/Proofs/M4/SourceListTransfer.lean)
passes the result to the [waiting frame or scope output](proofs/Proofs/M4/SourceBundlePlace.lean).
[Receiver ownership](proofs/Proofs/M4/SourceOwnedList.lean) follows
from the actual parser steps, including recovery. The result can move
into the waiting bundle without disturbing other uses.
The [open list](proofs/Proofs/M4/SourceOpenFinish.lean) keeps a
scratch list while it reads targets. Each normalized target moves from
the unprocessed suffix to its owner's opens. [Open buffer ownership](proofs/Proofs/M4/SourceOwnedOpen.lean)
follows from the reached parser state. The owner is waiting and the
two lists stay separate from the other uses.
[Expression entry and operator scheduling](proofs/Proofs/M4/SourceExpressionStart.lean)
preserve the waiting roots, as does [recovery from a retired colon](proofs/Proofs/M4/SourceRetiredAction.lean)
when parsing continues. The [unary frame](proofs/Proofs/M4/SourceUnaryAction.lean)
also preserves those roots. [A postfix spread](proofs/Proofs/M4/SourcePostfixAction.lean) keeps
the waiting roots. Its result takes over the paths from the receiver
when the star is attached and stays unchanged on a detached star.
[Dot operands](proofs/Proofs/M4/SourceDotArguments.lean) include the
fallback as the callee on a spread receiver. The member route keeps
only the receiver as a live operand. [Completing a dot](proofs/Proofs/M4/SourceDotFinish.lean)
without an argument list replaces these operands with a single
result on a live return. The old declarations are still reachable
if the lists had valid indices after reading the name.
[Reading a name](proofs/Proofs/M4/SourcePrimaryLeaves.lean)
preserves every saved declaration path. A reference, a Grace
wrapper or a placeholder supplies the next root.
[The primary action](proofs/Proofs/M4/SourcePrimaryAction.lean)
also covers operand recovery, literals, prefix operators and
delimiters. [The postfix step](proofs/Proofs/M4/SourcePostfixStep.lean) handles
spread, calls, selection and recovery as well as an unchanged result.
[The postfix dot](proofs/Proofs/M4/SourceDotAction.lean)
uses the index bounds after the name and keeps the receiver on
recovery. When arguments follow, the waiting frames retain both
operands until the call completes.
[An opening delimiter](proofs/Proofs/M4/SourceDelimitedSchedule.lean)
adds one body to the live roots. Its empty table leaves all earlier
families waiting in the same order.
[Starting a bracket](proofs/Proofs/M4/SourceBracketSchedule.lean)
preserves the waiting roots when the list or selector gets its fresh
bundle. [Closing brackets](proofs/Proofs/M4/SourceBracketAction.lean)
keeps the path to each declaration through the items and, for selection,
through the receiver. A live return can still carry diagnostics.
[Comparison chains](proofs/Proofs/M4/SourceOwnedComparison.lean) have
exclusive access to the slot being extended. Across parser recovery as
well as ordinary steps, suspended comparisons hold distinct slots and no
stored comparison names one of them. This proves the comparison action.
[All expression actions](proofs/Proofs/M4/SourceExpressionActions.lean)
preserve the roots. [Reading a scope](proofs/Proofs/M4/SourceOwnedScope.lean)
either puts the scope back under tasks that hold no job yet or, at its
end, hands the waiting families to its body. With the patterns this
covers [every parser action](proofs/Proofs/M4/SourceParserActions.lean).
The occurrence counts, the reachable declarations and the first stage of
the analysis therefore follow for every document of the parser.

After collecting the selected roots, [renewal](proofs/Proofs/M4/SourceRemapped.lean)
uses the same body and node maps for every source and pending row.
A missing copy leaves the handle unchanged. For a returned copy,
[the node count](proofs/Proofs/M4/SourceCopySpace.lean) pays for both
origin tables, even for repeated entries. The initial analysis
starts with empty origins. A [returned copy](proofs/Proofs/M4/SourceFreshRequest.lean)
uses the first new body slot for the requested root. Opening that
slot preserves the earlier bodies. The [level count](proofs/Proofs/M4/SourceRequestLevels.lean)
before selection equals the number of bodies in the program. Given the saved
rows, member reads and room, [entry](proofs/Proofs/M4/SourceCopySchedule.lean)
queues visits to the opens and output above the close and starts the
inner loop on the property bodies followed by the arm bodies, in
written order. Given the source read, index and storage bounds,
[leaving an expression](proofs/Proofs/M4/SourceCopyLeave.lean) appends
one node and its origin pair, even for a repeated key. Copying its
operands adds at most one row vector or comparison chain. During
[body closure](proofs/Proofs/M4/SourceCopyFields.lean), copying the open
targets and output leaves the original arms and assignment readable.
Arms retain their order, and a projection keeps its ordinal while
its holder follows the body index.
[Closing a body](proofs/Proofs/M4/SourceCopyFinish.lean) also copies the
members in order. With the stated reads and space, [entry](proofs/Proofs/M4/SourceCopyEnter.lean)
schedules each new body once, including the initial roots. Nested
modules stay shared. [Visiting an expression](proofs/Proofs/M4/SourceCopyDispatch.lean)
skips a known node and otherwise schedules a block or its operand visits
above the leave task. Repeated operand positions remain separate visits.
[CopyWalk.transfer](proofs/Proofs/M4/SourceCopyCredit.lean) moves work
from a finite reserve onto the stack once for each newly scheduled
body. [The copy](proofs/Proofs/M4/SourceCopyMargin.lean) preserves an
arbitrary additional reserve for the loader, given the catalog, capacity
and root bounds. The table of names, pattern lists, levels and next
identity stay fixed. These results also apply to several roots.
[Copy growth](proofs/Proofs/M4/SourceCopyExtent.lean) bounds each
table separately under the catalog, capacity and root hypotheses.
At each step after the initial roots, new bodies correspond to
distinct source bodies. Their property counts bound the added
members even when they share a target. Visits bound the new nodes
and comparison lists. Each visit allows one row and each new body
allows two more. The proof covers repeated roots and cache hits.
[Allocation](proofs/Proofs/M4/SourceCopyDestinations.lean) keeps
new bodies beyond the original body range. [The copy loop](proofs/Proofs/M4/SourceCopyStack.lean)
terminates given a closed set of inputs, a cost for each job and
enough space for the reserve and initial roots.
[A single root](proofs/Proofs/M4/SourceCopyReturns.lean) fits in its
body's share. Renewal keeps a separate bound on the root list.
[Remapping](proofs/Proofs/M4/SourceRenewedAddresses.lean) preserves
readable roots and deferred addresses. A [directive at an old address](proofs/Proofs/M4/SourceOldDirective.lean)
keeps its expression and child positions. [Counting visits](proofs/Proofs/M4/SourceCopyCosts.lean)
requires a copy of each expression address for each root or child
occurrence in the written rows. The resulting reserve uses two units
per expression occurrence, five per body, two per property and one
per arm. [Saving the text](proofs/Proofs/M4/SourceCopyHeaders.lean)
from an empty table retains the original headers when the region
table is nonempty. [An entered arm](proofs/Proofs/M4/SourceRequestedHeaders.lean)
already had its ingress at the original scope build.
[Every deferred record](proofs/Proofs/M4/SourcePendingLoad.lean) names
a pending body at the end of the initial load. The final recovery
slot [preserves those flags](proofs/Proofs/M4/SourceAcquiredFlags.lean).
The entered arm therefore witnesses a region, and its saved headers
refer to the graph from acquisition.

Discovery skips the fallback edge of a dot.
[Counting that edge](proofs/Proofs/M4/SourceCopyEdges.lean) adds
the fallback and its immediate children to the copy budget when
those children are leaves. [A stored name](proofs/Proofs/M4/SourceStoredFallback.lean)
is a read with at most one Grace wrapper.
[Lowering and prelude installation](proofs/Proofs/M4/SourceInitialFallback.lean)
preserve that shape. [Acquisition](proofs/Proofs/M4/SourceEnteringFallbacks.lean)
keeps it through the parser and the loader. Given it, readable tables,
the family layout and balanced discovery records, the
[copy catalog](proofs/Proofs/M4/SourceDiscoveryCatalog.lean) accounts
for each child position. [Transport](proofs/Proofs/M4/SourceLiveCatalog.lean)
keeps its cost when the old expressions, rows and links remain at
their addresses and the member and arm lists stay fixed.
[Import acquisition](proofs/Proofs/M4/SourceRequiredGrowth.lean)
can replace an expression without shortening the table. This keeps
the origin bound on refused and cancelled returns as well.
The [pool estimate](proofs/Proofs/M4/SourceRequestedCopy.lean)
requires every body outside a family to store no arms. An ordinary
written declaration such as `G(x) = x` stores its own arm. The
[clause catalog](proofs/Proofs/M4/SourceEnteringPaid.lean) instead
counts records in the entered region. The [passes](proofs/Proofs/M4/SourceEnteringTables.lean)
preserve the three table prefixes on eligible results. Given the
capacity premise `Roomy`, the catalog pays for the waiting body's copy.

[Selection](proofs/Proofs/M4/SourceEntering.lean) uses that copy and
the tree of the waiting clause. Return of the second load and layout
on uncancelled returns still require `Roomy`, the stage invariants
`Standings` and the row and growth bounds `Slim`. Request work also
requires compilation on clean returns. Resumed scopes instead require
preservation of the old records and room for the builder after loading
(`Arrives`).

A [resumed load](proofs/Proofs/M4/SourceRestoredRegistry.lean)
starts by registering the same resources. When the original spellings
are retained and both registrations have room, [the target indexes
agree](proofs/Proofs/M4/SourceRebuiltTargets.lean) down to the physical
slot, even if a resource name repeats. Every restored cache hit names
an earlier completed source, and each required entry is restored.
Given single visits within each document and reachability of declaring
scopes, [the published program](proofs/Proofs/M4/SourceRestartNames.lean)
has room to register those spellings a second time. A
[returned copy](proofs/Proofs/M4/SourceCopyNames.lean) preserves
spellings and module state. [Restoration](proofs/Proofs/M4/SourceSelectedIndex.lean)
therefore recovers the target index, cache and exact import lists.
On a [cache hit](proofs/Proofs/M4/SourceSelectedDispatch.lean), the
[cycle search](proofs/Proofs/M4/SourceCycleReturn.lean) returns even
with repeated imports. Its actual answer selects a cache reuse or
cycle report. The initial load omits this search. [Scheduling](proofs/Proofs/M4/SourceRequireQueue.lean)
keeps the selected body's owner, depth and base. It uses the same
loop as the initial load, given the scan and a plan for the visits.
The plan must account for cancellation after the next task is popped.

Configured totality and the storage of a completed rewrite remain open.
[Each physical child](proofs/Proofs/M4/SourceVisitChildren.lean)
runs in order. Even at selected height zero the child may be a pending
body. [The induction](proofs/Proofs/M4/SourceVisitAll.lean) restricts memo
reuse to entries already proved sound at the smaller height, so the
unresolved parent cannot be reused. A later refusal requires that
every preceding child passed.

A [pending validation frame](proofs/Proofs/M4/SourceWaitingStep.lean)
has no parent to visit in a source graph. The declaration scan skipped
its body. Its [region lookup](proofs/Proofs/M4/SourceWaitingMemo.lean)
uses the empty list but may still charge up to three storage units for
a visit key. With aligned sharing marks and the region table for the
scan, the loop either exhausts its meter or continues with the remaining
stack and preserves the passing visits. [A clean final meter](proofs/Proofs/M4/SourceWaitingChild.lean)
excludes the stop in this step and the remaining stack gives the same
loop answer. Configured totality and
the storage of a completed rewrite are open.

### What survived the M3 change

The guarantee M3 proved about `run` on every input remains **open** on M4’s
production route. [`RunCoverage`](proofs/Relations/TotalExecution.lean)
now has two parts. Every source has a result in the
[`Projected` relation](proofs/Relations/Observation.lean). If the actual
`run` returns a delivery, that delivery has a
[`Projection.Case`](proofs/Relations/Reports.lean), including the case
where syntax succeeds and a later check refuses the program. The second
part assumes a return. [DeliveryProof.no_invariant](proofs/Proofs/M4/DeliveredLimit.lean)
excludes the invariant limit on every such return. [The projection checks](proofs/Proofs/M4/Program.lean)
establish the bounds on the retained property and the two indexed
traversals. Existence of the initial analysis and of the admitted
execution remains open. Likewise,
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
not establish completeness of all reads, classifications or reports.
[Parser storage](proofs/Proofs/M4/MeterStorage.lean),
[structural agreement](proofs/Proofs/M4/TreeCompared.lean) and
[the host decision bound](proofs/Proofs/M4/HostDecisionProof.lean)
have proofs. Eight production obligations remain open.
The default verification command checks for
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
`SourceLookup` may change. Dropping one implication of the structural
comparison must change `StructuralAgreement`. Making `Plain` impossible
must affect both host verdicts. The [historical theorem inventory](proofs/M4-theorems.tsv)
pins 376 statements and their local dependencies. The current [audit
roots](proofs/KatLangRust.lean) require 6492 M4 theorems. The expanded
inventory still requires comparison and review. Adding a false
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
This remains an obligation.

In addition to a minimum size guarantee, `HostDecisionBound`
requires a decision for every graph satisfying
the [context and alias path bounds](proofs/Relations/M4/ContextCost.lean).
The bounds count visits by part and relevant context, plus alias paths,
member steps and parent chains. [Data-only entries](proofs/Proofs/M4/DataContexts.lean)
satisfy the bound by counting each reachable part against a separate
context key. [The minimum bound](proofs/Proofs/M4/DataBytes.lean)
also suffices for these entries. An empty row contributes no link units,
so that proof counts the expression edges that enter the row.

[Submission](proofs/Proofs/M4/HostDecisions.lean) produces a recorded
answer for every request list in the domain, including invalid handles.
[Both dotted families](proofs/Proofs/M4/DottedSubmission.lean) have
unique inputs and actual submissions for every required size.
[Their verdict](proofs/Proofs/M4/DottedAdmission.lean) is `Admitted` at
either the algorithm or expression-block entry. This covers 1 to 120
heads at depths 1 to 290 with one use, and 1 to 7,000 heads at depth zero
with as many uses as heads. The proof follows every matching request
list and call trace into the submitted record. The absent-name screen
makes one key per part sufficient. The [region and stack bounds](proofs/Proofs/M4/DottedAdmissionBounds.lean)
pay for the actual shared graph, including every incoming edge.
In the equivalence `HostRules.decisions`, this establishes `FamilyAnswers`.
[The second conjunct](proofs/Proofs/M4/HostDecisionProof.lean),
`MeteredAnswers`, excludes a limit under either size condition.
Together they prove `Completion.HostDecisionBound` on the submitted
requests with the minimum bound set to eight.

On entries satisfying the context bound, a reported limit must reach
[the validation stack](proofs/Proofs/M4/HostAllowanceSubmit.lean) with
the complete stack allowance still available after initialization and
the region pass. [A lookup](proofs/Proofs/M4/HostProbeCost.lean) can
spend one fresh key or reuse the earlier visit after scanning its path.
[The alias check](proofs/Proofs/M4/HostChaseCost.lean) carries a separate
reserve for unseen places and a possible closing edge. [The loop](proofs/Proofs/M4/HostLoopCost.lean)
decreases the remaining work at each stack inspection. This includes
memo hits, local refusals, child scans and the last empty inspection.
[The resulting bound](proofs/Proofs/M4/HostCovered.lean) excludes a
limit on a fitting well-formed submission under the request and key
bounds. It allows semantic refusals.

For the minimum bound, [the reachable tour](proofs/Proofs/M4/HostSmallSlots.lean)
has at most 24 parts, even when the arena holds extra empty rows.
[A retained owner](proofs/Proofs/M4/HostSmallLevels.lean) needs a declared
member and a read at an alias head. There can be only one such owner
in this size range. [A path cannot revisit it](proofs/Proofs/M4/HostSmallFrames.lean)
below itself after the structural survey succeeds. This gives
[at most two contexts per part](proofs/Proofs/M4/HostSmallCover.lean)
and at most 16 alias places. [Their charges](proofs/Proofs/M4/HostSmallFits.lean)
fit the general bound. The proof leaves the selection and joining
of deferred source bodies to the source obligations.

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

### Nesting room for the support programs

The first clause of `SourceProgress` and `ReportHistory` covers
[580 support programs](proofs/Relations/M4/RequiredViews.lean) when
the parser has at least 13 nesting units. `Nested(371)` leaves exactly
13 and the parser accepts all of them. `Nested(372)` leaves 12 and
reports the nesting limit. The document has an error and nothing is
admitted. [The native test](katlang-kernel/tests/signatures.rs) checks
both sides of this boundary for all 580 programs.

`Reference` and `Native` allow 384 and 8,192 units. Both remain covered
at every diagnostic capacity. The general clauses still cover profiles
with less room. An unconfirmed equation requires an invariant report
naming that equation. All other non-cancellation stops require the
static-limit notice. The [surface table](proofs/M4-surfaces.tsv) remains
at its prior baseline pending verification of the full repaired build.

### Example programs run in the Lean kernel

Six mandatory goals have clauses about particular programs. Each clause
names a text and says what the extracted analysis returns for it.
[These clauses](proofs/Proofs/M4/SourceRuns.lean) are proved by running
the extracted functions in the Lean kernel. The command `copy_runs`
[writes a copy](proofs/Proofs/M4/SourceRunsCommand.lean) of a function,
and of every function it calls, that the kernel can compute. It also
proves that a result of the copy is a result of the extracted function.
The copy keeps the complete diagnostic histories and carries the
capacity beside them, so one run covers every capacity.

This proves the nine clauses of `ReportHistory` for single programs, both
examples of `SourceLookup` and of `AccessConstruction`, the example of
`SignatureConstruction` and the padded sources of `ProductionCoverage`.
It also proves 16 of the 580 support programs at every capacity and at
every profile with at least 13 free nesting units. The [range proof](proofs/Proofs/M4/SourceSupportFamilies.lean)
reduces the support clause of both goals to the same 564 larger cases.
These cases and the general clauses remain open. The cost of a run
grows with its program. One with ten recursive groups took 95 seconds and
11 GB of memory.
