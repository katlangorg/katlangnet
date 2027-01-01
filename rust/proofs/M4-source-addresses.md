# Address bounds for a source operation

This covers graphs built by the source entry with its original operation and module tables and then selected with the same grant table. As in `CallerTables.Fits`, the tables have to fit in the caller's address space. A bound on indices does not guarantee that the host has enough RAM. A host submission keeps its own admission rules.

## What grows on a retry

Run the following from the Rust workspace.

```text
cargo test --locked -p katlang-kernel --lib materialization::tests -- --nocapture --test-threads=1
```

The root `H(0) = 42`, `H(n) = { open 'm'` then `n + X }`, and `H(0)` is initially admitted. Require the second arm. Module m has 128 lines from `P0 = load('shared')` through `P127 = load('shared')`. The shared source is `1`. Every property points at that one body. The missing X becomes certain after loading. Both downloads remain available when the selection is withdrawn.

| Selection | Cells | Members | Requests |
| --- | ---: | ---: | ---: |
| 1 | 1,906 | 323 | 2 |
| 2 | 1,937 | 451 | 2 |
| 24 | 2,619 | 3,267 | 2 |

The second and subsequent withdrawals each add 31 cells and 128 members. In a separate run with an unchanged 65,536-byte policy, renewal passes 16,384 members at 16,451 with only 5,812 cells. The failure on this attempt is still the undeclared name. Each of three further selections returns the source limit before copying, loading or publishing. The tests also cross the threshold by one on a successful load and check precedence after unsuccessful loading.

## Two tests at each boundary

Let K be the smaller of the byte envelope and 1,073,741,824 divided by four, rounded down. Use the existing sum C of bodies, levels and nodes plus twice the numbers of row and pattern containers. Test C and the number M of members separately against K. Either excess stops a new source operation. Equality is allowed. Saturating the additions cannot turn an excess into a pass because K is strictly below either word maximum.

On selection, validate the request and initialize the reports and meter as usual. A cached refusal returns immediately. Check both lengths before the attempt, preserving the first stop, including cancellation at zero. This path does not change the graph, origins, scope entries, pending directives or request history. An unsuccessful load keeps its own result. After a successful load check again before entering the copied body. Neither a failed load nor a refusal here has entered the fresh body, so withdrawal cannot renew any module on either path. A later selection checks the retained graph again.

## Space up to the second check

[The numerical lemmas](Proofs/M4/SourceGraphBounds.lean) use the [two extracted checks](Proofs/M4/SourceGraphGuard.lean). [The loader proof](Proofs/M4/SourceGraphRoom.lean) combines the table bounds with the spelling and identity invariants. They use the actual platform bound `RustM3.Driver.platform`. Here B, N, R and P are the numbers of bodies, nodes, row containers and pattern containers at the first check. C and M are each at most 268,435,456.

* In [the copy walk](../katlang-kernel/src/materialization/copy.rs), `reach` registers a body before queuing it. The saved row expressions are the written forest. A block enters a body through `reach`, and an imported body is shared unless explicitly requested as a root. A node is copied at leave, once per written occurrence, and inserted before another sibling is visited. A member belongs to one owner even if the body it names is shared. Each arm has its own branch body. The task bound of `CopyWalk.Catalog.space` is at most 2N + 6B + 2M, hence at most 8K. Storing a pair in each origin index costs at most one entry per new node.
* At every prefix, bodies and nodes are at most 2B and 2N. A term has at most one row handle. Closing a body copies at most two rows. Thus the row table has at most R + N + 2B entries. Pattern handles are reused. Members reach at most 2M. No level, spelling or written identity is issued by copying. These inequalities concern the current copy, even if a different attempt previously left entries behind.
* The [loader](../katlang-kernel/src/modules/acquire.rs) can make at most 256 requests and charge at most 8,388,608 UTF-16 units including the root. The [parser rate](Proofs/M4/SourceNarrowRates.lean) is 380 per unit plus 296 per document, including the independent comparison offset. After copying, reserve 380 times the remaining units plus 296 times the remaining requests plus one. Even reserving the entire load on top of four times the largest K gives 4,261,488,641, below 4,294,967,295. The same inequalities hold at 64 bits.
* A failed fetch interns at most one detail after recording its request. Cancellation, length or aggregate refusal and a rejected parse append no lowered document. A valid document is charged before appending, even if a later import fails. Cache hits splice existing bodies. [Refund](../katlang-kernel/src/modules/source.rs) only removes charges for cached views that do not last. It never refunds accepted text or a request. Forgetting the failed body's pending clauses rebuilds a sublist. None of these steps increases the address requirement beyond the prefix bound.

## Remaining graph fields

| Table | Reason the bound survives every selection |
| --- | --- |
| Comparison lists | Parsing starts a chain with an operand and closes it with a comparison. Every copied or changed chain is followed by its own fresh expression. The one in progress is covered by the same reservation. A failed parse of a module does not enter the graph. The raw append itself has its independent parser bound. |
| Names and spelling index | The prelude has fewer than 512 fixed names. Each operation, parameter, resource and alias contributes at most one caller spelling. Sixteen times their count is at most the word maximum. Reopening the same grants interns the same keys. All other additions, including synthetic names and fetch details, use the cumulative parser and request allowance. No retry pays for the same accepted text twice. |
| Next identity | A slot consumes one written identity. `again` reuses it. History may issue one more per newly entered instance. Registration walks distinct bodies, skips pending bodies and uses the eligible set for this operation. An earlier loaded module is never entered again in place. A later attempt has fresh instances. Thus the issued count is at most twice the body count before a copy. During loading only new slots advance it. |
| Host levels | No source pass creates a host level. Host edits use the separate submitted graph. |
| Splices, imports and origins | Each splice is attached to one fresh written load occurrence. Discovery visits each occurrence once, excludes nested pending bodies and never expands an already spliced module. A retry gets a new copied occurrence. Refund may leave the splice log, but cannot reuse the occurrence. Source imports are a sublist of the corresponding load edges. Each copied node pays for its pair and its two origin entries. |

## Compilation and withdrawal

The second guard starts the pass with fresh bounds on C and M. Its meter counts the current scope and prelude. Each entered body and each of its expression occurrences is included. Each written row has a root occurrence. Consequently the number of publication sites, even counting every written row in addition to the owning body, is at most 33,554,432 for each pass. Each publication maps at most two bundles and creates no expression. An unchanged bundle is reused. Detection creates at most a spread, a call and a bundle per occurrence. Signature changes add pattern lists, separately bounded by the selection proof. No pass adds a body or member.

The rewrite charges the increase in nodes plus rows at the end of each occurrence. Reuse costs zero. At most 16,777,216 charged additions can precede one unpaid occurrence. Each of the forwarding, head and suffix walks has at most 402,653,184 expanded patterns under the [selection bounds](Proofs/M4/SourceReplayingRewrite.lean). A binder creates at most two expressions, a group at most one container and one expression. Counting the open groups before close gives the same bound at intermediate steps. The extra eight nodes and eight rows cover the three outer bundles, the mapped term, the two calls, receiver spreading and its call bundle, and the final marked spread. Hence the sum at the later charge stays below the word maximum even for an unpaid occurrence. A stop prevents the next occurrence. The separate recovery pass applies only to an interrupted selection whose main rewrite never ran.

After an entered failure, renewal reads saved text from before the passes. It excludes generated terms. It makes one copy over the union of at most 256 roots, sharing its visited tables across them. It can add at most N nodes, N comparison lists, N + 2B row containers, B bodies and M members using the counts at the second guard. The separate node and row bounds in `renewal_room` include a possible admission node, publication after a failed charge and all these additions. Replacing source roots and remapping pending directives edit entries in place. The next selection checks both counts before any further growth.

## Exposure, reports and host admission

The source meter caps work at the word maximum divided by sixteen. `Meter::new`, `Meter::sized`, the eligibility tests and the work and storage allowances of submitted graphs keep their original definitions. The root and each selected clause apply `for_source` to the new operation meter. The fresh evidence meters inherit the capped limits. The constant work cap is 268,435,455 on a 32-bit target. On a 64-bit target the ordinary source size gate already bounds successful work below this cap.

The [exposure proofs](Proofs/M4/SourceCollecting.lean) count each paid edge, row, open target, holder and owner before insertion. A clause starts with at most five parts and eight edges per scope entry. Even allowing eight entries per initial node, 256 roots and four entries per paid step fits at either width by `source_work`. The reader for pending clauses has a separate allowance. On exhaustion it transfers its stop to the operation before the crossing walk spends its first unit. The walk cannot conclude a read is permitted because a clause was only partially checked. A stop blocks publication.

The two dependency graphs in [detection](../katlang-kernel/src/structure/gain.rs) share one evidence clock. A root costs a storage unit, and a reason costs one plus its dependencies before any claim or reverse edge is installed. There are at most 16,777,216 paid units. Each distinct claim enters the pending and ready lists at most once each. The use and target indices record occurrences of the indexed levels once. The temporary route list can hold the paid prefix plus one path through the expressions, its enclosing owners and one head before charging. A stop makes the search inconclusive even when another route succeeded. The outer loop stops before the next diagnostic. The operation retains an earlier failure and can use independent evidence for bounded diagnostic recovery. Cancellation suppresses recovery. An unconfirmed equation during recovery follows its separate invariant rule.

The Lean arithmetic takes the stated traversal and growth inequalities as premises. The program-wide progress and publication theorems still require their production proofs. No hypothesis is added to a mandatory theorem.
