# Complete ordinary data in KatLang

> **Follow-up, 2026-12-20.** The [eager fold decision](../constitution/decision-lineages.md#eager-reduce--2026-12-20) supersedes the last-item reducer prediction below. Its failing initial value now gives `DivisionByZero`. This report records the earlier Option E candidate.

> **Follow-up, 2026-12-21.** [R-A](../constitution/decision-lineages.md#unused-assignment-at-the-root--2026-12-21-r-a) settles the question below about inputs used only by an unused assignment. [PAR-03](../constitution/constitution.md#law-par-03) keeps the whole-root report when no output row requires any missing input.

## Decision and predictions

The owner approved Option E for ordinary values, view targets, collectors, root output and resource timing. These predictions were derived from the rules before changing the evaluator at `1ba1e9be`. Each expression is a fresh run. The independent question about inputs used only by an unused assignment remains open.

| Witness | At the baseline | Under E | Reason |
| --- | --- | --- | --- |
| Unused property, ignored list argument, unselected division | 7, 5, 5 | Same | No data construction starts |
| `[10, 1 / 0][0]`, `count([[1 / 0]])`, `[1 / 0][99]`, `[1 / 0].take(0)` | 10, 1, bad index, [] | Division by zero in each | Complete the receiver, including children |
| Collecting count of two supplied expressions, first fails | 2 | 2 | Raw slice |
| Count after one or two list stars, copy into a literal, select first of a copy | Division by zero | Same | Open values at the written star |
| Raw prefix of length zero | [] | [] | No cell demanded |
| Unary function given two arguments, then the same two from a failing list spread | Arity error, division by zero | Same | Supply before binding |
| `Second(1 / 0, 5)` and the list spread form | 5, division by zero | Same | Ordinary supply slots stay lazy |
| Select 9 then a division on a one-item list, then use a list spread for the selectors | Bad index, division by zero | Same | Form the supply before selector validation |
| `A = tick()` then `A(), A, A(), A, tick()` | 1, 1, 2, 1, 3 | Same | A fresh call can fill an empty cache entry |
| Two maps adding a tick over [0, 0] | [3, 7] | [4, 6] | Finish the first stage before the second |
| Read position 1 twice from three mapped zeroes then tick | 1, 1, 2 | 2, 2, 4 | Share a completed stage |
| Count a nonempty map with callback 7, map and filter empty input with 7 | 2, [], [] | NotAnAlgorithm, [], [] | Invoke only on nonempty input |
| First of reciprocal map over [1, 0], map over restricted prefix, first match of failing filter | 1, 1, [1] | Division by zero, 1, division by zero | Restrict input before running user code |
| Inner map fails on item 2, outer fails on item 1 | Bad index | Division by zero | Stage order |
| Last-item reducer with failing initial, false while with a failing transition and trailing empty spread | 2, 7 | Same | Preserve accumulator and condition schedules |
| Ordinary call and one repeat round returning [tick()], tick() | [2], 1 | [1], 2 | Finish each reached row |
| Repeat replacing a failing list 1,000 times and select the counter | 1000 | Division by zero in round 1 | No pending position in state |
| List assignment, list pattern, view collecting [division, 5] | Count spread fails only in assignment and view. Count and position 1 fail only in assignment | All nine fail | Complete the ordinary input or the allocated view slice |
| Read only the fixed first target of these three | 1 in each | Division by zero, division by zero, 1 | Only a raw view can skip the tail |
| Replace division with 7 | [7, 5], 2, 2, 5 | Same in all three | Exact slice |
| Raw view count, spread count, index 2, value spread | 3, 3, 5, TypeMismatch | Same | Opaque plan with its own supply |
| Direct callable and META spread, then via fixed and collected values respectively | 7 and 6, arity error and NotAnAlgorithm | Same | Only direct supply transport retains channels |
| `L = [tick(), tick()]` before tick, grouped or separate | [2, 3], 1 | [1, 2], 3 | Row counts [1] grouped and [1, 1] separate |
| Same L before conditional spread on tick 1 | [2, 3], 7 | [1, 2] | Row counts [1] grouped and [1, 0] separate |
| Same L before L[1] | [2, 1], 1 | [1, 2], 2 | Same list and counts [1, 1] |
| Collected tail of [0, tick(), tick()] then tick | [1, 2], 3 | Same | One completed ordinary list |
| `[[tick()], tick()]*` | [2], 1 | [1], 2 | One spread row contributes two items |
| One-tick L in P with conditional spread, count then P or reverse | 2 and ([2], 7) in either order | 1 and [1] in either order | No spread contribution |
| Count P, call P(), read P, tick | 2, [3], ([3], 7), 4 | 1, [1], [1], 4 | Fresh More, shared L. A division in the skipped branch stays skipped |
| Failing literal then missing-input row, reversed | Missing input both ways | Division by zero, missing input | Gate each row on entry |
| Self-referential list count or read of good first position | 1 | No finite success | Re-enter an unpublished property |

## Resource precedence

| Construction | Reservation | Competing failure |
| --- | --- | --- |
| Fixed literal | Immediate width before elements | Size 2 at limit 1 beats division |
| Known map | After input and control checks, before callbacks | Size beats mapper failure |
| View tail | Exact slice on its first demand | No tail charge on a fixed-only read |
| Expanded literal | Exact count after successful bounded formation | Earlier division beats later spread. A later formation failure beats pending overflow |
| Filter | Exact accepted count after verdicts | A failed verdict precedes reservation |
| Capture | Zero for 0 or 1, otherwise immediate count | Keep child charges separate |

The three charges for filtering [1, 2, 3] to two items then mapping and counting are 3, 2 and 2. Cumulative limit 6 refuses and 7 succeeds. Overflow switches temporary storage to counting only. A terminal refusal ends work.

## Migration surfaces

The former position and candidate rules are in the baseline's Lean `Result`, `LazyList`, `NeedDemand`, `viewTargetValues` and `evalRunValue`, and C# `Evaluator.LazyLists`, `Evaluator.Needs` and the sequence optimizer. Their witnesses include `CoreTests/LazyCollections`, `LazyCollectionTests`, `DeconstructionOwnerDecisionTests`, `ArgumentViewDeconstructionTests`, the shared-prefix benchmark suffixes and the collection, argument-view and collector conformance files. E-24 and the December decision brief describe the former proof and owner questions. SEQ-02, COLL-04, VAR-03/05, NEED-07, VAL-07 and RUN-07/08 are the principal law changes.

## Corpus review

Baseline 1ba1e9be had 1,047 programs with 1,882 probes. Of the 99 reviewed observations, 70 keep their answers, 25 change and four recursive witnesses move to fuel or resource checks. Another 13 change outside that sample. Completing ordinary input exposes failures before selection, arity, branch fallback or a second call. Completing callbacks in stage order changes ticks in captures, aliases, loops and output. Across the baseline, 2,887 keep their answers. Adding 83 observations gives 1,046 programs and 1,962 probes, 3,008 in all. Expectations are hand-written. Differences in case names and exclusion metadata are separate from answer changes.

## Same-machine comparison

Both builds used .NET 11 Release, identical sources parsed once, default evaluator limits, loop optimization on, and `Evaluator.RunCountedObserved`. G disables sequence optimization and F enables it. A hit is an actual fused filter/count. Each timed cell reports the median and range of five samples after one untimed warmup, in milliseconds per evaluation. Each sample is one evaluation except shared and sharedFull, which average 100. Allocation is median managed bytes per evaluation on the calling thread. Counters are from separate untimed runs. A neutral term `+ 0 * tick()` in the indicated expression counts executions on a separate run via its final budget, including work needed to return a whole value.

Ratios divide each observation by the same build and mode's range/count control and then divide E by baseline. Lower is better. The control is noisy, especially F. For example, the F pipeline median fell while its normalized time rose. Treat small or conflicting differences as inconclusive. An arrow gives baseline then E, a single counter applies to both. All 26 pairs succeeded with matching host atom counts. Process peak working sets were 156,438,528 and 108,142,592 bytes. Per-row peak live or retained memory was unavailable. The raw sample logs, counter correction for baseline (the earlier counter sampled before the final read) and comparison harness are in the local validation folder.

* range is `range(1, 100000).count`. first, prefix, count and full observe `map(range(1, 100000), Inc)` with `Inc(x) = x + 1`. Prefix takes ten. Calls count Inc.
* early, late and none take one after filtering the same range by `x >= 1`, `x >= 100000` and `x > 100000`. Calls count predicates.
* shared and manyShared are the total shared-prefix scenarios in the benchmark suite. sharedFull adds an output row for M. Calls count Project. In 2,000 rounds, the fifth input adds a third even value in half of them.
* pipeline counts the map above filtered by `n > 0`. Calls count Inc. Both stages visit all 100,000 inputs.
* loop reads index 1 after 1,000 repeats of `Step(xs, i) = [[i + 1]], i + 1` from `([], 0)`. Calls count the inner addition, including values replaced in the next round.

| Workload | Baseline ms | E ms | Time ratio | Bytes | Bytes ratio | Calls | Steps | Expression checks | Depth | Items | Hits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| range G | 42.824 (35.238–58.224) | 33.916 (27.730–44.256) | 1.000 | 4008232 → 4008208 | 1.000 | 0 | 0 | 4 | 0 | 100000 | 0 |
| range F | 70.597 (33.553–129.863) | 38.895 (31.236–61.738) | 1.000 | 4008232 → 4008208 | 1.000 | 0 | 0 | 4 | 0 | 100000 | 0 |
| first G | 16.822 (11.307–29.251) | 157.938 (133.497–163.187) | 11.854 | 4012776 → 101610928 | 25.322 | 1 → 100000 | 1 → 100146 | 11 → 600005 | 1 | 200000 | 0 |
| first F | 18.314 (17.534–51.791) | 128.862 (115.695–146.149) | 12.771 | 4012776 → 101610944 | 25.322 | 1 → 100000 | 1 → 100146 | 11 → 600005 | 1 | 200000 | 0 |
| prefix G | 23.115 (14.521–48.886) | 154.423 (124.470–160.989) | 8.435 | 4025848 → 101611616 | 25.240 | 10 → 100000 | 10 → 100146 | 66 → 600006 | 1 | 200010 | 0 |
| prefix F | 18.038 (11.370–34.224) | 156.010 (143.921–174.106) | 15.698 | 4025848 → 101611584 | 25.240 | 10 → 100000 | 10 → 100146 | 66 → 600006 | 1 | 200010 | 0 |
| count G | 19.036 (14.978–40.262) | 213.111 (161.466–295.313) | 14.135 | 4011056 → 101610968 | 25.333 | 0 → 100000 | 0 → 100146 | 5 → 600005 | 0 → 1 | 200000 | 0 |
| count F | 17.039 (15.742–31.191) | 166.604 (137.046–187.987) | 17.747 | 4011056 → 101610944 | 25.333 | 0 → 100000 | 0 → 100146 | 5 → 600005 | 0 → 1 | 200000 | 0 |
| full G | 773.128 (453.927–947.023) | 144.380 (138.277–156.917) | 0.236 | 136798280 → 101609336 | 0.743 | 100000 | 100146 | 600004 | 1 | 200000 | 0 |
| full F | 397.911 (287.558–439.520) | 159.343 (147.369–271.887) | 0.727 | 136798336 → 101609352 | 0.743 | 100000 | 100146 | 600004 | 1 | 200000 | 0 |
| early G | 20.988 (11.677–25.712) | 135.396 (107.332–197.019) | 8.145 | 4014248 → 98424600 | 24.519 | 1 → 100000 | 1 → 100146 | 12 → 600006 | 1 | 100001 → 200001 | 0 |
| early F | 5.979 (5.565–23.849) | 117.451 (103.651–163.652) | 35.655 | 4014248 → 98424592 | 24.519 | 1 → 100000 | 1 → 100146 | 12 → 600006 | 1 | 100001 → 200001 | 0 |
| late G | 227.421 (190.799–270.019) | 83.716 (80.084–91.184) | 0.465 | 129613024 → 97624584 | 0.753 | 100000 | 100146 | 600006 | 1 | 100001 → 100002 | 0 |
| late F | 183.388 (162.975–193.357) | 103.533 (82.793–123.233) | 1.025 | 129613224 → 97624584 | 0.753 | 100000 | 100146 | 600006 | 1 | 100001 → 100002 | 0 |
| none G | 377.907 (280.708–443.585) | 94.205 (86.284–99.891) | 0.315 | 129612824 → 97624472 | 0.753 | 100000 | 100146 | 600006 | 1 | 100000 | 0 |
| none F | 148.082 (141.040–213.203) | 129.103 (115.995–133.724) | 1.582 | 129612808 → 97624472 | 0.753 | 100000 | 100146 | 600006 | 1 | 100000 | 0 |
| shared G | 0.072 (0.067–0.132) | 0.061 (0.059–0.069) | 1.071 | 43840 → 40240 | 0.918 | 2 | 18 → 20 | 103 → 121 | 3 → 4 | 11 → 18 | 0 |
| shared F | 0.065 (0.061–0.078) | 0.077 (0.060–0.077) | 2.145 | 42736 → 40024 | 0.937 | 2 | 18 → 20 | 103 → 121 | 3 → 4 | 11 → 18 | 1 |
| sharedFull G | 0.081 (0.070–0.089) | 0.092 (0.079–0.113) | 1.441 | 47448 → 40648 | 0.857 | 2 | 21 | 117 → 122 | 3 → 4 | 16 → 19 | 0 |
| sharedFull F | 0.087 (0.078–0.098) | 0.167 (0.125–0.217) | 3.466 | 46344 → 40432 | 0.872 | 2 | 21 | 117 → 122 | 3 → 4 | 16 → 19 | 1 |
| manyShared G | 125.366 (111.341–336.348) | 138.037 (94.322–228.548) | 1.390 | 58929192 → 55386488 | 0.940 | 4000 → 5000 | 32048 → 39065 | 200005 → 270005 | 4 → 5 | 18000 → 34000 | 0 |
| manyShared F | 77.347 (66.163–94.350) | 120.469 (71.135–130.667) | 2.827 | 56721192 → 54954488 | 0.969 | 4000 → 5000 | 32048 → 39065 | 200005 → 270005 | 4 → 5 | 18000 → 34000 | 2000 |
| pipeline G | 446.625 (388.520–468.724) | 308.182 (197.791–339.724) | 0.871 | 261601904 → 196025688 | 0.749 | 100000 | 200292 | 1200006 | 1 | 300000 | 0 |
| pipeline F | 335.143 (301.169–437.615) | 282.850 (244.142–316.306) | 1.532 | 227503856 → 195213336 | 0.858 | 100000 | 200292 | 1200006 | 1 | 300000 | 1 |
| loop G | 2.568 (2.432–4.644) | 3.703 (3.515–5.807) | 1.821 | 1687272 → 1567256 | 0.929 | 0 → 1000 | 1001 → 1003 | 8008 → 16008 | 0 | 1002 → 2002 | 0 |
| loop F | 2.204 (2.035–5.585) | 3.747 (3.156–3.889) | 3.085 | 1687272 → 1567256 | 0.929 | 0 → 1000 | 1001 → 1003 | 8008 → 16008 | 0 | 1002 → 2002 | 0 |

The prefix and count regressions come from executing all callbacks. A full reader saves the former per-position bookkeeping. The replaced nested value costs more work even though allocation falls. To limit work on purpose, restrict the inputs first, or write a loop when the stopping point depends on the predicate. The original failing suffixes have separate regression tests in `CompleteCollectionTests`.
