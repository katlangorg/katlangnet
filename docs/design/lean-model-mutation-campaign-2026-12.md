# Lean-model mutation campaign — fixture and catalog repair (2026-12-03)

Tool: `scripts/run-lean-model-mutants.ps1`. Catalog: `scripts/lean-model-mutants.psd1`. Witness
module: `scripts/LeanMutationWitnesses.lean`.
Results (gitignored, machine-local): `artifacts/validation/lean-model-mutants-*/`.

The pilot report, `lean-model-mutation-campaign-2026-11.md`, is kept as it was written: what the
campaign answers, the verdict classes, the measurements of 2026-11-22 and the cadence recommendation
are there. This note records what had stopped working by `a345bc9a`, how the fixture is built now,
the catalog sites re-derived against the current evaluator, the new `parent-lookup` group and the
measurements of 2026-12-03; section 11 adds the case labels of 2026-12-04, section 12 the
nearest-declaration specification case, the lexical order and the body admission order of
2026-12-04, section 13 the duplicate refusal of 2026-12-05, section 14 the cadence decided on
2026-12-05: the catalog check in CI and the weekly campaign, section 15 the test of 2026-12-06
that runs the case labels and the `RequiredKillers` check on every pull request, sections 16 and 17 the
owner-parameter key fact and the `parent-lookup` rerun of 2026-12-07, section 18 the first weekly run on
GitHub, of 2026-12-06, section 19 the closure of gap G4 by host-parent cases on 2026-12-08, section 20 the
owner-parameter fact through the property access, section 21 the runner's selector precedence and the
retirement of the hand-run label check, both of 2026-12-08, section 22 the incoming check of 2026-12-09,
section 23 the duplicate name rule of 2026-12-10, under which three entries lose their corpus killers, and
section 24 the removal of 2026-12-12 of the arms those entries mutated, with the entries.
Section 25 covers the second weekly run and the change to corpus scheduling, and section 26 the two
NEED-04 entries re-derived on 2026-12-16 for the repeated-name rule of that date. Where the two
disagree about the fixture, a catalog entry, a count or a duration, this note is the current one.

## 1. What had stopped working at `a345bc9a`

Four separate things. The first three were found with the committed tool before any edit, the
fourth by the first complete run of the repaired one:

1. **The fixture did not build.** `lean/CoreTests/HostParentDifferential.lean` imports
   `KatLangArityLaws.BreakpointReplay` since `f64d8c89` (2026-12-02), which imports
   `KatLangArityLaws.EvaluatorDialogue` and `KatLangArityLaws.EvaluatorCore`. The runner copied one
   fixed support module, `CoreTests/StructuralIdentity.lean`, and built `KatLang
   CoreTests.StructuralIdentity`. In that fixture the unmodified host-parent corpus stops at its
   first line (`CoreTests/HostParentDifferential.lean:1:0: error: unknown module prefix
   'KatLangArityLaws'`; the runner's two steps repeated by hand on the files of `a345bc9a`), so the
   baseline was not clean and no mutant was measured.
2. **Three anchors matched nothing.** `-CheckCatalog` on the committed catalog reported
   `compare-preevaluate`, `compare-short-circuit` and `need04-pending-before-anchor` as "matches 0
   times" and the other fourteen as applying. Issue #204 (`108268c7`, 2026-11-23) rewrote all three
   sites.
3. **One anchor matched once, which alone shows nothing about reachability.**
   `select-demand-all-first` had no witness. Its earlier anchor is the precedent: the loop of
   `selectWith` matched exactly once from `108268c7` until `c474cfc4` while the `.index` arm no
   longer ran it (section 4 of the pilot report).
4. **A second anchor matched once at a decision no source program observes any more.**
   `map-right-to-left` reordered the eager loop of `EvalBody.evalMapCounted`. With the fixture
   repaired it applied, built and survived all four corpora (0 / 0 / 0 / 0, run
   `lean-model-mutants-20261203T141720Z-43180`), where the pilot had it killed by 3 / 0 / 3 / 0.
   Issue #204 again: `map` now builds a list of deferred positions (section 3).

## 2. The fixture now

**Imports are read, not listed.** For each corpus the runner reads the `import` commands of the
module's header and copies every imported module that exists under `lean/`, transitively; a name
with no file there is a toolchain module. The model is never among them: its copy is written per
candidate. Nothing else is copied, so the fixture holds exactly what the measured modules need:

| Corpus | Module | `#guard` commands | Local modules it imports (dependency order) |
| --- | --- | --- | --- |
| LanguageSpec | `lean/LanguageSpecCases.lean` | 825 | none |
| SemanticExplorer | `lean/SemanticExplorerCases.lean` | 3,229 | none |
| SEM-2C | `lean/CoreTests/SemanticGeneratedCases.lean` | 910 | none |
| HostParent | `lean/CoreTests/HostParentDifferential.lean` | 2,196 | `CoreTests/StructuralIdentity.lean`, `KatLangArityLaws/EvaluatorDialogue.lean`, `KatLangArityLaws/EvaluatorCore.lean`, `KatLangArityLaws/BreakpointReplay.lean` |

The run's record states the list it derived (`fixture: ...`), and `results.json` holds every copied
file's digest and origin (`fixtureInputs`, `fixtureOrigins`).

**Imports are rebuilt for every candidate.** They depend on the model. The runner builds the model
(`lake build KatLang`), then each corpus's imports as explicit module targets (`lake build
+CoreTests.StructuralIdentity +KatLangArityLaws.EvaluatorDialogue ...`) before elaborating the
corpora (section 25). Each import build has its own log (`<candidate>-<corpus>-imports.log`), its
own baseline time and its own deadline.

**A proof module that rejects a mutant is not a kill.** Three of the host-parent corpus's imports
are proof modules, and a proof can fail for a mutated model where no program behaves differently, or
simply because its script follows the text of the definition. When a corpus's imports do not build,
that corpus is not elaborated and reports no guard (`ImportsFailed`). The summary names the module
and the first error with its Lean source location. Such a mutant is Killed only if another corpus has a
failing guard, otherwise Inconclusive, and the run fails. The remedy is to write the substitution
in a form the imports still build against (section 3, the two rewritten substitutions), not to
count the rejection.

**Control modules may import local modules.** The witness module and every `-ControlModules` file
are copied to `Controls/` and get the same treatment: their imports are copied from the working
tree and built for each candidate. An existing guard module can therefore run as a control beside
the witnesses. If its proof imports reject the mutant, the control is reported `ImportsFailed`; a
control never decides a verdict, and that outcome does not fail the run.

**Witness ids are checked before anything is built.** A `Witnesses` id must be the label the run
gives a guard of the witness module (the `-- <id>:` line above it). `-CheckCatalog` reports an id
that is no such label as INVALID, and a run stops on it before the baseline. Since 2026-12-04 a
`RequiredKillers` id is checked the same way against the corpora, and a bracket that opens the text
after the colon (`-- id: [a, b] ...`) is no longer read as part of the label (section 11).

**Current model, historical corpus.** `-CorpusRevision <commit>` still means: the working tree's
model against the corpora of that commit. The corpora and the modules they import now both come
from the commit; the configuration, the model and the controls with their imports come from the
working tree. One workspace holds one file per module, so a module wanted from both sides with
different contents is refused before the baseline. A corpus of that commit which the current model
cannot run is a property of the revision, and the run reports it as such:

| What fails on the unmodified model | Without `-CorpusRevision` | With `-CorpusRevision` |
| --- | --- | --- |
| the model build, a control, a control's imports | baseline failure, no mutant runs | baseline failure, no mutant runs |
| Lean aborts while running a corpus | baseline failure, no mutant runs | baseline failure, no mutant runs |
| a corpus: its imports do not build, it does not elaborate, or a guard fails (for a commit also: it has no such file) | baseline failure, no mutant runs | that corpus is **Incompatible**: listed in its own section of `summary.md` and in `incompatibleCorpora`, left out of every mutant's steps; the mutants are measured over the other corpora (`measuredCorpora`), and the run ends nonzero with "corpus revision <commit>: <corpus> is incompatible with the current model: ..." |

An incompatible corpus is thus never a baseline failure of the candidate and never a mutant
outcome. `Expect` is not enforced for a historical run, as before. Section 7 has the measured cases.

## 3. The re-derived sites

For each site: the rule (unchanged in the catalog), the decision in the current model, the
substitution, and the evidence that the substitution lands on a decision a run reaches. Line numbers
are `lean/KatLang.lean` at `a345bc9a`. A witness is a guard of the witness module that passes on
the unmodified model and fails under the mutant. The witnesses of this section run whole programs
through the public run (`runResultM` from `EvalState.empty`) and read the outcome together with the
`tick()` counter of the exit state.

### Comparison chains: `compare-preevaluate`, `compare-short-circuit`

Rules: a chain evaluates each operand exactly once, in written order, and evaluates every operand
also after a link is false (`syntax.md`, comparison chains). The decision is the link loop
`EvalBody.evalComparisonLinksCounted` (line 14336), the only caller of `applyComparison` for a
chain; `EvalBody.evalComparisonCounted` enters it for every `.comparison` expression. Issue #204
put the whole-value read of an `==` / `!=` link between the operand's evaluation and the
comparison, so the two adjacent lines both anchors used no longer exist. The anchor is now the head
of the link arm with the operand's evaluation (line 14339, one match):

```lean
    | link :: rest => do
        let next <- rec.eval link.operand ctx env
```

Both substitutions are unchanged in substance: `compare-preevaluate` evaluates every later operand
right after the link's own, `compare-short-circuit` returns `false` before the operand when an
earlier link did not hold.

| Mutant | Witness | Unmodified model | Under the mutant |
| --- | --- | --- | --- |
| `compare-preevaluate` | `compare_chain_operands_once`: `0 < tick() < tick()` | `true`, 2 ticks | fails (the last operand runs twice) |
| `compare-short-circuit` | `compare_chain_evaluates_past_false_link`: `2 < 1 < tick()` | `false`, 1 tick | fails (the last operand never runs) |

### NEED-04, the mixed schedule: `need04-pending-before-anchor`

Rule: the first value-only occurrence of a repeated name demands its own VALUE before the earlier
pending callable VALUEs, which follow in occurrence order (`call-by-need.md`, NEED-04). The decision
is the value-only arm of `NeedBinder.bindName` (line 9419): `own` is read first, and `checkAnchor`
then reads `group.pending` in order. Since issue #204 repeated-name agreement compares whole values,
so both reads are `capabilities.whole` (the VALUE demand, then the value materialized) where the
earlier anchor named `capabilities.value`. The anchor is the same three lines with the current read
(one match), and the substitution demands the pending cells through that same read before `own`,
so the order is the only thing it changes.

Witness `need04_anchor_value_before_pending`: `Same(x, x) = x` / `P = tick() * 0 + 5` /
`Same(P, tick() + 4)`. On the unmodified model the value-only occurrence runs first (`1 + 4`), the
pending `P` second (`2 * 0 + 5`): 5, 2 ticks. Under the mutant `P` runs first and the value-only
occurrence is `2 + 4`: the agreement fails.

### Postfix selection: `select-demand-all-first`

Rule: selection demands and validates each selector left to right, and an invalid position ends it
before a later selector is demanded (`call-by-need.md`, selective reads; Q-81 in
`sequences-lists-and-calls.md`). `c474cfc4` made `selectMany` (line 5512) the one loop;
`selectWith`, `selectPositionsWith` and `selectViewWith` instantiate it, and the `.index` arm of
`evalCounted` runs the last two. The anchor (line 5515) was already re-derived with that change.
What it lacked was evidence that the arm reaches the loop for each kind of receiver. The witnesses
are the EFFECTFUL and OUT OF RANGE cases of the existing selector guards,
`lean/KatLangArityLaws/SelectionLoopGuards.lean`, restated over the model alone, plus the one
receiver kind that module does not run through a whole program (a retained collector):

| Witness | Program | Unmodified model |
| --- | --- | --- |
| `select_list_selectors_in_order` | `[tick(), tick()][tick(), tick() - 3]` | `2, 4`, 4 ticks |
| `select_stops_before_later_selector` | `[tick(), tick()][5, tick()]` | `badIndex`, 0 ticks |
| `select_filter_selectors_in_order` | `Big(n) = tick() > 0 and n > 2` / `F = [1, 2, 3, 4].filter(Big)` / `F[tick() - 1, tick() - 4]` | `3, 4`, 6 ticks |
| `select_view_selectors_in_order` | `Capture(meta op) = op` / `Add(a, b) = a + b` / `R = Capture(Add(tick(), tick()))` / `R.Arguments[tick(), tick() - 2]` | `2, 2`, 3 ticks |
| `select_collector_selectors_in_order` | `Pick(*xs) = xs[tick(), tick() - 2]` / `Pick(tick(), tick())` | `2, 2`, 3 ticks |

All five fail under the mutant. Four exercise different receiver paths through the production
`.index` arm. The fifth uses a list again and checks that an invalid position stops the next demand.

The existing module itself was run as a control beside them (run
`lean-model-mutants-20261203T152214Z-34780`). It passes on the unmodified model and cannot observe
this mutant: it imports the selection theorems, and the laws file does not build against the
changed loop. The first diagnostic at `KatLangArityLaws.lean:1791` prints the nonempty list
`cell :: rest`. It belongs to `selectMany_step`, whose `rfl` also fails at line 1800.
The control reports `ImportsFailed`. Under the unrelated
`map-right-to-left` in the same run its twelve imported modules build and all its guards pass, so
the rejection is specific to the changed step equation on this pair of mutants. Section 6 lists
the corpus cases that independently observe the resulting behavior.

### `map` callback order: `map-right-to-left`

When a run returns a mapped list of known positions, whole-value materialization reads those
positions left to right. Callbacks for positions first demanded by that read run in the same order
(`sequences-lists-and-calls.md`, lazy collections and pipelines; F03). Since issue #204 `map` invokes nothing
when it is called: `LazyList.mapItems` allocates one deferred position per source position, and a
position runs its callback when it is read (`mappedBuiltin`). The callbacks therefore run in the
order of the read, which for a run result is the materialized form: "a list's positions read in
order" in the `materializedBuiltin` step of `applyBuiltinCounted` (line 13488).

The earlier anchor, the eager `mapLoop` of `EvalBody.evalMapCounted`, still matches once. A source
program reaches that loop from the step of ONE mapped position, with a one-item collection, where
"the rest before the item" changes nothing; its other two callers serve a callback that has no cell,
which the model's own comment calls the hand-built fixture seam. That is why the substitution
survived every corpus. (Since the owner decision of 2026-12-05 such a callback builds the lazy stage
too, and the step is the loop's only caller.) The entry is re-derived at the read (one match):

```lean
            | .listValue items => do
                pure (Result.listValue (<- items.mapM position), 1)
```

becomes `(<- items.reverse.mapM position).reverse`: the same positions and the same result shape,
read from the last to the first. It changes every list a run materializes, not only a mapped one,
so the entry keeps the `map` case as its required killer.

Witness `map_callbacks_in_collection_order`: `F(x) = x * 10 + tick()` / `[1, 2].map(F)` is
`[11, 22]` with 2 ticks on the unmodified model and fails under the mutant, which reads the second
position first. No other witness fails under it: the selection witnesses read positions by index,
not through materialization.

### Two substitutions rewritten so that the host-parent corpus is measured

With the imports in the fixture, two existing mutants built as models but were rejected by a proof
module the host-parent corpus imports (found by building the import closure against each catalogued
substitution by hand, before the first run), which would have left that corpus unmeasured for them.
Both substitutions now build against those imports. The `take` mutation makes the same element
demand. The repeated-name mutation also materializes the cell's value through `capabilities.whole`,
so it can force positions of a lazy list. Its scalar witness isolates the premature demand.

| Mutant | Earlier substitution | Rejected by | Now |
| --- | --- | --- | --- |
| `need04-reference-value-at-once` | `let _ <- capabilities.value address` | `KatLangArityLaws/EvaluatorCore.lean:602`: the binder's monotonicity proof has no case for a `capabilities.value` read at that point (`unsolved goals`) | `let _ <- capabilities.whole address`, the read repeated-name agreement makes since issue #204 |
| `take-first-element-before-count` | `discard ((slice.take 1).mapM rec.demandNeedRecursive)` | `KatLangArityLaws/EvaluatorDialogue.lean:447` (`evalStep_sequential`): the request-order proof has no case for `discard` or `mapM` over a recursive demand (`unsolved goals`) | a `match` on the slice with a plain bind of `rec.demandNeedRecursive first` |

`need04-reference-value-at-once` also gained a witness, `need04_reference_group_demands_no_value`
(`Same(x, x) = 0` / `P = tick()` / `Same(P, P)`: 0, 0 ticks). Until now its only evidence was the
host-parent corpus, because the specification corpus aborts under it (the pilot report, section 5).

## 4. The `parent-lookup` group

`a21e4336` made `parentProperty?` (line 4208) the one structural parent declaration search:
`lookupInParentsDirect` and `lookupInParentsStructuralProperty` (line 7918) are derived from it, and
the ownership-first chain `lookupLexicalPropertyRaw` consumes the latter. Its rule
(`ownership-and-lookup.md`, ownership-first lookup) has three decisions: the NEAREST declaring
level, that level's FIRST declaration of the name, and the declaring level returned as found (the
member wired under it, the owner rebuilt from it). Since 2026-12-10 the public admission check refuses
every tree in which a level declares a name twice, before any lookup runs (section 23), so the second
decision is not observable through a program. From 2026-12-05 to 2026-12-12 every consumer of the walk
also refused such a selection itself (section 13); section 24 records the removal of that refusal.

The existing guards of those decisions are `lean/KatLangArityLaws/ParentPropertyLookupGuards.lean`.
Run as a control, that module cannot observe a mutant of the walk, because it imports the theorems
about it: under every substitution in `parentProperty?` or `lookupInParentsStructuralProperty` the
import `KatLangArityLaws.ParentPropertyLookup` does not build (`parentProperty?_equation`, proved by
`rfl`, or `lookupInParentsStructuralProperty_eq_some_iff`). The witness module exercises the
guard module's chain against the model alone (`parent_lookup_*`). The `parent_program_*` witnesses
exercise the nearest declaration, first duplicate and member wiring through the public run. For
the rebuilt owner, the independent whole-program evidence comes from the cache cases in section 6.

Seven scratch mutations were measured (run `lean-model-mutants-20261203T130948Z-41540`, a scratch
catalog, with the existing guard module as a control; baseline clean). Failing guards are
LanguageSpec / SemanticExplorer / SEM-2C / HostParent:

| Scratch mutation | Decision | Verdict | Failing guards | Promoted |
| --- | --- | --- | --- | --- |
| outermost declaring level wins | nearest level | Killed | 0 / 1 / 0 / 6 | `parent-lookup-outermost-level` |
| a level's last declaration wins | first duplicate | **Survived** | 0 / 0 / 0 / 0 | `parent-lookup-last-duplicate` (gap G3; retired 2026-12-05, section 13) |
| an outer hit is returned with the starting level | declaring level | Killed | 27 / 4 / 3 / 353 | `parent-lookup-start-level` |
| the member is wired under the starting level | declaring level (member) | Killed | 0 / 2 / 3 / 20 | `parent-lookup-member-under-start` |
| the owner is the wrapper `Algorithm.forOpens level` | declaring level (owner) | Killed | 3 / 3 / 0 / 27 | `parent-lookup-owner-wrapper` |
| the rebuilt owner drops the level's parameters | declaring level (owner) | **Survived** | 0 / 0 / 0 / 0 | no program witness (section 12) |
| `lookupLexicalPropertyRaw` consults opens before the parent chain | (another rule) | Killed | 2 / 2 / 0 / 110 | `lexical-opens-before-parents` since 2026-12-04 (section 12) |

Five were in the catalog as the opt-in group `parent-lookup` (`-Groups parent-lookup`; no default
includes it): one per decision, and three for the declaring level because its three consumers fail
different cases. Measured again from the catalog they give the same counts (section 6). From 2026-12-05 to
2026-12-12 the group held six, the duplicate entry replaced by two that dropped the refusal (section 13);
since 2026-12-12 it holds the other four (section 24). Two were not in the catalog on 2026-12-03:

- **The parameterless owner.** Only the direct guard `parent_lookup_owner_is_declaring_level`
  tells it apart. Three whole programs written against it gave the same result on the unmodified
  model and under the mutation, so whether any program can observe the rebuilt owner's parameters
  is undetermined. An entry that may be equivalent would be a standing "Survives" with no witness
  to track (follow-up 3). Section 12 gives the 2026-12-04 search bound and the cache-key equality.
- **Opens before parents.** It changes the order of two passes of the lexical chain, a different
  rule that the hunt's cases already name (`hunt-open-owner-walk-before-opens`,
  `hunt-open-prelude-before-opens`), and it costs 762 s per run (the host-parent corpus slows to 523
  s under it). The witness `lexical_program_parent_before_open` stays in the witness module as a
  control of that order; no catalog entry requires it. Since 2026-12-04 it is the entry
  `lexical-opens-before-parents` of the opt-in group `lexical-order` (section 12).

## 5. Gaps: missing differential witnesses

The pilot's G1 and G2 are closed (the pilot report, section 6). G3 below is closed by the owner
decision of 2026-12-05 (section 13), and G4 (section 12, the order of the body admission) by the
host-parent cases HP-41 of 2026-12-08 (section 19):

| Gap | Rule before the decision | Original witness | Model on 2026-12-03 | Under `parent-lookup-last-duplicate` |
| --- | --- | --- | --- | --- |
| G3 | within the declaring level the search selects the level's FIRST declaration of the name | `parent_lookup_first_duplicate`: the chain's `D` is declared twice in one level (identity slots 11, 12) | 11 | fails |
| G3 | | `parent_program_first_duplicate`: `Mid = { D = 1 / D = 2 / Leaf = D / 0 }` / `Mid.Leaf`, a host-built tree | 1 | fails |

On 2026-12-03 the mutant survived every corpus guard. The two standalone witnesses detected it.
The parser rejects a repeated property name and body entry reports `duplicateProperty`, so the
program witness used a host-built parent whose body the lookup never entered. On 2026-12-05 the
owner chose refusal for that lookup. The program witness now requires `duplicateProperty "D"`
(`parent_program_duplicate_refused`). Section 13 records the retirement of the original mutant
and the measurements for its two replacements.

| Gap | Rule | Witness | Unmodified model | Under `admission-missing-output-first` |
| --- | --- | --- | --- | --- |
| G4 | admission reports a duplicate before checking for missing output | `admission_read_duplicate_before_missing_output`: `Mid = { D = 1 / D = 2 }` (host-built, no output) / `Mid` | `duplicateProperty "D"` | `missingOutput` |
| G4 | same admission order | `admission_block_row_duplicate_before_missing_output`: the same body as the program's anonymous row | `duplicateProperty "D"` | `missingOutput` |

Until 2026-12-08 only these two witnesses detected the mutant. Since then the host-parent cases HP-41a
and HP-41b carry the same two programs through both engines, and the entry is `Killed` with them as its
required killers (section 19).

G5 (section 22) stays open, and is permanent while the C# encoder refuses activations: no corpus program can
hold a host level that carries a runtime activation, so only the witness module detects
`admission-incoming-check-omitted`.

G6 (section 23) was open from 2026-12-10 to 2026-12-12 and is closed. The duplicate name rule refuses at
admission every tree in which a level declares a name twice, so no corpus program reached the duplicate verdict
of the parent search or the order of the body admission, and only the witness module detected
`parent-lookup-duplicate-selects-first`, `parent-lookup-duplicate-selects-last` and
`admission-missing-output-first`. The owner decision of 2026-12-11 removed the arms those entries mutated, and
the entries went with them (section 24).

## 6. Results at `a345bc9a`

Measured 2026-12-03 on Windows 11, 16 logical processors, Lean 4.35.0, one run at a time, with the
checkout holding only this change (the three files under `scripts/`). Every run reported the
repository snapshot and the copied inputs unchanged; the model's SHA-256 was
`C477A175950F094ACF11161FDE8501513463B8E637FA15F8129A369ECF253CA8` before and after each.

**Baseline.** In every run over the working tree's corpora, and in the run over the corpora of
`7dab236c`, the unmodified model passed every guard of the four corpora and of the controls (eight
baselines, 293–344 s each).

**The default groups** (`hunt-gaps`, `extension`; run `lean-model-mutants-20261203T155854Z-22628`,
every `Expect`, required killer and witness met, exit 0, 63 minutes). Failing `#guard` commands per
corpus; "s" is the mutant's whole step.

| Mutant | Verdict | LanguageSpec | SemanticExplorer | SEM-2C | HostParent | Witnesses that fail | s |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `select-demand-all-first` | Killed | 1 | 0 | 3 | 0 | the five `select_*` | 295 |
| `map-right-to-left` | Killed | 3 | 0 | 47 | 0 | `map_callbacks_in_collection_order` | 361 |
| `compare-preevaluate` | Killed | 1 | 0 | 0 | 0 | `compare_chain_operands_once` (and `compare_chain_evaluates_past_false_link`) | 320 |
| `need04-reference-value-at-once` | Killed | Lean aborted | 0 | 0 | 22 | `need04_reference_group_demands_no_value` (and `need04_anchor_value_before_pending`) | 551 |
| `need04-pending-before-anchor` | Killed | 1 | 0 | 0 | 0 | `need04_anchor_value_before_pending` | 425 |
| `take-not-a-retained-reader` | Killed | 3 | 0 | 0 | 0 | (the three `take_*`) | 308 |
| `take-first-element-before-count` | Killed | 2 | 0 | 0 | 0 | the three `take_*` | 316 |
| `decon-target-call-reruns-source` | Killed | 1 | 0 | 0 | 0 | `decon_target_call_twice`, `decon_target_call_after_read` | 300 |
| `cache-key-local-as-exported` | Killed | 0 | 0 | 0 | 4 | none | 296 |
| `cache-key-exported-as-local` | Killed | 3 | 0 | 3 | 40 | (the two `decon_*`) | 289 |

Witnesses in parentheses fail without being required by the entry. The killing cases of the
re-derived sites:

- `select-demand-all-first`: `hunt-selection-invalid-position-stops-before-later-selector` and the
  three variants of `sem2b/v2/sys/tick/select/receiver-first`.
- `map-right-to-left`: `hunt-builtin-map-callbacks-run-in-collection-order` (required),
  `hunt-exposure-dependent-property-evaluated-per-call`,
  `hunt-exposure-self-contained-property-fresh-in-every-call`, and 47 SEM-2C guards, the three
  variants of `sem2b/v2/sys/tick/callback/map` among them; the others are further cases whose
  result holds a list with effectful positions (`callback/filter`, `callback/reduce`,
  `loop/repeat-rows`, `member/carrier` and more).
- `compare-preevaluate`: `hunt-comparison-chain-operands-once`.
- `need04-pending-before-anchor`: `hunt-need-repeated-name-value-contribution-anchors`, now a
  required killer of the entry.
- `need04-reference-value-at-once`: 22 host-parent guards in 17 cases (HP-08g–j, HP-09d,
  HP-14g–n, HP-14s, HP-14t, HP-19z, HP-20f), measured now that the substitution builds against the
  corpus's imports; the specification corpus still aborts under it.

Thin margins, as in the pilot: `compare-preevaluate`, `need04-pending-before-anchor` and
`decon-target-call-reruns-source` each die to one guard, `select-demand-all-first` to one
specification guard and one SEM-2C case, `cache-key-local-as-exported` to one host-parent case.

**The opt-in groups** (`hunt-controls`, `parent-lookup`; run
`lean-model-mutants-20261203T170149Z-27664`, with the existing guard module
`lean/KatLangArityLaws/ParentPropertyLookupGuards.lean` as a second control; every `Expect`,
required killer and witness met, exit 0, 78 minutes).

| Mutant | Verdict | LanguageSpec | SemanticExplorer | SEM-2C | HostParent | Witnesses that fail | Existing guard module | s |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `while-left-to-right` | Killed | 7 | 3 | 13 | 0 | none | passes | 379 |
| `compare-short-circuit` | Killed | 1 | 4 | 0 | 0 | `compare_chain_evaluates_past_false_link` | passes | 374 |
| `repeat-count-first` | Killed | 2 | 2 | 0 | 0 | none | passes | 372 |
| `cache-pub-1-off` | Killed | 9 | 2 | 0 | 6 | none | passes | 381 |
| `view-count-demands` | Killed | 5 | 4 | 0 | 0 | none | passes | 369 |
| `binary-right-first` | Killed | 9 | 6 | 30 | 27 | none | passes | 364 |
| `cache-owner-d1-off` | Killed | 5 | 2 | 0 | 0 | none | passes | 311 |
| `parent-lookup-outermost-level` | Killed | 0 | 1 | 0 | 6 | `parent_lookup_nearest_level`, `parent_program_nearest_declaration` | imports rejected | 351 |
| `parent-lookup-last-duplicate` | **Survived** (expected, G3) | 0 | 0 | 0 | 0 | `parent_lookup_first_duplicate`, `parent_program_first_duplicate` | imports rejected | 375 |
| `parent-lookup-start-level` | Killed | 27 | 4 | 3 | 353 | `parent_lookup_declaring_level`, `parent_lookup_member_under_declaring_level`, `parent_lookup_owner_is_declaring_level`, `parent_program_member_in_declaring_level` | imports rejected | 304 |
| `parent-lookup-member-under-start` | Killed | 0 | 2 | 3 | 20 | `parent_lookup_member_under_declaring_level`, `parent_program_member_in_declaring_level` | imports rejected | 368 |
| `parent-lookup-owner-wrapper` | Killed | 3 | 3 | 0 | 27 | `parent_lookup_owner_is_declaring_level` | imports rejected | 368 |

"Imports rejected" is the control's `ImportsFailed`: `KatLangArityLaws/ParentPropertyLookup.lean`
does not build against the mutant, at `parentProperty?_equation` (lines 77 and 80, "Tactic `rfl`
failed") for the three substitutions in the walk and at
`lookupInParentsStructuralProperty_eq_some_iff` (line 255, "Application type mismatch") for the two
in its consumer. Under the seven mutants of other rules the module builds and every guard passes.

The seven `hunt-controls` mutants are killed as in the pilot, three of them by more guards
(`cache-pub-1-off` 9 / 2 / 0 / 6, `binary-right-first` 9 / 6 / 30 / 27, `cache-owner-d1-off`
5 / 2 / 0 / 0). The killing cases of the `parent-lookup` group:

- `parent-lookup-outermost-level`: `special__huntA12Shadow1Sh06UserIfInLoop` (a user `if` that
  shadows the prelude's) and the host-parent cases HP-02b, HP-04a and HP-11c. Every LanguageSpec
  guard passes under this mutation (follow-up 1; since 2026-12-04 the specification case
  `ownership-nearest-property-declaration-wins` fails under it, section 12).
- `parent-lookup-start-level`: 387 guards, among them `reference-head-resolves-in-its-own-scope`,
  the three variants of `sem2b/v2/sys/tick/owners/chain` and 353 host-parent guards. It is the
  broad control of the group: every read of an ancestor's declaration from a nested level.
- `parent-lookup-member-under-start`: `special__huntGenExpoAX0003Pair`,
  `special__huntGenExpoAX0005Pair`, the three variants of `sem2b/v2/sys/tick/owners/chain` and ten
  host-parent cases (HP-06c, HP-06d, HP-09d, HP-11c, HP-13a, HP-19l, HP-19m, HP-19r–t). No
  LanguageSpec guard.
- `parent-lookup-owner-wrapper`: `hunt-cache-carrier-call-fresh-bare-read-target`,
  `hunt-cache-carrier-own-member-and-forwarded-read`,
  `hunt-cache-explicit-call-establishes-inner-reads-cached`, three SemanticExplorer cache cases
  (`special__huntA3Cache1C02CollectingAliasOnce`, `...C03AliasRead`, `...C04AliasCallEstablishes`)
  and 27 host-parent guards.
- `parent-lookup-last-duplicate`: no corpus guard (section 5).

Counted over both runs: 22 mutants, 21 killed, 1 survived as recorded, none invalid, timed out or
inconclusive. Every substitution builds as a model, and every corpus's imports build against every
mutant, so no corpus went unmeasured except the specification corpus under
`need04-reference-value-at-once`, which Lean aborts.

**Runs that did not complete as expected**, kept because they are how two of the defects were found:

- `lean-model-mutants-20261203T141720Z-43180`, the default groups before the `map` entry was
  re-derived: nine entries as above, `map-right-to-left` Survived (0 / 0 / 0 / 0), exit 1.
- `lean-model-mutants-20261203T140143Z-54596`, stopped by hand after its first mutant: the run
  reported two `select_*` witnesses as not failing although their guards had failed, because their
  comment lines began with a bracket after the id and were labelled with it. The comments were
  reworded and the id check of section 2 added.

## 7. Older corpus revisions

Three runs of `compare-short-circuit` with `-CorpusRevision`, each against the working tree's
model. They show the three outcomes a revision can have; `Expect` is not enforced in any of them.

| Run | Corpora of | Its host-parent corpus against the current model | Reported as | The mutant | Exit |
| --- | --- | --- | --- | --- | --- |
| `...T153814Z-51012` | `f64d8c89~1` (`16ad4b03`) | imports `CoreTests.StructuralIdentity` only and does not elaborate: 753 errors, the first `Unknown identifier NeedPlan.setInvocation` at line 317 (`385856d6` removed that operation) | Incompatible (`OtherErrors`) | Killed, 1 / 4 / 0 over the three other corpora | 1 |
| `...T154400Z-46152` | `c474cfc4~1` (`d6de3b3d`) | its imports, taken from that commit, do not build: `KatLangArityLaws/EvaluatorDialogue.lean:360:94`, unsolved goals in `Proofs.KatLang.selectPositionsWith` (that commit's proof, written before `selectMany` existed) | Incompatible (`ImportsFailed`) | Killed, 1 / 4 / 0 over the three other corpora | 1 |
| `...T154853Z-31768` | `7dab236c` | elaborates cleanly with the imports of that commit (neither changed since) | compatible | Killed, 1 / 4 / 0 / 0 | 0 |

In the first two the baseline row of `summary.md` is Clean with `Incompatible` in the host-parent
column, `baseline.problems` is empty, the corpus stands in the section "Corpora of <commit> that
the current model cannot run", and the run ends with "corpus revision <commit>: HostParent is
incompatible with the current model: ...". The mutant's verdict and its killing cases
(`comparison-chain-is-eager-after-false`, `special__chainInvalidLater`,
`special__chainErrorAfterFalse`, `special__huntGenFaultsAF0008`) are the same in all three, and its
witness `compare_chain_evaluates_past_false_link` fails in each.

A fixture that would need one module in two versions is refused before the baseline:
`-CorpusRevision c474cfc4~1 -ControlModules lean/KatLangArityLaws/SelectionLoopGuards.lean` stops
with "lean/KatLangArityLaws/EvaluatorCore.lean is imported from commit d6de3b3d... and from the
working tree, which hold different versions of it; one fixture cannot serve both".

The older statement that a mutant "survived the corpora of" a revision therefore now needs the
revision to be compatible, or names the corpora it was measured over. The pilot report's historical
runs (its sections 5 and 6) predate the host-parent import and were all four-corpus runs.

## 8. Runtime

A step is now about five minutes where the pilot measured about two, because the host-parent
corpus grew from 648 to 2,196 guards and brings three proof modules that are rebuilt per candidate:

| Step | Seconds (the eight baselines of 2026-12-03) |
| --- | --- |
| build the model | 26–32 |
| LanguageSpec | 22–26 |
| SemanticExplorer | 54–70 |
| SEM-2C | 26–30 |
| HostParent: its imports | 28–36 |
| HostParent | 131–166 |
| witness module | 2.4–3.2 |
| whole baseline | 293–344 |

A mutant takes 285–425 s, and `need04-reference-value-at-once` 527–551 s (Lean aborts the
specification corpus under it, as in the pilot). The default groups took 63 minutes, the opt-in
groups with a second control 78 minutes: about 2 h 20 min for all 22 entries. `-CheckCatalog` over
all four groups takes about two seconds.

```powershell
# Anchors, witness ids and required killers of every group (builds nothing)
pwsh -NoProfile -File ./scripts/run-lean-model-mutants.ps1 -CheckCatalog -Groups hunt-gaps,extension,hunt-controls,parent-lookup,lexical-order,body-admission

# The default groups: baseline and ten mutants, about an hour
pwsh -NoProfile -File ./scripts/run-lean-model-mutants.ps1

# The opt-in groups: baseline and eleven mutants, about an hour
pwsh -NoProfile -File ./scripts/run-lean-model-mutants.ps1 -Groups hunt-controls,parent-lookup

# The two opt-in groups of 2026-12-04 (section 12): baseline and three mutants
pwsh -NoProfile -File ./scripts/run-lean-model-mutants.ps1 -Groups lexical-order,body-admission

# One mutant with an existing guard module as a control beside the witnesses
pwsh -NoProfile -File ./scripts/run-lean-model-mutants.ps1 -Mutants select-demand-all-first -ControlModules lean/KatLangArityLaws/SelectionLoopGuards.lean

# The corpora of an earlier commit against the current model
pwsh -NoProfile -File ./scripts/run-lean-model-mutants.ps1 -CorpusRevision 7dab236c -Mutants compare-short-circuit
```

Each run leaves its scratch workspace (50–95 MB) under the system temporary directory; the record
names it.

## 9. Limitations

- The limitations of the pilot report (section 8) stand: the catalog is hand-picked (24 mutants
  since 2026-12-12), anchors are literal text, only the generated corpora decide a verdict, and only the Lean
  model is perturbed.
- A corpus whose imports reject a mutant is unmeasured for it. The catalog avoids this for every
  current entry, by measurement; a new substitution has to be tried against the imports, and a
  decision whose every formulation a proof module rejects cannot be measured on that corpus at all.
- The proof modules in the fixture are a dependency of the host-parent corpus, not a subject of the
  campaign. The run does not report which theorems a mutant falsifies, only that an import stopped
  building and where.
- The imports are found from the header's `import` commands. A module located any other way (a
  Lake glob, a generated file) would not be copied, and the corpus would then fail its baseline,
  which the run reports.
- A whole-program witness shows that one program reaches the edited decision. The five
  `select-demand-all-first` witnesses cover four receiver paths and early termination on a list.
- `-CorpusRevision` reports an incompatible corpus and measures the rest. It does not make an old
  corpus runnable: a revision whose corpora name an API the model no longer has stays unmeasured.

## 10. Follow-ups

1. **Nearest level, source side.** `parent-lookup-outermost-level` is held by one SemanticExplorer
   guard and three host-parent cases. A LanguageSpec case in which two user levels declare the name
   (`P = 1` / `Mid = { P = 2 / Leaf = P / Leaf }` / `Mid`, the program of
   `parent_program_nearest_declaration`) would state the rule where the specification is.
   Resolved 2026-12-04: `ownership-nearest-property-declaration-wins` (section 12).
2. **G3.** Decide whether a level that declares a name twice and is read without its body being
   entered is a state the language defines. If it is, a host-parent case pins the first declaration
   and the entry becomes `Killed`. If such a tree is to be refused, the choice is unobservable by
   rule and the entry is retired with that reason. G4 concerns a different observation at body
   admission. Both witnesses use host-built duplicates. A decision about which host trees belong
   in the differential corpus remains separate. Resolved 2026-12-05: the owner chose refusal
   (option 2); section 13.
3. **The rebuilt owner's parameters.** Decide whether any program observes them (section 4). If
   none can, the fact belongs in a theorem, not in the catalog. Section 12 records the four
   program probes, the inspection of evaluator consumers and the proof at the cache key. Partly
   resolved 2026-12-07: the cache-key fact is a tracked theorem (section 16); that no program observes
   the parameters still rests on the source reading of the consumers. On 2026-12-08 the property access,
   its production run and a static alias's terminal owner became theorems too (section 20); the source
   reading now covers only where the evaluator passes the owner record.
4. **Lookup order.** The parent chain before the opens pass has no catalog entry. The scratch
   mutation is killed (2 / 2 / 0 / 110); it would be the first entry of a group about the order of
   the lexical chain, if one is wanted. Resolved 2026-12-04: the opt-in group `lexical-order`
   (section 12).
5. **Case labels.** Resolved 2026-12-04. Of 154 flagged HostParent guards, 122 now name their
   program, seven helper or partition guards report their line, and 25 exporter checks already
   named the correct example. Section 11 compares the same mutations under both label rules.
6. **Cadence** (the pilot report, follow-up 4). `-CheckCatalog` in the Lean validation job would
   have reported the three unmatched anchors at `108268c7`, and now reports an unknown witness id.
   It cannot report an anchor that matches at a decision nothing observes (`select-demand-all-first`
   before `c474cfc4`, `map-right-to-left` until this note) or a fixture that no longer builds; only
   a run does. On 2026-12-05 the owner approved option 3, the check of every group on every pull
   request and push to `main` and a weekly run of the whole campaign (section 14).
7. **Runtime.** The host-parent corpus and its imports are more than half of every step (section
   8). If the campaign is to run on a schedule, measuring that corpus only for the entries whose
   decision a host-built scope can reach is the first thing to look at.

## 11. Case labels (2026-12-04)

Follow-up 5, rechecked at `e12c01bb`: no commit since `a345bc9a` changes one of the four corpora,
and the committed labelling reproduces every label recorded by the five final runs of 2026-12-03
(below). A failing guard was labelled by the nearest `-- ` line above it, reduced to its first
word. Over the four corpora (7,160 guards) that gave 260 guards a label that is not their case:

| Corpus | Guards | Labelled by a description fragment, now their case | Labelled with source text, now their case | Not a case, now `(line N)` |
| --- | --- | --- | --- | --- |
| LanguageSpec | 825 | 0 | 0 | 35 |
| SemanticExplorer | 3,229 | 0 | 35 (34 cases) | 36 |
| SEM-2C | 910 | 0 | 17 (10 cases) | 8 |
| HostParent | 2,196 | 122 | 0 | 7 |

- **HostParent.** The 154 guards of follow-up 5 are the 129 above plus the 25 guards of the
  exporter cross-check, which are correctly labelled by their example names (`zero`, `long-string`,
  ...) and keep them. The 122 are the guards of the eight known divergences HP-25a–h (`C#`: the
  last line of their three-line header), the `openPlanRouteStates` guard after a note in HP-25a–n
  (`R-1`), and the evidence blocks after the cases (`the`, `Every`, `one`, `pinned`, `Dropping`,
  ...: `-- R-1 admission evidence (HP-22t): ...`, `-- KL-07 acceptance (HP-17a / HP-17b): ...`), each
  of which pins one case's program and is now labelled with that case. No guard of HP-25a–h was
  labelled HP-25a–h before.
- **A bracket after the colon.** `-- root__l12: [1, 2]` was labelled `root__l12 [1, 2]`: the old
  pattern read a bracket that opens the source text as a member role (section 6: it is how two
  `select_*` witnesses went unreported in run `...T140143Z-54596`). 34 SemanticExplorer and 10
  SEM-2C cases were affected.
- **Not a case.** The error-constructor goldens (`Independent`), the KL-06 observation-state
  probes (`a`) and the machine-checked partition counts (`752`, `2808`, the last case's id) are
  guards of a module's own helpers. They are now `(line N)`.

Before the change, 52 cases of the corpora (8 HostParent, 34 SemanticExplorer, 10 SEM-2C) were the
label of no guard at all, so no `RequiredKillers` entry could name them, and a kill of one showed
only fragments. Now every case labels at least one guard: 752, 2,827, 735 (287 cases and 448
members) and 266, the corpora's own partition counts. The 24 witness labels are unchanged.

**The rule** (the runner's `Get-GuardCases` states it in full). A case header is a comment line
`-- <id>: ...`, `-- <id> [<category>]: ...`, `-- <id> [<role>]` or `-- <id>` alone. The first
header in a consecutive block of line comments names the case. Each generated program guard refers
to its case definition, even in a later evidence block. The runner ignores identifiers inside
strings and trailing line comments. Standalone witnesses and exporter examples use the header
above their guard group. An unnamed guard gets `(line N)`.

**Required killers are checked before anything is built.** A `RequiredKillers` id must be the
label of a guard of one of the working tree's corpora (a `(line N)` label names no case).
`-CheckCatalog` reports any other id as INVALID, and a run stops on it before the baseline; a
`-CorpusRevision` run, which does not enforce `Expect`, skips the check. With a scratch catalog,
`-CheckCatalog` accepted `HP-25a`, `HP-22t`, `HP-17b`, `root__lbt`, `sem2b/v2/sys/select/5`,
`sem2b/v2/sys/triple/meta+loop+async`, `sem2b/v2/sys/meta/0 [alpha-rename]` and `long-string`, and
refused `C#`, `the`, `R-1`, `Every`, `root__lbt [true]`, `(line 239)`, `hp-25a`, an unknown id and a
witness id. The stock `parent-lookup-owner-wrapper` entry now requires `HP-25a` alongside its
original LanguageSpec killer. The catalog check runs in CI (section 14); the label rules and the
positive and negative matching checks run in the .NET phase, in `LeanMutationRunnerCaseLabelTests`
(sections 15 and 21).

**The same mutations.** Labels do not enter a verdict or a count. Relabelling the failing guards
recorded by the five final runs of 2026-12-03 (`...T155854Z-22628`, `...T170149Z-27664` and the
reviewer's `...T182906Z-33656`, `...T184537Z-32612`, `...T194129Z-43308`) against the same corpora:
the old labelling reproduces every stored label, and under the new one every verdict, every
per-corpus count and outcome of the then-configured required killers and witnesses is the same.
Counting each mutant and source line once, 43 guard labels change, all host-parent: 10 under
`binary-right-first`, 13 under `parent-lookup-owner-wrapper`
(HP-25a–h among them) and 20 under `parent-lookup-start-level`.

**Live runs at `e12c01bb`** (the model, its proof imports and the scripts have changed since
`a345bc9a`; the corpora have not). The implementation-stage runs covered the default groups
(`lean-model-mutants-20261204T163029Z-34080`), `hunt-controls` (`...T175655Z-41016`) and
`parent-lookup` (`...T184629Z-49488`), the last two with `ParentPropertyLookupGuards.lean` as a
second control as in section 6. Each baseline is clean, each run exits 0 and reports the repository and
the copied inputs unchanged. All 22 entries have the verdicts, the per-corpus counts, the failing
guard lines and shared control outcomes of section 6, and every configured expectation is met.
The December 3 reviewer also used the optional `SelectionLoopGuards` control for
`select-demand-all-first` and `map-right-to-left`. Their corpus measurements are comparable
across both dates. The kill lists differ from
section 6's only in the labels above: `binary-right-first`
names 47 cases instead of 49 (its `the` and `Every` guards belong to cases it already kills),
`parent-lookup-start-level` 127 instead of 124 (HP-25a–f added; `the`, `Every` and `R-1` gone) and
`parent-lookup-owner-wrapper` 21 instead of 15 (HP-25a–h added; `C#` and `R-1` gone).

A run with a scratch catalog (`...T161103Z-38012`) measured the `parent-lookup-owner-wrapper`
substitution twice. Required to kill `HP-25a` and `HP-25h`, it meets its expectation; under the old
labelling those guards were `C#` and `R-1`, and the same entry would have failed. Required to kill
`HP-01a`, a case it does not kill, the run ends with "killed, but not by HP-01a".

**Limits.** The rule reads the forms the generators write. A hand-written control whose headers are
prose (`-- OUT OF RANGE: ...` in `SelectionLoopGuards.lean`) or `/- -/` blocks
(`ParentPropertyLookupGuards.lean`) gets `(line N)` for those guards. For standalone guards,
header-shaped prose can serve as a label. If a hand-written guard refers to multiple labelled
definitions, the runner picks the most recently defined one. The generated guards each observe
one program. `Guards` in `results.json` keeps each failing source line.

## 12. The nearest declaration, the lexical order and the body admission order (2026-12-04)

Follow-ups 1, 3 and 4, and the order of the refusals of the one body admission
(`ActivatedBody.admissionError?`, line 6981, a pure decision since `5f21ea3a`). The measurements are
from a scratch catalog of seven mutations (run `lean-model-mutants-20261204T213457Z-41696`, at
`f40754ce` with the working tree's corpora, the new specification case included). It used a scratch
control module of candidate witnesses beside the witness module. The baseline was clean (232 s);
the run exited 0 and reported the repository and the copied inputs unchanged. The four corpora
then held 826 / 3,229 / 910 / 2,271 guards.

**The specification case.** `ownership-nearest-property-declaration-wins`
(`conformance/features/lexical-ownership.json`) is the program of
`parent_program_nearest_declaration`: `P = 1` / `Mid = { P = 2 / Leaf = P / Leaf }` / `Mid` gives
`2`. The two levels are user-written scopes. The surface elaborator represents `Mid` as a
carrier alias and `Leaf` as a reference alias in the generated case. The hand-built witness uses
ordinary algorithm bodies at both positions. The surface probes give `1` when `Mid`
declares no `P`, `3` with a third level declaring `P = 3`, and
`S[2, 1]` for `Mid.Leaf, P`, a read of the root's `P` beside the nested one. Under
`parent-lookup-outermost-level` its guard fails, so the mutant is killed 1 / 1 / 0 / 6 (234 s), and
the LanguageSpec corpus states the rule. The case is now a required killer of the entry beside
`special__huntA12Shadow1Sh06UserIfInLoop` and HP-02b. Both witnesses still fail. Adding the case
regenerated `lean/LanguageSpecCases.lean` (889 cases, 753 guarded), the front-end decision corpus
(1,818 blocks) and the may-capture-calls corpus. The generator prompt and agent card were
regenerated too ("191 of the 889-case").

**The lexical order.** `lookupLexicalPropertyRaw` (line 8067) consults the opens of the chain only
after the whole owner walk has failed (`ownership-and-lookup.md`). Two formulations were measured:

| Mutation | Change | Verdict | Failing guards | Cases | Witnesses that fail | s |
| --- | --- | --- | --- | --- | --- | --- |
| swap, catalogued as `lexical-opens-before-parents` | the opens pass runs before the parent chain | Killed | 2 / 2 / 0 / 110 | 43 | `lexical_program_parent_before_open`, `lexical_program_parent_before_ambiguous_opens` | 585 |
| precedence only (scratch) | on a parent hit, try the opens pass with `evalAttempt`; select its provider on success and the parent on a miss or error | Killed | 2 / 2 / 0 / 6 | 7 | `lexical_program_parent_before_open` | 689 |

Both kill `hunt-open-owner-walk-before-opens`, `hunt-open-prelude-before-opens`,
`special__openAncestorPropertyWins`, `special__openBuiltinNameCollision`, HP-02c, HP-02d and HP-04b.
The swap also fails 36 further host-parent cases (HP-20h, HP-20i, HP-22b/c/e–h/j/m/n/r/z,
HP-24c/j/p, HP-25a–f/j/k/m/n, HP-26b/f/i–k, HP-27b–d, HP-28f/g). Their failing guards observe
the opens pass itself on reads the parent chain answers first: R-1 open-consumption records,
`localOnlyProperty` and `ambiguousOpen` refusals, cache entries and results. The swap is
catalogued: it is the exact inversion of the rule's order, its kills include every kill of the
other form, and it is faster. Its second witness, `P = 1` / `A = { public P = 2 }` /
`B = { public P = 3 }` / `Mid = { open A, B / Leaf = P / Leaf }` / `Mid` giving `1`, separates
the two forms. Under the swap the ambiguous opens refuse the read. Under the precedence-only form
the failure falls back to the parent, so only the first witness fails. The entry requires the two
specification cases as killers and is the group `lexical-order` (opt-in, like `parent-lookup`). The
host-parent corpus took 400 s under the swap, against 108 s in the baseline.

**The body admission order.** Duplicate property, then a clause family read as a value, then a user
body without written output (C#: `Evaluator.OutputRowsAccessError`, the same order). Three
reorderings were measured:

| Mutation | Verdict | Failing guards | s | Catalog |
| --- | --- | --- | --- | --- |
| missing output first | **Survived** | 0 / 0 / 0 / 0 | 235 | `admission-missing-output-first`, `Survives`, gap G4 |
| clause family first | **Survived** | 0 / 0 / 0 / 0 | 238 | no: equivalent, `conditionalFirst_eq` |
| clause family last | **Survived** | 0 / 0 / 0 / 0 | 242 | no: equivalent, `conditionalLast_eq` |

The two clause-family placements are the definitions `conditionalFirst` and `conditionalLast` of
`lean/KatLangArityLaws/BodyAdmissionDecision.lean`. The module proves both equal to the decision on
every algorithm. The clause-family constructor has no property list and cannot match the user-body
pattern `.mk _ _ _ _ [] _` for missing output (`conditional_refusal_exclusive`).
`BodyAdmissionDecisionGuards.lean` checks both reorderings over its fixtures. Its
`missingOutputFirstDecision` differs on exactly one of them, `dupNoOutput`.

Missing output first is observable only for a body that declares a name twice and has no written
output. The front end rejects that duplicate (`DuplicateProperty`). At the time of this run, no guard
of the four corpora distinguished the order on a host-built body. This was gap G4 (section 5), closed
on 2026-12-08 (section 19). A scratch probe compared the
readers of `Mid = { D = 1 / D = 2 }` (no output) on the model and on the mutant. The unmodified
model refuses with `duplicateProperty "D"` for the property read `Mid`, the list item `[Mid]`, the
program's anonymous row, the spread `Mid*`, `Mid.count` and `Mid + 1`. The mutant reports the
missing output for each (`spreadMissingOutput` for the spread). The call `Mid()` reports the
missing output in both models: the user-call driver (`EvalBody.evalNeedUserSupplyOutput`) checks
the callee's written output before the admission. The call `repeat(Mid, 1)` refuses `Mid` as no
algorithm in both. The entry's witnesses take two readers, the property read and the anonymous
row. The read and `[Mid]` were scratch candidates of the run above and failed under the mutant; the
anonymous row comes from the probe, and the run from the catalog below measures both witnesses.
The theorem `admissionError?_duplicate` states the order as well. Its module imports the evaluator
installation and is not part of the fixture, so the run does not measure it. The entry is the
group `body-admission` (opt-in).

**The rebuilt owner's parameters** (follow-up 3). The scratch mutation that rebuilds the owner in
`lookupInParentsStructuralProperty` without the level's parameters survived again (0 / 0 / 0 / 0,
239 s). Only the direct guard `parent_lookup_owner_is_declaring_level`, which compares the owner's
parameters, fails. Four whole programs under a parameterized level `F(x)` passed on both models:
two reads sharing one cache entry, an explicit call that establishes the entry, local-only
captured-parameter declarations and an alias terminal. The search also traced the owner from the
lookup result to its consumers at `f40754ce`.

1. **Where the owner goes.** The rebuilt owner is read only as `ResolvedProperty.owner`, which
   the lexical value read (`EvalBody.lookupLexicalValueProperty`) carries into a binding terminal.
   The static alias chase also carries the last binding to its terminal. A bare read passes the
   owner through `terminalAccess`. A structural member read through an alias uses
   `AliasTerminal.ownerOr` in `EvalBody.evalDotCallCounted`. The other paths are the CACHE-PUB-1
   written callee origin (`EvalBody.writtenCalleeBinding?`) and the string receiver
   (`EvalBody.evalDotStringReceiverValue`). The owner that `admitMember?` inspects on an open hit
   comes from the open provider. The traced evaluation paths hand the rebuilt owner to
   `evalZeroArgPropertyAccessCounted`, whose publication (`EvalBody.zeroArgPropertyPublication`)
   reads it only to form `zeroArgPropertyCacheKey` (line 7076).
2. **What the key reads.** The key reads the owner only through `propertyKeyOwner
   owner.asScopeCtx` (the declaration id and `cacheScopeShape`), `hostChain` and `componentChain`.
   A scratch Lean lemma proves that each of the three is the same with the parameter list replaced by
   `[]`, so the production owner and the mutant's give the same key at every level
   (`mutant_owner_same_key`; axioms `propext` and `Quot.sound`). A control guard in the same file
   shows that the key does separate two declaration ids.

The direct lookup guard distinguishes the returned owner record. For public program evaluation,
the four corpora and four probes yielded no distinguishing observation. The lemma covers every
zero-argument property key formed with the rebuilt owner. Extending that conclusion to all
executions relies on the source inspection in step 1. This bound leaves the mutation outside the catalog.

**Runtime.** A step took 234–242 s for the five mutations that do not touch the opens pass, against
285–425 s on 2026-12-03. The fixture did not shrink (the host-parent corpus grew from 2,196 to 2,271
guards); the difference was not investigated. The swap took 585 s and the precedence-only form
689 s.

**From the catalog.** Run `lean-model-mutants-20261204T223202Z-28212` measured the three entries
from the catalog as changed here, with the witness module as the only control. The baseline was
clean (236 s), the run exited 0, and it reported the repository and the copied inputs unchanged
(model SHA-256 `4D384EAD39F957305237EBF61079030E398F6F8F6E7B2BBB13E390BFF1684E89`). Every
`Expect`, required killer and witness was met:

| Entry | Verdict | Failing guards | Witnesses that fail | s |
| --- | --- | --- | --- | --- |
| `parent-lookup-outermost-level` | Killed | 1 / 1 / 0 / 6 | `parent_lookup_nearest_level`, `parent_program_nearest_declaration` | 235 |
| `lexical-opens-before-parents` | Killed | 2 / 2 / 0 / 110 | `lexical_program_parent_before_open`, `lexical_program_parent_before_ambiguous_opens` | 591 |
| `admission-missing-output-first` | **Survived** (expected, G4) | 0 / 0 / 0 / 0 | `admission_read_duplicate_before_missing_output`, `admission_block_row_duplicate_before_missing_output` | 236 |

The kill lists are those of the scratch run. The catalog now holds 24 entries in six groups;
`-CheckCatalog` over all six accepts every anchor, witness id and required killer.

## 13. The duplicate refusal: gap G3 closed (2026-12-05)

**The decision.** Follow-up 2 asked whether a level that declares a name twice, read without its body
being entered, is a state the language defines. The owner chose option 2 on 2026-12-05: refuse it. When
the NEAREST level declaring the requested name declares it more than once, a child's lookup through that
level reports `duplicateProperty` for the name instead of selecting either declaration, since selecting one
would make the other unreachable on that route. The judgment is local to the requested name and that level:
a unique declaration in a nearer level still shadows every farther one, duplicates included, and a duplicate
of another name in the declaring level refuses nothing. The parser's `DuplicateProperty` and the body
admission (`ActivatedBody.check`) are unchanged, and so is the declaring level of a successful lookup.

**The model.** The decision is `parentPropertyDuplicate?` (`declaresMoreThanOnce` over the level
`parentProperty?` returns). Three consumers of the walk ask it: the value read (`lookupLexicalPropertyRaw`,
after a parent-chain hit and before any open), an `open` target's head (`openTargetHeadDuplicate?`, asked by
`resolveOpen` before the path) and a static reference's head in an open target's structure (`openStructure`).
The head check sits in `resolveOpen` because `resolveAlgForOpen` is the subject of the frozen E-30 theorem
`resolveAlgForOpen_eq_legacy`. The head is the first step `resolveAlgForOpen` takes (`Expr.openTargetHead`
follows exactly its argumentless member steps), so the refusal is the one a check in its `.resolve` arm would
report, before anything else is resolved. `parentProperty?`, both lookups derived from it and every E-29
theorem are unchanged. Three theorems gained a premise that the refusal does not apply
(`resolveOpen_opens_the_target_structure`, `open_structure_reads_direct_lookup`, `lookup_parent_inert`), and
`open_structure_refuses_duplicate_head` states the refusal. The C# twin is the `duplicated` verdict of
`Evaluator.TryFindParentProperty` (`PropertyBindingIndexCache.LookupNotingRepeat`), reported by
`LookupLexicalRaw`, by the name arm of `ResolveAlgForOpen` and by `OpenStructure` and its name runs.

**Witnesses and corpus.** The witness module's program witness `parent_program_first_duplicate` (which pinned
1) is now `parent_program_duplicate_refused` (`Mid = { D = 1 / D = 2 / Leaf = D / 0 }` / `Mid.Leaf` refuses
`D`). Beside it are `parent_lookup_duplicate_refused` (the decision on the guard chain),
`parent_program_open_head_duplicate_refused` and `parent_program_reference_head_duplicate_refused` (`Lib`
declared twice under `Mid`, opened directly and through `A = Lib`), and two controls,
`parent_program_unique_nearer_shadows_duplicate` (3) and `parent_program_unrelated_duplicate_selects` (5).
`parent_lookup_first_duplicate` stays: it guards the walk's own selection, which E-29 still states. The
host-parent family HP-33 carries the same refusals and controls into the differential corpus (HP-33a–f
refused, HP-33g–k succeed; the pre-integration run logs below use HP-32 for this family; `differential-observations.md`).

**The retired entry.** Run `lean-model-mutants-20261205T033059Z-33180` measured the substitution of
`parent-lookup-last-duplicate` (the level's last declaration selected) against the model with the refusal,
from a scratch catalog, with the existing guard module as a second control. Baseline clean (303 s); the run
exited 0 and reported the repository and the copied inputs unchanged.

| Scratch mutation | Verdict | Failing guards | Witnesses that fail | Existing guard module | s |
| --- | --- | --- | --- | --- | --- |
| last declaration selected, refusal kept | **Survived** | 0 / 0 / 0 / 0 | `parent_lookup_first_duplicate` | imports rejected | 297 |

Every consumer refuses a duplicated name before using the selection, so no program observes which
declaration the walk picks. Only the direct guard of the walk does, and the E-29 theorems, which no longer
build under it (`ParentPropertyLookup.lean`, line 77). The entry is retired. Its place in the group is taken
by two entries that drop the refusal, each `Killed` with the required killers HP-33a, HP-33b and HP-33c:
`parent-lookup-duplicate-selects-first` (the behaviour before the decision) and
`parent-lookup-duplicate-selects-last` (the retired substitution without the refusal).

**From the catalog.** Run `lean-model-mutants-20261205T024405Z-55072` measured the groups `parent-lookup` and
`lexical-order` with the witness module and the existing guard module as controls. The baseline was clean
(304 s), the run exited 0 and reported the repository and the copied inputs unchanged (model SHA-256
`4397A75244D3D40325987BDED5F69695F089A57E3E5C8AC10F418F83815DCBA3`). Every `Expect`, required killer and witness
was met. Failing guards are LanguageSpec / SemanticExplorer / SEM-2C / HostParent:

| Entry | Verdict | Failing guards | Witnesses that fail | Existing guard module | s |
| --- | --- | --- | --- | --- | --- |
| `parent-lookup-outermost-level` | Killed | 1 / 1 / 0 / 21 | `parent_lookup_nearest_level`, `parent_program_nearest_declaration`, `parent_program_unique_nearer_shadows_duplicate` | imports rejected | 299 |
| `parent-lookup-duplicate-selects-first` | Killed | 0 / 0 / 0 / 25 | `parent_lookup_duplicate_refused` and the three `parent_program_*_refused` | 5 guards fail | 303 |
| `parent-lookup-duplicate-selects-last` | Killed | 0 / 0 / 0 / 25 | `parent_lookup_first_duplicate`, `parent_lookup_duplicate_refused` and the three `parent_program_*_refused` | imports rejected | 307 |
| `parent-lookup-start-level` | Killed | 27 / 4 / 3 / 383 | the four of section 6, `parent_lookup_duplicate_refused`, `parent_program_open_head_duplicate_refused`, `parent_program_reference_head_duplicate_refused` | imports rejected | 229 |
| `parent-lookup-member-under-start` | Killed | 0 / 2 / 3 / 30 | the two of section 6 | imports rejected | 298 |
| `parent-lookup-owner-wrapper` | Killed | 3 / 3 / 0 / 31 | `parent_lookup_owner_is_declaring_level` | imports rejected | 313 |
| `lexical-opens-before-parents` | Killed | 2 / 2 / 0 / 110 | the two of section 12 | 1 guard fails (`raw "P"`) | 734 |

- The two new entries are killed by the six refused cases HP-33a–f and by no other corpus guard: only a
  host-built level that is never entered holds a duplicate. Under `selects-first` the guard module builds
  and its refusal guards fail (the value read of `D`, the decision on two chains, the open target's head
  plain and dotted); under `selects-last` its imports are rejected, as under the retired entry.
- `parent-lookup-outermost-level` also fails the controls HP-33g, HP-33i and HP-33j, in which a nearer unique
  declaration shadows a duplicate: the outermost-first walk selects the duplicate and refuses it.
- The other counts differ from section 6 because the host-parent corpus has grown since 2026-12-03.

**C#.** Two temporary edits of `TryFindParentProperty` reproduced silent selection. One cleared the
duplicate flag and kept the first declaration. The other cleared the flag and returned the last
declaration. Each failed 25 of the original 91 checks across `StructuralParentLookupTests`, the HP-33
observation theory and the generated artifact check.

The review repeated both edits with a separate test for each execution route. The synchronous route
uses `Evaluator.Run`. The async route supplies a `RunScopedAsyncZeroArgPropertyResultCache` to select
the async twin. Each mutant failed all 16 refusal tests, eight on each route, and passed all 12
shadowing and unrelated-name controls. The refusal cases include `Mid.Leaf`, plain and dotted open
heads, and a transparent reference whose target is the dotted path `Lib.Sub`. Each refusal case also
checks the two distinct values produced when only the first or only the last declaration is present.

The catalog now holds 25 entries in six groups; `-CheckCatalog` over all six accepts every anchor, witness id
and required killer.

## 14. Cadence: the catalog check in CI and the weekly campaign (2026-12-05)

**The decision.** Follow-up 6 left the two forms of standing automation of the pilot report (its section 7)
to the owner. On 2026-12-05 the owner approved option 3: `-CheckCatalog` for every catalog group in the Lean
job of `.github/workflows/validate.yml`, on every pull request and every push to `main`; a separate weekly run
of the whole campaign on `main`; manual dispatch for targeted runs. The budget of the weekly run is one runner
and a four-hour job timeout. The campaign itself stays off the pull-request and push path.

**Every group.** The decision named "all four current groups", the groups of section 6. Since 2026-12-04 the
catalog has six: section 12 added `lexical-order` and `body-admission`, one entry each. The check covers every
group and the weekly run is the whole campaign, so both name all six (25 entries); leaving the two out of the
weekly run would save about a quarter of an hour on MODA. `ContinuousIntegrationPolicyTests` reads the groups
from the catalog and fails when the check's list, the weekly run's list or the dispatch choices name another
set, so a new group reaches both workflows in the change that adds it.

| Where | When | What runs | Fails the job |
| --- | --- | --- | --- |
| `validate.yml`, job `Lean validation`, step `Check the Lean mutation catalog` | every pull request and push to `main`, after the Lean phase, also when that phase failed (`if: ${{ !cancelled() }}`) | `-CheckCatalog` over the six groups: anchors, `Witnesses` and `RequiredKillers`; nothing is built (about 2 s) | an anchor that does not match exactly once, a substitution that changes nothing, a `Witnesses` or `RequiredKillers` id that is not a case |
| `.github/workflows/lean-mutation-weekly.yml`, job `Lean mutation campaign` | Sundays at 03:37 UTC on `main`, and manual dispatch | one run of the runner over every group, with the toolchain of `lean/lean-toolchain` installed by `scripts/install-lean-toolchain.sh`; a dispatch selects one group or named mutants | a baseline that is not clean; an Invalid, TimedOut or Inconclusive mutant; a verdict that misses `Expect`, `RequiredKillers` or `Witnesses` |

The dispatch has two inputs: `group`, a choice of `all` and the six groups (default `all`), and `mutants`,
catalog names separated by commas (default empty). Named mutants run alone, and naming mutants beside a group
other than `all` is refused. The step checks the form of the names (lower-case letters, digits and hyphens;
spaces around a comma are dropped), and the runner checks them against the catalog. The inputs reach the
step's script only through its environment.

**Failure reporting.** The runner now ends `summary.md` with "Completed as expected." or with "Did not complete
as expected:" and one line per problem, and in a GitHub Actions job it appends the same text to the job summary
(`GITHUB_STEP_SUMMARY`). The run's page therefore names a failed baseline or the mutant and its verdict. The
step fails with the runner's exit code. After a failure, a timeout or a cancellation the upload step keeps
`artifacts/validation/` for 30 days: the run record, every candidate's build, import and corpus logs,
`results.json` and `summary.md` when the run got that far, and the toolchain log. The campaign step stops at
230 minutes, which leaves ten of the job's 240 for the checkout, the toolchain and the upload. A run stopped
there has no `results.json` or `summary.md`; its record holds one line per finished mutant.

**The budget.** Section 6 measured the 22 entries of 2026-12-03 in two runs of 63 and 78 minutes, about
2 h 20 min. One run of all 25 entries has one baseline fewer (about five minutes) and three more entries: the
second duplicate entry of section 13 (about five minutes), `lexical-opens-before-parents` (591–734 s) and
`admission-missing-output-first` (236 s). That is about 2 h 40 min at the speed of 2026-12-03, or about 29
baseline steps (`need04-reference-value-at-once` counts about 1.7 steps, the lexical swap about 2.4). The steps
of 2026-12-04 and 2026-12-05 were partly shorter (229–313 s). MODA is shared with other work, which all these
times include.

At the time of this estimate, no campaign had run on a GitHub-hosted runner. The nearest hosted evidence was
the Lean validation job of `validate.yml`. In six runs on `main` on 2026-12-05 UTC (run ids 47454954474, 47463034223,
47469493722, 47476983188, 47495819540 and 47500440676 on `ubuntu-24.04` with Lean 4.35.0) its build
took 20–22 s for `KatLang`, 32–36 s for the host-parent corpus's four imports, 30–36 s for the SEM-2C corpus,
122–139 s for the host-parent corpus, 32–40 s for the specification corpus and 101–124 s for the explorer
corpus. That is 337–397 s for the modules of one campaign step, against 232–344 s for a baseline step on MODA.
At those speeds, 29 steps would take 2 h 45 min to 3 h 15 min, inside the 230 minutes
with about 35 to 65 minutes to spare. The hosted build compiled modules in parallel. At the time the
campaign measured the corpora in sequence.
The remedies are follow-up 7 (the host-parent corpus only for the entries whose decision a host-built scope can
reach) and, as an owner decision, the groups split over alternate weeks.

**Verified on 2026-12-05**, at `9a54a742` with this change in the working tree:

- The check command of `validate.yml`, run as written: exit 0, all 25 entries `ok`, 1.8 s on Windows and
  2.9 s on Linux with identical output. With a scratch catalog it exits 1 and names the entry: a changed anchor
  line ("the anchor of edit 1 matches 0 times"), a misspelt `Witnesses` id and a misspelt `RequiredKillers` id,
  the other 24 entries `ok` each time. `scripts/test-lean-model-mutant-labels.ps1` passes.
- The selection script of the weekly workflow, taken from the YAML and wrapped the way GitHub's `pwsh` shell
  wraps a step, with a stub runner that hands the selection to the real runner's `-CheckCatalog`: no inputs
  (a scheduled run) and `group: all` select all 25 entries; `parent-lookup` 6, `lexical-order` 1; one name, two
  names (also with a space after the comma) and a space-padded name 1, 2 and 1 entries; a blank `mutants` with
  `hunt-gaps` 3; a group together with a mutant, an upper-case name, a name starting with a hyphen and an empty
  list element are refused by the step, an unknown name by the runner, each with exit 1.
- The five workflows parse as YAML, and actionlint 1.7.12 reports nothing for the weekly workflow and
  `validate.yml` (its one finding, a runner label of `release.yml`, is the same at `9a54a742`).
- `ContinuousIntegrationPolicyTests` 88/88, `MaintainedDocumentationConsistencyTests` 158/158 and
  `SlowTierInventoryTests` 6/6. Run from a copy of the test output against scratch copies of the files, the new
  policy tests fail for each of 15 deliberate breakages: a group missing from the check, the weekly run or the
  dispatch choices, a new catalog group, the check without `!cancelled()` or turned into a campaign, a
  pull-request trigger, a daily schedule, a 300-minute job, a matrix, an upload only on success, a 5-minute
  upload reserve, an input interpolated into the script, `-CorpusRevision`, and a runner that no longer writes
  the job summary.
- The runner had only run on Windows. On Linux (Ubuntu 24.04 under WSL on MODA, 16 processors, the Lean 4.35.0
  asset the install script resolves, PowerShell 7.6.10 as on the hosted runner), in a clone holding this change:
  the weekly workflow's step with `mutants: select-demand-all-first` ran the baseline (316 s: model 36 s,
  specification 19 s, explorer 55 s, SEM-2C 25 s, host-parent imports 32 s and corpus 147 s, witnesses 1 s) and
  the mutant (304 s): Killed 1 / 0 / 3 / 0 with its required killer and its five witnesses, the counts and cases
  of section 6; exit 0, the job summary equal to `summary.md` and ending "Completed as expected.", repository and
  inputs unchanged. The same mutant with `Expect` set to `Survives` in a scratch catalog: exit 1, and the job
  summary ends "Did not complete as expected:" with "select-demand-all-first: Killed, expected Survives". A
  control module whose one guard fails on the unmodified model: exit 1, the baseline row `FAILED`, no mutant
  run, and the job summary ends with "baseline: control:FailingBaselineControl: GuardsFailed (1 failing guards,
  0 other errors, exit 1)". The three Linux baselines took 316, 306 and 290 s.

These checks preceded the push that added the weekly workflow. Section 18 records the first scheduled run and
its hosted duration on 2026-12-06. Section 25 records a step timeout and diagnostics upload on 2026-12-13.

## 15. The case-label test (2026-12-06)

Until now one check observed the case labels of section 11 automatically: the catalog check of
section 14, which fails when one of the 20 ids the stock catalog requires (six of them host-parent
cases) is no longer the label of a guard. It does not notice a comment that becomes a label, and
nothing ran the refusal of an invalid `RequiredKillers` id. `LeanMutationRunnerCaseLabelTests`
(`dotnet/tests/KatLang.Tests/Infrastructure/`, fast tier, so the .NET phase of every pull request and
push) now runs the runner itself over fixture corpora. The runner, the catalog, the generators and
the corpora are unchanged.

**Rechecked first, at `c879ac8d`.** Seven commits since `917ed40f` regenerate the host-parent corpus. It
now has 2,823 guards and 328 cases (2,196 and 266 on 2026-12-04), and no known divergence since the
owner decision of 2026-12-05: the committed corpus holds no three-line header any more, while the
generator still writes one for a divergent case. The labelling of `917ed40f` names every case of the
current corpus: the 328 cases and the 25 exporter examples each label a guard, and seven helper guards
report their line. The retired rule would give 160 of the 2,823 guards a label that is not their case,
with eleven words: `C#` 72, `the` 43, `R-1` 20, `reused` 6, `a` 5, `one` 5, `Lean` 3, `Dropping` 2,
`pinned` 2, `an` 1, `ordering` 1. No defect appeared.

**How a test runs the runner.** It copies `run-lean-model-mutants.ps1` and the witness module, byte for
byte, into a scratch repository root, beside a two-line fixture model, a scratch catalog (`-Catalog`)
and one host-parent corpus; the other three corpora hold no case. It starts the copy as the workflows
start the runner, `pwsh -NoProfile -File`. The child's `PATH` is an empty directory, so neither `lake`
nor `git` can start. The runner tells what its labelling made of a corpus through the check of
section 11, which accepts a named case if at least one guard carries its id. The catalog has one entry
that requires every id expected to be a case, and one entry for each id expected not to be one.
`-CheckCatalog` over the first entry alone must print `ok` and exit 0; over both groups it must print
`ok` for the first entry, `INVALID  RequiredKillers names no case of the corpora: <id>` for each other
entry, and exit 1.

| Test | Host-parent corpus | Accepted | Refused |
| --- | --- | --- | --- |
| `RepresentativeHostParentHeaders_NameTheirCases_AndNoProseAboveAGuardNamesOne` | the comment forms of the generator, in the corpus's own lines | 8 | 16 |
| `CommittedHostParentCorpus_NamesEveryCaseOfItsInventories_AndNoProseAboveAGuard` | `lean/CoreTests/HostParentDifferential.lean` as committed | 353 | 11 |
| `RunWithAnInvalidRequiredKiller_IsRefusedBeforeTheWorkspaceANamedCaseReaches` | one guard, in a run without `-CheckCatalog` | 1 run | 2 runs |

**The representative corpus.** Each case keeps only the guards under the form it stands for, because
the check tells that an id labels some guard, not which one:

- `HP-25a` under a known divergence's three-line header, the lines of the corpus at `917ed40f`. The
  retired rule read `C#` there. `Reason`, whose line has a header's form, and the header with its
  category, `HP-25a [KNOWN DIVERGENCE - excluded from the comparable partition]`, are refused too.
- `HP-25c` with guards only below the notes that interrupt a guard group (`-- C# also consumed ...`,
  `-- R-1 early route, LEAN ONLY ...`): `C#` and `R-1` are refused.
- `HP-17a`, `HP-17b`, `HP-22t` and `HP-22y` with guards only in the evidence blocks after every program:
  `KL-07`, `pinned`, `the` and `Dropping` are refused. Two forms there are in no committed corpus: a
  one-word mutation description, `-- reordered`, which has a header's form and still does not name the
  guard below it, and a string that names the program of `HP-22u`, which is defined later and has no
  guard, so `HP-22u` is refused.
- `zero` and `long-string` under an exporter example's own line.
- The KL-06 probe and the partition count, which observe no program: their labels `(line 5)` and
  `(line 81)` are refused although they are the labels of guards, and so is the retired rule's `a`.
- `hp_25a` (the program's Lean name), `hp-25a` and `HP-99z` are refused.

The test first applies the retired rule to the corpus and requires its nine words (`C#`, `Dropping`,
`R-1`, `a`, `long-string`, `pinned`, `reordered`, `the`, `zero`), so the corpus demonstrably holds the
prose that used to become a label.

**The committed corpus.** The accepted ids are read from the corpus's own machine-checked inventories
(`comparableCaseIds`, `divergentCaseIds`) and from `StructuralIdentityExamples`; the refused ids are
every other word the retired rule reads above one of its guards, computed at each run. The test
therefore detects a missing inventory id or a spurious id matching one of those words. It observes
membership across the whole corpus. Two guards exchanging valid ids would preserve that membership.

**Normal campaign entry.** A separate corpus contains one guard. Its program, `hp_25a`, is defined
under the historical three-line header. The guard follows a prose note and names its program on a
continuation line. A trailing Lean comment mentions a later definition, `hp_25c`. With
`-Mutants <entry> -Groups <group> -Workspace <empty parent>`, only this guard can satisfy
`RequiredKillers = @('HP-25a')`. That entry reaches workspace creation and stops at the first
`git` call. Entries requiring `C#` or the guard's `(line N)` fallback exit 1 with
`RequiredKillers that are not cases of the corpora: <entry> (<id>)` and leave the parent empty.

**Limits.**

- The labels are observed through the catalog check. The label of each failing guard in a kill list
  comes from the same function, and only a campaign run exercises that path.
- The committed-corpus test knows two kinds of names, the inventories and the exporter examples. A new
  family of guards that observe no program and are named by their own comment line has to be added to
  it.
- A child `pwsh` on Windows writes its console code page, so a refused id with a non-ASCII character
  is matched by its entry and not by its text. There is none today.
- The .NET tests now need `pwsh` on `PATH`; they fail without it. The hosted images and
  `validate-all.ps1` already provide it.

## 16. The owner-parameter key fact in the proof library (2026-12-07)

Follow-up 3 left the cache-key half of the section 12 bound in a scratch file. That file was still on
disk; its lemmas were rechecked against `d12db4a1` and are now
`lean/KatLangArityLaws/ParentPropertyOwnerKey.lean`, with controls and a corrected model comment. The
model's definitions are unchanged.

**Proved (kernel; axioms `propext` and `Quot.sound`).** The key reads its owner only through
`propertyKeyOwner` (the identity slot and `cacheScopeShape`), `ScopeCtx.hostChain` and
`ScopeCtx.componentChain`. The shape and both chains are unchanged when a scope's parameter list becomes `[]`
(`cacheScopeShape_params_nil`, `hostChain_params_nil`, `componentChain_params_nil`). So the key does not
depend on the owner's parameter patterns (`zeroArgPropertyCacheKey_params_irrelevant`), and the
production owner and the mutant's give the same key at every level, for every other key input
(`mutant_owner_same_key`). `lookupInParentsStructuralProperty_key_params_free` states the same for every
owner the lookup returns.

**Controls.** For a level with a parameter the two owners are different algorithms with different
scopes (`mutant_owner_differs`, `mutant_owner_scope_differs`), so the equality is not one of owners.
The key is not constant either. Two host-scope identities give different `hostOwners`
(`key_separates_host_identities`, a kernel theorem). Two syntax identities give different keys, which a guard checks:
only the `owner` string tells them apart, and `decide` does not reduce `reprStr` (it stops in
`Std.Format.prettyM`).
Scratch copies of the module with either guard inverted, or with a wrong axiom list for
`mutant_owner_same_key`, failed to elaborate.

**Known separately: the consumers.** That the evaluator reads the owner of a parent-chain selection
only through this key is still the source reading of section 12, step 1, not a theorem. Rechecked at
`d12db4a1`: the same four sites project the parent selection's owner as at `f40754ce`. An invocation
chase discards its last binding. A static alias's terminal owner can also reach a zero-supply
invocation through `EvalBody.aliasOriginBinding?`. Reads and invocations that use the rebuilt owner
pass it to `EvalBody.evalZeroArgPropertyAccessCounted`, then to `EvalBody.zeroArgPropertyPublication`
for key construction. Publication obtains the owner binding context and owning invocation from the
wired algorithm's parent and the evaluation state. `ResolvedProperty` derives only
`Repr`, and the model applies no equality to it. No theorem relates whole evaluations under the two
owners, so the mutation stays outside the catalog.

**The model comment.** The comment in `lookupInParentsStructuralProperty` said that the owner keeps the
level's parameters so that its `asScopeCtx`, "the cache key's owner identity", equals the declaring
algorithm's. It now separates the scope's construction, which includes the parameters, from the fields
the key consumes, none of which are parameters. The docstring of
`ParentPropertyLookup.lookupInParentsStructuralProperty_owner_scope` changed the same way. The comment
inside that module's frozen copy of the former definition is frozen text and stays.

## 17. The `parent-lookup` group after the held member call decision (2026-12-07)

**Why rerun.** Section 11 made `HP-25a` a required killer of `parent-lookup-owner-wrapper`. Section 13's
run (`lean-model-mutants-20261205T024405Z-55072`, 02:44 UTC on 5 December) was the last `parent-lookup`
measurement reviewed before this rerun. It predates the owner decision on the held member call. `42ac2ebd`
(12:53 UTC the same day) made HP-25a–h comparable cases and added HP-25o–t. The group was run again to check
that HP-25a still kills the entry on the post-decision corpora. The December 6 hosted run was reviewed later
in section 18. The local rerun also included the
`heldPlanEvents` guards added on 7 December (`differential-observations.md` § The held plan events). Those
guards were uncommitted working-tree changes at the time.

**The run.** `lean-model-mutants-20261207T045401Z-44436` measured `-Groups parent-lookup` at `881b78f4`, using
the working tree's corpora. The baseline was clean (450 s). The run exited 0, completed as expected and
reported both the repository and the copied inputs unchanged (model SHA-256
`939BCC2FC344C7C0FDDD550E25DDB65A8A6B8128B3B7F139A176807DB0F147AF`). Every `Expect`, required killer and
witness was met. The failing-guard counts are given as LanguageSpec / SemanticExplorer / SEM-2C / HostParent:

| Entry | Verdict | Failing guards | HostParent cases | of which `heldPlanEvents` guards | Witnesses that fail | s |
| --- | --- | --- | --- | --- | --- | --- |
| `parent-lookup-outermost-level` | Killed | 1 / 1 / 0 / 21 | 6 | 0 | the three of section 13 | 473 |
| `parent-lookup-duplicate-selects-first` | Killed | 0 / 0 / 0 / 25 | 6 (HP-33a–f) | 0 | the four of section 13 | 418 |
| `parent-lookup-duplicate-selects-last` | Killed | 0 / 0 / 0 / 25 | 6 (HP-33a–f) | 0 | the five of section 13 | 491 |
| `parent-lookup-start-level` | Killed | 39 / 4 / 3 / 448 | 109 | 24 | the seven of section 13 | 372 |
| `parent-lookup-member-under-start` | Killed | 12 / 2 / 3 / 72 | 21 | 7 (HP-25o–t, HP-32g) | the two of section 6 | 327 |
| `parent-lookup-owner-wrapper` | Killed | 3 / 3 / 0 / 42 | 16 | 11 (HP-25a–j, HP-25l) | `parent_lookup_owner_is_declaring_level` | 285 |

- **HP-25a still kills `parent-lookup-owner-wrapper`.** The entry's required killers,
  `hunt-cache-explicit-call-establishes-inner-reads-cached` and `HP-25a`, both fail. Under the mutant three
  HP-25a guards fail: `errorObs` (the `Sub` / `captured` refusal payload), `heldPlanEvents` and
  `openPlanRouteStates`. The mutant's 16 HostParent cases are HP-19d, HP-23e, HP-25a–j, HP-25l, HP-25m, HP-25n
  and HP-29a.
- **The new guards killed nothing new.** Every case that fails a `heldPlanEvents` guard also fails another guard,
  so the case lists match those the other guards give. The HostParent guard counts rose from section 13's
  because each comparable case has one more guard, and because the corpus has grown since 5 December.
- The three entries that the held member call does not reach (`outermost-level` and the two duplicate entries)
  have the same failing-guard counts as in section 13 (1 / 1 / 0 / 21, 0 / 0 / 0 / 25 and 0 / 0 / 0 / 25).

**Not rerun.** The other five groups. The weekly campaign (section 14) runs every group on `main`.

## 18. The first weekly run on GitHub (2026-12-06)

On 2026-12-08 at `92a1f9b1`, GitHub listed one run of `lean-mutation-weekly.yml`. The timing and verdicts below
come from the run metadata and job log (`gh api repos/katlangorg/katlangnet/actions/jobs/146083205770/logs`).
[Workflow run 47649871879](https://github.com/katlangorg/katlangnet/actions/runs/47649871879) ·
[Campaign job 146083205770](https://github.com/katlangorg/katlangnet/actions/runs/47649871879/job/146083205770)

**The run.** Run 1, attempt 1, completed with `success` on event `schedule` at
`main` head `e1a033fdbcc519b7f783dfe891fcb070ce60c3f6`. The workflow reached `main` with `2f4ec505` at
14:27 UTC on 2026-12-05, so its first cron slot was Sunday 2026-12-06 at 03:37 UTC.
GitHub created the run at 12:32:45 UTC, 8 h 56 min after that
slot; the API gives no reason. The run took the head of `main` at its creation, `e1a033fd` (pushed at 11:58 UTC);
at 03:37 the head was `7f96b79a`. The job ran on `ubuntu-24.04` (image 20261129.29.1, Ubuntu 24.04.5, runner
2.338.2, Azure region `centralus`). `scripts/install-lean-toolchain.sh` installed Lean 4.35.0, the version of
`lean/lean-toolchain`, after checking the archive against the release asset's SHA-256 digest.

**Coverage.** A scheduled run has no inputs, so the step selected
`-Groups hunt-gaps,extension,hunt-controls,parent-lookup,lexical-order,body-admission`, and all 25 catalog
entries ran: `hunt-gaps` 3, `extension` 7, `hunt-controls` 7, `parent-lookup` 6, `lexical-order` 1,
`body-admission` 1. The fixture was that of section 2 (the host-parent corpus with its four imports; the other
corpora and the witness control with the model only), with the default deadlines (timeout factor 6, minimum
240 s). The catalog, the runner, the witness module, the install script, the workflow and `lean/lean-toolchain`
are the same at `2f4ec505`, `e1a033fd` and `92a1f9b1`. At `e1a033fd` the four corpora held
836 / 3,231 / 910 / 2,823 guards.

**Verdicts.** The baseline was clean in the four corpora and the witness control. Every entry met its `Expect`,
`RequiredKillers` and `Witnesses` (`meets=True`): 24 Killed, and `admission-missing-output-first` Survived as
expected (G4). The record ends `isolation: repository-unchanged=True inputs-unchanged=True` with the model
SHA-256 `F129996452B24A3BC1E8C393B9B79B5136794B137529ED6A958D5DE94D42F962`, which is that of
`lean/KatLang.lean` at `e1a033fd`. Failing guards are LanguageSpec / SemanticExplorer / SEM-2C / HostParent;
"s" is the entry's whole step:

| Entry | Group | Verdict | Failing guards | s |
| --- | --- | --- | --- | --- |
| (baseline) | - | Clean | 0 / 0 / 0 / 0 | 188 |
| `select-demand-all-first` | `hunt-gaps` | Killed | 1 / 0 / 3 / 0 | 192 |
| `map-right-to-left` | `hunt-gaps` | Killed | 3 / 0 / 47 / 0 | 201 |
| `compare-preevaluate` | `hunt-gaps` | Killed | 1 / 0 / 0 / 0 | 187 |
| `need04-reference-value-at-once` | `extension` | Killed | Lean aborted / 0 / 0 / 22 | 315 |
| `need04-pending-before-anchor` | `extension` | Killed | 1 / 0 / 0 / 0 | 189 |
| `take-not-a-retained-reader` | `extension` | Killed | 3 / 0 / 0 / 0 | 187 |
| `take-first-element-before-count` | `extension` | Killed | 2 / 0 / 0 / 0 | 194 |
| `decon-target-call-reruns-source` | `extension` | Killed | 1 / 0 / 0 / 0 | 190 |
| `cache-key-local-as-exported` | `extension` | Killed | 0 / 0 / 0 / 4 | 201 |
| `cache-key-exported-as-local` | `extension` | Killed | 3 / 0 / 3 / 44 | 194 |
| `while-left-to-right` | `hunt-controls` | Killed | 7 / 3 / 13 / 0 | 196 |
| `compare-short-circuit` | `hunt-controls` | Killed | 1 / 4 / 0 / 0 | 194 |
| `repeat-count-first` | `hunt-controls` | Killed | 2 / 2 / 0 / 0 | 198 |
| `cache-pub-1-off` | `hunt-controls` | Killed | 9 / 2 / 0 / 11 | 197 |
| `view-count-demands` | `hunt-controls` | Killed | 5 / 4 / 0 / 0 | 200 |
| `binary-right-first` | `hunt-controls` | Killed | 9 / 6 / 30 / 27 | 190 |
| `cache-owner-d1-off` | `hunt-controls` | Killed | 5 / 2 / 0 / 0 | 190 |
| `parent-lookup-outermost-level` | `parent-lookup` | Killed | 1 / 1 / 0 / 21 | 188 |
| `parent-lookup-duplicate-selects-first` | `parent-lookup` | Killed | 0 / 0 / 0 / 25 | 192 |
| `parent-lookup-duplicate-selects-last` | `parent-lookup` | Killed | 0 / 0 / 0 / 25 | 198 |
| `parent-lookup-start-level` | `parent-lookup` | Killed | 31 / 4 / 3 / 424 | 135 |
| `parent-lookup-member-under-start` | `parent-lookup` | Killed | 4 / 2 / 3 / 65 | 187 |
| `parent-lookup-owner-wrapper` | `parent-lookup` | Killed | 3 / 3 / 0 / 31 | 185 |
| `lexical-opens-before-parents` | `lexical-order` | Killed | 2 / 2 / 0 / 120 | 546 |
| `admission-missing-output-first` | `body-admission` | **Survived** (expected, G4) | 0 / 0 / 0 / 0 | 189 |

Under `need04-reference-value-at-once` Lean aborted the specification corpus, as on MODA (sections 6 and 8); the
record counts 0 there and calls the guard list partial. Each verdict is the one of the entry's latest MODA run in
this note (sections 11, 12, 13 and 17); the counts differ where the corpora differ. The job log gives counts
only. This run has no downloadable diagnostics artifact with the case names.

**Durations.** Step times as the API gives them, in whole seconds:

| Step | UTC | Duration |
| --- | --- | --- |
| Set up job | 12:32:48 | under 1 s |
| Check out source | 12:32:48–12:32:53 | 5 s |
| Install repository-pinned Lean toolchain | 12:32:53–12:33:04 | 11 s |
| Run the Lean mutation campaign | 12:33:04–14:03:33 | 5,429 s (90 min 29 s) |
| Upload Lean mutation diagnostics | 14:03:33 | skipped |
| Post Check out source | 14:03:33 | under 1 s |
| Complete job | 14:03:33 | under 1 s |

The job ran from 12:32:47 to 14:03:36 UTC (90 min 49 s); the run, from its creation to its last update,
1 h 30 min 51 s. In the campaign step the runner started at 12:33:07 (record
`lean-model-mutants-20261206T123307Z-2261`). The baseline took 188 s: model 18.1 s, specification 10.3 s,
explorer 25 s, SEM-2C 12.6 s, host-parent imports 15.2 s and corpus 106.1 s, witnesses 0.8 s. The 25 entries
took 5,235 s (median 192 s): 23 of them 135–201 s, `need04-reference-value-at-once` 315 s and
`lexical-opens-before-parents` 546 s. The baseline and the entries are 5,423 of the step's 5,429 s.

**Against the budget of section 14.** The campaign step used 90 min 29 s of its 230-minute limit (39.3 %),
leaving 139 min 31 s. The job used 90 min 49 s of its 240 minutes. Setup took 17 s from job start to campaign
start.

Section 14 estimated 2 h 45 min to 3 h 15 min on a hosted runner: about 29 baseline steps at 337–397 s, the time
the Lean validation job took on 2026-12-05 to build the modules of one step. The run did 28.8 baseline steps of
work (5,423 s / 188 s), with `need04-reference-value-at-once` at 1.7 steps and the lexical swap at 2.9 (estimated:
1.7 and 2.4). The count held; the step took about half the time assumed. Every module was faster than in those
validation jobs: the model 18.1 s against 20–22 s, the specification corpus 10.3 s against 32–40 s, the explorer
corpus 25 s against 101–124 s, SEM-2C 12.6 s against 30–36 s, the host-parent imports 15.2 s against 32–36 s and
its corpus 106.1 s against 122–139 s. The validation job builds these modules beside its other Lean targets, while
the campaign elaborates them one at a time; one run does not separate that from differences in the corpora or the
machine. The run was also faster than MODA: its baseline 188 s against 232–450 s for the MODA baselines of
sections 8 and 12 to 17, and 90.5 minutes for 25 entries against about 2 h 20 min for 22 in two runs on
2026-12-03 (section 8).

This is one timing sample at `e1a033fd`. By `92a1f9b1` the corpora held 852 / 3,234 / 910 / 3,639 guards,
including 816 more HostParent guards than the hosted run measured.

**Artifacts and the job summary.** GitHub marked `Upload Lean mutation diagnostics` as `skipped` and returned
`total_count: 0` for the run's artifacts. The job log was available on 2026-12-08 under the repository's
90-day log retention policy. It contains the selection, baseline, per-entry counts and isolation check.
[Run artifacts](https://api.github.com/repos/katlangorg/katlangnet/actions/runs/47649871879/artifacts)

The runner writes `summary.md` to `GITHUB_STEP_SUMMARY`. The public run page and the check-run API did not
expose the rendered summary during this review, so its contents and case names are unverified. The next
scheduled run exercised the diagnostics upload after a timeout (section 25).

## 19. Gap G4 closed: the body admission order in the host-parent corpus (2026-12-08)

**The decision.** Section 12 left the order of the two body admission refusals that can meet in one body,
a duplicate property and a missing output, to the two witnesses of the witness module: no corpus program
built such a body, so `admission-missing-output-first` survived every corpus (`Survives`, gap G4; last
measured in the weekly run of section 18). The owner approved option 2: make the order a checked
cross-engine guarantee for host-built trees, with host-parent cases for the property read and the
anonymous row, and the explicit call `Mid()` as their control. The model, the C# evaluator and the witness
module are unchanged. The work started at `69d57772`. The triage was at `255d0dcf`, and the decisions involved
are byte for byte the same at both commits: `ActivatedBody.admissionError?` and
`EvalBody.evalNeedUserSupplyOutput` in Lean, `Evaluator.OutputRowsAccessError` and
`Evaluator.EvalNeedUserSupplyCounted` in C#. The catalog check accepted the entry's anchor before any edit.

**The cases.** The host-parent family HP-41 (`HostParentDifferentialCorpus`) builds ONE body object,
`{ D = 1 / D = 2 }` with no written output, parameter, open or wired parent, and reaches it three ways. Each
engine reports one structured error. The C# harness compares the plain, counted, generic, optimized and
async evaluator routes. The async route uses a cache that yields on access. HP-41b enters the anonymous
body directly and needs no cache access. The generated `obs` and `errorObs` guards compare the innermost
error's category and payload across engines. Neither engine publishes a cache entry:

| Case | Program | Reader | Both engines | Lean under the mutant |
| --- | --- | --- | --- | --- |
| HP-41a | `Mid = { D = 1 / D = 2 }` / `Mid` | the property read, through the admission | `duplicateProperty`, names `["D"]` | `missingOutput` |
| HP-41b | `{ D = 1 / D = 2 }` as the program's anonymous row | the row's output reader, through the admission | `duplicateProperty`, names `["D"]` | `missingOutput` |
| HP-41c | `Mid = { D = 1 / D = 2 }` / `Mid()` | the user-call driver, which checks the callee's written output before the admission | `missingOutput`, no names | `missingOutput` |

HP-41a and HP-41b are the programs of `admission_read_duplicate_before_missing_output` and
`admission_block_row_duplicate_before_missing_output`: the encoder writes the root and the body as the
witness module's `programOf` and `dupNoOutput` build them. No case looks a name up through `Mid` (the parent
search, HP-33) or selects a member of it (the dot route, HP-40).
`HostParentDifferentialTests.BodyAdmissionOrderWitnesses_CSharpObservesTheReviewedOutcome` pins the three C#
observations by hand, and `BodyAdmissionOrderWitnesses_ReachOneMalformedBody_ThroughTheirThreeReaders` checks
that the programs hold the one body object and reach it only through those readers.

**Regenerated.** `lean/CoreTests/HostParentDifferential.lean` (`KATLANG_REGENERATE_HOST_PARENT_DIFFERENTIAL`):
412 cases, all comparable, and 3,783 `#guard` commands, 17 of them HP-41's (six each for HP-41a and HP-41c,
five for HP-41b, which declares no `Mid`). Then `lean/KatLangArityLaws/MayCaptureCallsCorpus.lean`
(`KATLANG_REGENERATE_MAY_CAPTURE_CALLS`): 5,043 programs, 4,880 guarded, 803 that may capture calls and 4,077
that cannot; none of the three may. `lake build CoreTests.HostParentDifferential
KatLangArityLaws.MayCaptureCallsCorpus KatLangArityLaws.ExposureJudgmentCorpus` passed; the host-parent corpus
took 229 s.

**The measurement.** Run `lean-model-mutants-20261208T040408Z-48684` measured the entry from a scratch catalog
holding it without `Expect`, `RequiredKillers` or `Gap`, its edit byte for byte the catalog's, over the
working tree's corpora with the witness module as the control. The baseline was clean (384 s: model 32.7 s,
specification 23.6 s, explorer 55.7 s, SEM-2C 26.8 s, host-parent imports 27.6 s and corpus 215.4 s, witnesses
2.7 s). The run exited 0 and reported the repository and the copied inputs unchanged (model SHA-256
`107191C715FF338B434A61D6F8788E94C9C875EB5B4305A22D703124C267A865`, that of `lean/KatLang.lean` at
`69d57772`). Failing guards are LanguageSpec / SemanticExplorer / SEM-2C / HostParent:

| Entry | Verdict | Failing guards | Host-parent guards that fail | Witnesses that fail | s |
| --- | --- | --- | --- | --- | --- |
| `admission-missing-output-first` | **Killed** | 0 / 0 / 0 / 4 | `obs` and `errorObs` of HP-41a (lines 6771, 6772) and of HP-41b (lines 6781, 6782) | both | 385 |

The six guards of HP-41c (lines 6790–6795) pass under the mutant, and so do the cache guards of HP-41a and
HP-41b: both orders publish nothing. No other guard of the four corpora fails, so HP-41a and HP-41b are the
entry's only corpus killers.

**The catalog.** The entry is now `Expect = 'Killed'` with `RequiredKillers = @('HP-41a', 'HP-41b')`. Its
`Gap` is removed, and its note names the cases and the control. `-CheckCatalog` over the six groups accepts
all 25 entries.

**The confirming run.** Run `lean-model-mutants-20261208T043015Z-22832` then ran the group from the catalog
itself (`-Groups body-admission`) over the same working tree. The baseline was clean (414 s: model 37.1 s,
specification 30.9 s, explorer 68.5 s, SEM-2C 26.6 s, host-parent imports 33.7 s and corpus 215 s, witnesses
2.5 s). The entry was `Killed` 0 / 0 / 0 / 4 again (385 s): the same four guards, both witnesses failing, and
HP-41a and HP-41b as its only killing cases. It met its expectation (`meets=True`, no required killer
missing). The run exited 0 with `Completed as expected.` and reported the repository and the copied inputs
unchanged, with the same model SHA-256.

**Limits.** HP-41 covers two of the readers that reach the admission: the property read and the anonymous
row. In section 12's scratch probe, the list item `[Mid]`, the spread `Mid*`, `Mid.count` and `Mid + 1`
showed the same order, but they have no corpus case. The witness module is unchanged and remains the
entry's control. The theorem `admissionError?_duplicate` stays outside the fixture (section 12). Only the
model was mutated. The generated guards compare Lean with the C# observations. C#'s own order is pinned by
the hand-written HP-41 observations and by `BodyReaderAdmissionTests` on every C# host route. A C#
evaluator with the two refusals reversed was not measured. Both runs are single measurements on one
machine at `69d57772` with this change in the working tree. The weekly workflow
(`lean-mutation-weekly.yml`), which runs all six groups, will measure the entry against `Killed` from now on.

## 20. The owner-parameter fact through the property access (2026-12-08)

**Why.** Section 16 proved that the zero-argument property cache key reads none of the owner's parameters,
and left the evaluator's use of the owner to the source reading of section 12. Its follow-up asked for the
next step: the publication law and the access run the same computation for two owners whose keys agree.
The work started at `1fca769c` and reads the definitions there. The new module is
`lean/KatLangArityLaws/ParentPropertyOwnerAccess.lean`. The model is unchanged.

**What the key observes.** The key reads its owner through three fields, `propertyKeyOwner` and the host
and component marks of the owner's chain (`OwnerKeyFields`). One pair of equal keys, whatever their other
inputs, gives the three equalities, and the three give equal keys at every input (`ownerKeyFields_of_key`,
`key_congr`). Owners that differ only in parameter patterns have them (`ownerKeyFields_params`). This
covers both a direct read, whose owner is the declaring algorithm with its written patterns, and the
mutant's paramless owner (`ownerKeyFields_paramless`).

**What stays fixed.** The publication reads the owner only to form the key. Its owner binding context and
owning invocation come from the resolved algorithm's parent and the activation array of the entry state
(`keyAt_activations`). Both are observed: two binding contexts separate a local-only binding's keys, two
owning invocations an exported one's (`key_observes_owner_binding_context`,
`key_observes_owning_invocation`). The pointwise theorems fix the access kind, binding, resolved algorithm,
context, environment and request, and assume key equality only at those two inputs of the entry state. A
parent-chain selection wires its resolved algorithm under the declaring level whatever its owner, so the
mutation changes neither.

**Proved (kernel; `propext` and `Quot.sound`, with `Classical.choice` at production).**
- The publication law gives the same outcome and exit state (`publication_runState_congr`), and so does the
  access on both exposure branches: the detached exported request inside `servingDetached`, which writes
  the input records only, and the local-only read with its refusal check and input note
  (`access_runState_congr`).
- The production evaluator gives the same, with no completion premise (`production_access_runState_congr`,
  through `production_eq_step_or_entry`). For owners with the same key fields these are equalities of
  computations (`access_owner_congr`, `production_access_owner_congr`), and `RespectsOwnerKeys` holds for
  every `evalStep rec`, every fuel and production.
- Every parent-chain selection's access equals the access under the paramless owner of the level the walk
  found (`lookup_owner_access`).

**The static alias's terminal owner.** A bare target name absent from the alias's own scope and
declared once at the selected parent level picks that parent-chain selection
(`static_name_step_selects_parent_owner`). Production classifies the bare name as static
(`production_name_step_is_static`). If the step has no cycle, the VALUE chase passes this selection's
owner and binding to its continuation (`value_chase_parent_step`). When the VALUE chase completes
at that binding and the reference-only chase completes, production transfers that owner to the
VALUE terminal (`production_value_terminal_of_chases`). The origin lookup projects the same owner and
binding (`alias_origin_of_terminal_binding`). A member path
discards its head's selection (`member_path_discards_head`) and keys its terminal by the receiver of its
last member, which the mutation does not change. Of the terminal's readers, `alg`, `nested`, `bindingOr`,
`readNameOr`, `transparentParameterRow?` and `demandError?` ignore the owner (`terminal_owner_blind`). The
three that read it, the bare read `EvalBody.terminalAccess`, the structural read through
`AliasTerminal.ownerOr` and the zero-supply invocation of the origin returned by
`EvalBody.aliasOriginBinding?`, run the same computation under the paramless owner at every answer that
respects owner keys (`static_alias_terminal_owner`). They call the access through the evaluator answer
`rec`, so the equality needs `RespectsOwnerKeys rec`, which every fuel and production satisfy.

**Controls.** The records stay distinct: for a level with a parameter the two owners differ
(`mutant_owner_differs`), so do the terminals that carry them (`parent_terminal_records_differ`), and the
witness `parent_lookup_owner_is_declaring_level` still tells them apart. The module's guards run production
on one chain whose property `P` is `tick()`:

| Second read after a read under the rebuilt owner | Outcome | Cache entries |
| --- | --- | --- |
| under the paramless owner (local-only and exported `P`) | `1`, the published value | 1 |
| under the lookup wrapper `Algorithm.forOpens level` | `2`, `tick()` ran again | 2 |
| ancestor read after a direct read from the declaring algorithm (its parameter a collector) | `1` | 1 |
| ancestor read under the wrapper after that direct read | `2` | 2 |
| direct read under the paramless owner after the alias `A = P` | `1` | 1 |
| direct read under the wrapper after the alias read | `2` | 2 |

The wrapper changes fields the key reads: one scope level more, with no properties and no identity slot.
For a host-identified level its host marks move one level deeper (`wrapper_key_separates_host`).

**The source reading, rechecked at `1fca769c`.** Outside the access, the owner of a selection is read where
section 16 found it. `lookupOpenProperties` passes an open provider's owner to `admitMember?`. The alias
chase stores the last static hop as `(next.owner, next.binding)`. `resolveAliasValueTarget` and
`lookupLexicalValueProperty` build `AliasTerminal.binding owner …`. `publicationBinding?`,
`writtenCalleeBinding?` and `aliasOriginBinding?` return `(owner, binding)` pairs for
`evalSuppliedCallCounted`'s invocation request (a member call's `.bound` origin carries its container,
never a parent-chain owner). `terminalAccess`, `evalDotStringReceiverValue` and `evalDotCallCounted`
(through `ownerOr`) request the access. No other definition projects an owner field of a
`ResolvedProperty` or an `AliasTerminal` (`DeclaredPropertyOccurrence.agrees` reads the owner of an
admission record, a different structure). The proofs cover the accesses and the transfer at a static
bare-name hop. A simulation of complete chases and whole evaluations under both definitions remains
open, so the mutation stays outside the catalog.

**The catalog wording.** The `Rule` of `parent-lookup-owner-wrapper` said that the owner is the declaring
level "rebuilt with its own parameters and parent, so" the two reads share a key. The parameters play no
part in that sharing. The `Rule` now identifies the observable owner fields and states that full key
equality depends on the other key inputs as well. The `Change` names the wrapper's missing properties
and identity slot. The edit anchors, killers and witness are unchanged.

**Checks.** `lake build KatLangArityLaws` passed with the new module, which has no warnings. Five scratch
copies, each with one guard or axiom pin inverted, failed at the edited line. The frozen-layer citation
check, `-CheckCatalog` over every group, `MaintainedDocumentationConsistencyTests` and
`ContinuousIntegrationPolicyTests` passed.

## 21. Selector precedence and the retired label script (2026-12-08)

**Selector precedence.** With a scratch catalog that lacks the default groups, a named mutant could not be
checked or run without `-Groups`: the runner checked the default `-Groups` against the catalog before it
selected the named entries, which ignore the groups. Reproduced at `96a7bdb8` through the normal entry
point, with a one-entry catalog in group `scratch`: `-CheckCatalog -Mutants only-entry` and
`-Mutants only-entry -Workspace <parent>` both ended with `unknown group 'hunt-gaps' (catalog: scratch)`.
The rule is now the one the `-Mutants` parameter states:

- Named mutants take precedence. When `-Mutants` names at least one mutant, exactly the named mutants
  run (or are checked), an unknown name is refused, and `-Groups` takes no part: its default and a value
  passed beside the names are neither applied nor checked.
- Without a name, every mutant of the `-Groups` groups runs, and a group the catalog lacks is refused,
  the default groups included.

The workflows are unchanged. The weekly step passes either `-Mutants` or `-Groups`, never both, and the
`validate.yml` check passes `-Groups`. With the stock catalog the default groups exist, so a run by name
behaves as before.

**Tests.** Two tests of `LeanMutationRunnerCaseLabelTests` run the runner over a scratch catalog with groups
`named` and `refused`, neither of them a default group:

- `NamedMutants_TakePrecedenceOverDefaultAndExplicitGroups`. `-CheckCatalog -Mutants named-cases` alone,
  beside `-Groups refused` (a group whose entry is invalid) and beside `-Groups refused,no-such-group`
  prints only the named entry's `ok` and exits 0. The refused entry named beside `-Groups named` is the
  only one checked, and it is INVALID. A normal run of the named entry without `-Groups` reaches its
  workspace and its first tool.
- `UnknownNamesAndGroups_AreRefused_ByTheSelectionThatUsesThem`. These are refused with exit 1 before any
  verdict or workspace: an unknown name alone, beside a known name, in another letter case (`Named-Cases`)
  and beside a valid group, in the check and in a run; the default groups when no name is given; and an
  explicit unknown group.

**The label script retired.** `scripts/test-lean-model-mutant-labels.ps1` was run by hand. It is deleted,
and its checks are now automated:

| The script's check | Now |
| --- | --- |
| `-CheckCatalog` over every group of the committed catalog and corpora | the catalog check of the `validate.yml` Lean job (section 14) |
| the exact label of each of seven guards in source order: HP-25a under a known divergence's header, `root__l12` (a bracket after the colon is source text), `sem2b/v2/sys/meta/0 [alpha-rename]` (a role suffix), a guard under the note `-- R-1` with a trailing comment naming a later program, a guard under an `-- Evidence:` note whose string names a later program and which continues on the next line, `exporter-example`, `(line 22)` | `GuardLabels_FollowTheCaseRules_InSourceOrder`, over the same fixture |
| `Get-MissingCaseIds` over a failing subset: a valid case that did not fail, a case in another letter case, prose words and a failing guard's line label are all missing | `RequiredKillers_AreMetOnlyByTheCasesWhoseGuardsFailed` |
| a program on a guard's continuation line, with a later program in a trailing comment | `RunWithAnInvalidRequiredKiller_IsRefusedBeforeTheWorkspaceANamedCaseReaches` (section 15), unchanged |

Both new tests run a driver that dot-sources the copied runner with `-CheckCatalog -Groups named`, as the
retired script did. The check must pass, and it leaves the runner's functions loaded. The label test prints
`Get-GuardCases` for every guard of the fixture. The required-killer test makes the observed-failure
distinction explicit. The catalog check first admits an entry that requires all four cases of the
fixture, `HP-25a`, `root__l12`, `sem2b/v2/sys/meta/0 [alpha-rename]` and `exporter-example`, so all four
are valid catalog cases. Next, a transcript in Lean's guard-failure format fails three guards: two of
HP-25a and the unnamed one. The driver replaces only `Invoke-Lake`, so the runner's own `Invoke-Module`
reads the transcript into the module's failing cases, `HP-25a` and `(line 22)`. `Get-MissingCaseIds` then
compares the required ids with those failing cases, as a finished run does. It reports the three valid
cases that did not fail as missing, and so it reports `hp-25a`, `C#`, `R-1`, `Reason`, `Evidence` and
`(line 22)`.

**Negative controls.** The test output was copied under a scratch root with `KatLang.ebnf` and the
committed witness module and host-parent corpus, and the whole class was run once per runner variant.
Each variant changes one line of the runner; HEAD's runner lacks only the precedence.

| Runner | Failing tests |
| --- | --- |
| the candidate's runner, before and after the variants | none (7 of 7 pass) |
| HEAD's runner (`96a7bdb8`) | `NamedMutants_TakePrecedenceOverDefaultAndExplicitGroups` |
| `Invoke-Module` credits every case the module labels, not the failing ones | `RequiredKillers_AreMetOnlyByTheCasesWhoseGuardsFailed`: `root__l12` is no longer missing |
| `Get-MissingCaseIds` matches in any letter case | the required-killer test and `RepresentativeHostParentHeaders_NameTheirCases_AndNoProseAboveAGuardNamesOne` |
| `Get-MissingCaseIds` lets a line label satisfy a required id | the same two |
| the trailing comment of a guard is read as code | `RunWithAnInvalidRequiredKiller_IsRefusedBeforeTheWorkspaceANamedCaseReaches`, the label test and the required-killer test |
| a guard's continuation lines are not read | `RunWithAnInvalidRequiredKiller_IsRefusedBeforeTheWorkspaceANamedCaseReaches` |

The last two rows confirm what section 15 relied on: the normal-run test is the one that pins a program
named on a continuation line.

**Limits.** The finished run's union of the failing cases of the corpora that failed guards, and the
verdict built from it (`MeetsExpectation`, "killed, but not by ..."), still run only in a campaign. The
transcript states Lean's guard-failure format as the runner reads it. The tests need `pwsh` on `PATH`, as
section 15 notes.

## 22. The incoming check: gap G5 (2026-12-09)

**Why.** Since `99b3aa48` (owner decision of 2026-12-07, option 2) the public run checks the program as
received, before identification: `withAdmittedProgram` runs `validateIncomingProgram`, the lift of
`checkIncomingProgram`, which refuses a host level that carries a runtime activation with the misplaced-token
error. Identification gives every scope level no activation, so the checks of the identified tree cannot see
that defect. Before this change no catalog entry removed the incoming check, and neither the catalog nor the
witness module named `checkIncomingProgram` or `validateIncomingProgram`.

**The proof.** `lean/KatLangArityLaws/HostActivationRawCheck.lean` proves for every tree that the raw check
`checkProgramAdmission` refuses a tree holding an activated host level with `hostMisplaced`, before any later
rule (`checkProgramAdmission_of_holds`; `checkAlgorithmAdmission_of_holds` for the algorithm-level check), and
that every refusal of the incoming check is the raw check's refusal of the same tree
(`checkProgramAdmission_of_incoming`). The converse fails: a host token on an algorithm is misplaced with no
activated host level. Its precedence fixture holds four defects in one tree. The raw check reports
`hostMisplaced`, and removing the defects one at a time exposes `hostIncoherent 0`, the internal materializer
and `explicitParamsRequireOutput`, in that order.

**The entry.** `admission-incoming-check-omitted`, in group `body-admission`, deletes the line
`validateIncomingProgram e` from `withAdmittedProgram`. Its two witnesses in `scripts/LeanMutationWitnesses.lean`
build their host levels by hand:

| Witness | Program (host-built) | Unmodified model | Without the incoming check |
| --- | --- | --- | --- |
| `incoming_activated_host_level_refused` | `{ 1 }` under the host level of token 4 that carries the activation 3 | the misplaced-token error | admitted, evaluates to `1` |
| `incoming_check_before_identified_tree` | a root that opens `{ 1 }` under that level and `{ 1 }` under two different host levels of token 0, one of them declaring `P`, with output `7` | the misplaced-token error | `hostIncoherent 0` (token 0 marks two different levels), the identified tree's first violation |

The last column was observed on the unmodified model by checking and running each program's identified tree,
which is what the mutant's prefix does.

**No corpus case.** Public C# hosts cannot set a scope's activation, whose setter is internal, and
`LeanAstEncoder.EncodeScopeCore` refuses a scope that carries an owner or an activation before it assigns a
host token. No generated corpus program can therefore hold an activated host level, and the source-language
corpora have no host levels at all. The entry expects `Survives` and records gap G5, with both witnesses as its
control. The gap stays open as long as the encoder refuses activations.

**The measurement.** Run `lean-model-mutants-20261208T222645Z-40492` measured the entry from the catalog
(`-Mutants admission-incoming-check-omitted`) over the working tree's corpora, with the witness module as the
control. The baseline was clean in 740 s: model 42.2 s, specification 27.6 s, explorer 67.4 s, SEM-2C 32 s,
host-parent imports 35.8 s and corpus 531.7 s, and witnesses 2.7 s. Other work ran on the machine at the same
time, which accounts for the host-parent corpus's time against the 215 s of section 19. The entry
**Survived** with 0 / 0 / 0 / 0 failing guards in 809 s. Both witnesses failed, and the entry met its
expectation (`meets=True`). The run exited 0 with `Completed as expected.` and reported the repository and the
copied inputs unchanged (model SHA-256 `9ACE575167DC429E0FFD80E362E4970FE61412C80809D636F0716E349B4AC6A1`, that of
the working tree's `lean/KatLang.lean` during the run: `96a7bdb8` with this batch's edits to that point, which removed two
theorems and changed no definition).

**Catalog and cadence.** `-CheckCatalog` over the six groups accepts all 26 entries. `body-admission` stays
out of the runner's default groups. The weekly workflow names every group, so it measures the entry from its
next run, with its groups, schedule and budget unchanged; the first weekly run took 90.5 of the step's
230 minutes for 25 entries (section 18).

**Limits.** Only the model was mutated. No C# host can build the witnesses' programs, so the check has no
cross-engine evidence, and C# has no activated host level to refuse. The theorem relates the raw check to the
incoming check; it says nothing about the run that follows them.

## 23. The duplicate name rule: gap G6 and the rule's own entry (2026-12-10)

(The lookups and the body admission hold no duplicate verdict since 2026-12-12, and the three entries that mutated
them are gone: section 24.)

**Why.** The owner decision of 2026-12-10 (option A-1) adds the duplicate name rule to the public admission
check: `checkProgramAdmission` and `checkAlgorithmAdmission` refuse a tree in which any declaration level
declares a name more than once, read or not, before any row runs (`duplicateNameViolation?`; ledger E-6). The
evaluator's lookups keep the duplicate verdicts of the earlier route rules, because frozen proof layers state
them: the parent search's (`parentPropertyDuplicate?`, section 13), a member selection's (`memberDuplicate?`),
an `open` target's head (`openTargetHeadDuplicate?`) and the duplicate arm of the body admission
(`ActivatedBody.admissionError?`, sections 12 and 19). The public run now refuses every tree that would reach
one. Three catalog entries mutate such an arm.

**What stopped working.** Two things, both found before any run:

- The witness module failed on the unmodified model. Its two controls of the parent search's reach are trees
  whose level `Mid` declares a name twice: `parent_program_unique_nearer_shadows_duplicate` expected `3` and
  `parent_program_unrelated_duplicate_selects` expected `5`, and both are refused at admission.
- The required killers of the three entries no longer tell the mutants apart. HP-33a, b and c
  (`parent-lookup-duplicate-selects-first`, `parent-lookup-duplicate-selects-last`) and HP-41a and b
  (`admission-missing-output-first`) are refused at admission for the level's first repeated name, which is the
  name their lookups refused, so their guards pass on the unmodified model and under each mutant. The program
  witnesses of the three entries pass under them for the same reason.

**The witness module.** `unadmitted` runs the evaluator on the identified program without the public admission
check: identification, then the root evaluation and export that the public run makes after admission. Each
program witness of the three entries now has two halves. The first is the public run, which refuses the tree at
admission and passes under every mutant of a lookup. The second is the `unadmitted` run, which reaches the
lookup's own verdict:

| Witness | Public run | Without the admission |
| --- | --- | --- |
| `parent_program_duplicate_refused` | `duplicateProperty "D"` | `duplicateProperty "D"`, from the parent search |
| `parent_program_open_head_duplicate_refused` | `duplicateProperty "Lib"` | `duplicateProperty "Lib"`, from the `open` target's head |
| `parent_program_reference_head_duplicate_refused` | `duplicateProperty "Lib"` | `duplicateProperty "Lib"`, from the reference's head |
| `parent_program_unique_nearer_shadows_duplicate` | `duplicateProperty "D"` | `3`: the nearer unique declaration shadows the duplicate |
| `parent_program_unrelated_duplicate_selects` | `duplicateProperty "E"` | `5`: a duplicate of another name refuses nothing |
| `admission_read_duplicate_before_missing_output` | `duplicateProperty "D"` | `duplicateProperty "D"`, from the body admission |
| `admission_block_row_duplicate_before_missing_output` | `duplicateProperty "D"` | `duplicateProperty "D"`, from the body admission |

The direct guards are unchanged (`parent_lookup_first_duplicate`, `parent_lookup_duplicate_refused`), and
`admission_decision_duplicate_before_missing_output` is new: it asks `ActivatedBody.admissionError?` of the body
`{ D = 1 / D = 2 }` with no output. Two witnesses of the rule itself are new:
`admission_unread_duplicate_refused` (`Mid = { D = 1 / D = 2 / 0 }` / `5`: refused, and `5` without the admission)
and `admission_duplicate_before_earlier_row_error` (the rows `1 / 0, Mid.D` over the same `Mid`: refused for `D`,
and the division's failure without the admission).

**The three entries.** `parent-lookup-duplicate-selects-first`, `parent-lookup-duplicate-selects-last` and
`admission-missing-output-first` expect `Survives` and record gap G6: the duplicate name rule refuses at
admission every tree in which a level declares a name twice, so no corpus program reaches a lookup's duplicate
verdict. Their `RequiredKillers` are removed, and their witnesses are the guards above, which fail through
the direct request or the `unadmitted` half. G3 (section 13) and G4 (section 19) were closed by host-parent
cases that reached those arms through the public run; G6 replaces both. It stays open while the lookups keep
the verdicts. Proving that no admitted program reaches them needs the invariant that every level a run reaches
is a level of the admitted tree or of the prelude (ledger E-6); with that theorem the arms and the three
entries could be retired together.

**The new entry.** `admission-duplicate-name-rule-omitted`, in group `body-admission`, makes
`checkProgramAdmission` skip the duplicate name step; `checkAlgorithmAdmission` keeps it. A duplicate is then
refused only where a lookup or a body admission meets it, as before the decision. It expects `Killed` with
the required killers HP-33g, HP-40n, HP-41c and HP-43y, and its witnesses are the two new ones and the two
controls of the parent search's reach, whose public halves fail.

**The measurement.** Run `lean-model-mutants-20261210T025147Z-7444` measured the four entries from the catalog
(`-Mutants` naming them) over the working tree's corpora, with the witness module as the control. The baseline
was clean in 374 s: model 24.7 s, specification 19.1 s, explorer 43.7 s, SEM-2C 20.7 s, host-parent imports
20.5 s and corpus 243.3 s, and witnesses 1.9 s. Failing guards are LanguageSpec / SemanticExplorer / SEM-2C /
HostParent:

| Entry | Verdict | Failing guards | Failing witnesses | Seconds |
| --- | --- | --- | --- | --- |
| `parent-lookup-duplicate-selects-first` | **Survived** (expected, G6) | 0 / 0 / 0 / 0 | 4 of 4 | 372 |
| `parent-lookup-duplicate-selects-last` | **Survived** (expected, G6) | 0 / 0 / 0 / 0 | 5 of 5 | 370 |
| `admission-missing-output-first` | **Survived** (expected, G6) | 0 / 0 / 0 / 0 | 3 of 3 | 369 |
| `admission-duplicate-name-rule-omitted` | Killed | 0 / 0 / 0 / 60 | 4 of 4 | 372 |

The 60 failing guards of the new entry belong to eighteen cases, which are exactly the cases whose
expectation the decision changed: HP-33g, h, i, j, k and n, HP-40n, o, p and q, HP-41c and HP-43u, v, w, x, y,
z and aa. Every entry met its expectation (`meets=True`). The run exited 0 with `Completed as expected.` and
reported the repository and the copied inputs unchanged (model SHA-256
`DB5FD7ADC9E901014C27A8EED0E26EFEAB03FD6FFAEAF9FA6565428F8DF6B3B3`, that of the working tree's `lean/KatLang.lean`
during the run: `cae2d26c` with this change's edits to that point; the edits made to the model after the run
reword doc comments only).

**Catalog and cadence.** `-CheckCatalog` over the six groups accepts all 27 entries. The weekly workflow
names every group, so it measures the new entry from its next run with its groups, schedule and budget
unchanged: one more step of about six minutes on this machine, against the 139 minutes the first weekly run
left of its limit (section 18).

**Limits.** Only the model was mutated. `unadmitted` is a run that no public entry makes: it shows what the
retained arms decide, not what a program can observe. The three surviving entries therefore check that the
arms still agree with the proof layers that state them, and nothing about a run of an admitted program. C# has
no counterpart of those arms; its admission check is covered by `DuplicateNameAdmissionTests`, whose table
fails with the check disabled.

## 24. The duplicate arms are removed: gap G6 closed (2026-12-12)

**Why.** The owner decision of 2026-12-11 on frozen proof layers (option (b); ledger § Frozen proof layers) ends
their hold on the live model. The evaluator's lookups and its body admission had kept their duplicate verdicts
only because such layers state them (section 23). The verdicts are removed: `parentPropertyDuplicate?`,
`memberDuplicate?`, `openTargetHeadDuplicate?` and the duplicate arm of `ActivatedBody.admissionError?`. The
duplicate name rule of the public admission is now the one place that judges a repeated name, as in C#.

**The three entries.** `parent-lookup-duplicate-selects-first`, `parent-lookup-duplicate-selects-last` and
`admission-missing-output-first` mutated those verdicts. Every corpus let them survive, and only the witness
module detected them. They are removed with the code they edited, and gap G6 is closed: the arms that no corpus
program could reach are gone.

**The witness module.** The two direct guards of the removed verdicts go (`parent_lookup_duplicate_refused`,
`admission_decision_duplicate_before_missing_output`). Five program witnesses keep their public run, which refuses
the tree at admission, and lose the `unadmitted` half that reached a lookup's own verdict
(`parent_program_duplicate_refused`, `parent_program_open_head_duplicate_refused`,
`parent_program_reference_head_duplicate_refused`, `admission_read_duplicate_before_missing_output`,
`admission_block_row_duplicate_before_missing_output`). `parent_lookup_first_duplicate`, which pins the walk's own
choice in a level that repeats the name, stays, and no entry names it.

**The rule's entry.** `admission-duplicate-name-rule-omitted` keeps its substitution and its required killers. Under
it nothing else judges a duplicate any more, so a selection takes the level's first declaration and a body that
declares a name twice is entered. The five witnesses above fail under it too, so it names nine for four.

**Two anchors.** `take-first-element-before-count` and `lexical-opens-before-parents` quote code this change
restated: the collection binder reads the collection's cell directly, and the parent step of
`lookupLexicalPropertyRaw` returns what it finds. Both substitutions are the former ones over the new text.

**The measurement.** Run `lean-model-mutants-20261212T163526Z-22772` measured the three entries from the catalog
(`-Mutants` naming them) over the working tree's corpora, with the witness module as the control. The baseline
was clean in 706 s: model 55.2 s, specification 42.1 s, explorer 92.9 s, SEM-2C 39.1 s, host-parent imports
39.2 s and corpus 434.2 s, and witnesses 3.8 s. Every stage took about twice as long as in section 23, the
model's own build included, so the seconds of the two sections do not compare. Failing guards are LanguageSpec /
SemanticExplorer / SEM-2C / HostParent:

| Entry | Verdict | Failing guards | Failing witnesses | Seconds |
| --- | --- | --- | --- | --- |
| `take-first-element-before-count` | Killed | 2 / 0 / 0 / 0 | 3 of 3 | 681 |
| `lexical-opens-before-parents` | Killed | 2 / 2 / 0 / 147 | 2 of 2 | 2,107 |
| `admission-duplicate-name-rule-omitted` | Killed | 0 / 0 / 0 / 207 | 9 of 9 | 909 |

The 207 failing guards of the rule's entry belong to 59 cases: HP-33a to o, HP-40a to l and n to q, HP-41a to c,
and HP-43a to r and u to aa. They are exactly the cases of the corpus that expect a duplicate refusal. In section
23 eighteen of them failed, because a lookup or the body admission still refused the others. Every entry met its
expectation (`meets=True`). The run exited 0 with `Completed as expected.` and reported the repository and the
copied inputs unchanged (model SHA-256 `A30101A2D3FC94C5EA4114B00371A46B674C423FCF067FF6BDDA1B7F6A1366E7`, that of
the working tree's `lean/KatLang.lean` during the run: `ae8b1ee8` with this change's edits; two doc comments of the
model were corrected after the run).

**Catalog and cadence.** `-CheckCatalog` over the six groups accepts all 24 entries: three in `hunt-gaps`, seven in
`extension`, seven in `hunt-controls`, four in `parent-lookup`, one in `lexical-order` and two in `body-admission`.
The weekly workflow names every group, so its next run measures them, with its schedule and budget unchanged.

**Limits.** Only the model was mutated, and only the three entries whose text changed were measured again.

## 25. Weekly timeout and corpus scheduling (2026-12-14)

The [scheduled run of 2026-12-13](https://github.com/katlangorg/katlangnet/actions/runs/49146400505)
at `e7ced7f4` reached the 230-minute step limit during `admission-incoming-check-omitted`, the last
of 24 mutants. All 23 completed entries met their expectations. The upload succeeded. The archived
`lean-model-mutants.log` records a clean baseline in 505 s. The model took 33.3 s, HostParent imports
24 s, HostParent 353.1 s, LanguageSpec 20.6 s, SemanticExplorer 48.2 s, SEM-2C 25.2 s and witnesses
1 s. The three smaller corpora added 94 s to that baseline. The slowest mutant,
`lexical-opens-before-parents`, took 1,803 s.

The weekly workflow now passes `-OverlapCorpora` for scheduled and manual runs. For each candidate,
`Invoke-Units` finishes the corpus import builds in sequence, then starts one background
`lake env lean` for HostParent when at least one other corpus is ready. The foreground elaborates
the other corpora in sequence. Both use `Invoke-Lake` for their own deadlines and logs. The runner
reads the results in fixture order and waits for the worker before running controls or changing
the model. A failed import still prevents that corpus from running. The baseline uses the same
schedule as the mutants and its timings go to the job log as soon as it finishes.

`Read-ModuleOutcome` now reads the transcript for both paths and for the required-killer test
of section 21. `ContinuousIntegrationPolicyTests` pins the workflow invocation and the budget of section 14.
`WeeklyCampaign_OverlapsReaders_PreservingOrderDeadlinesAndImportFailures` uses simulated Lake
processes and a barrier to check overlap and verdicts. The timings above describe the sequential
run. The time saved depends on contention on the hosted runner.

## 26. The NEED-04 entries after Option C (2026-12-16)

The owner decision of 2026-12-16 (NEED-04 and PAT-09, Option C) replaced the repeated-name binder.
The arguments of one repeated name are all the same callable identity or all equal values, and a
definition beside a value is refused. `NeedBinder.bindName` keeps one `RepeatedGroup` per name, a
callable identity or a counted value. `checkAnchor` and the list of pending contributions are
deleted, so the anchors of both NEED-04 entries matched nothing. Sections 3 and 6 and the pilot
report describe the entries as they stood on their dates.

| Entry | Rule | Substitution | Witness |
| --- | --- | --- | --- |
| `need04-reference-value-at-once`, name kept | a callable-bearing occurrence is compared by identity alone and its VALUE is never demanded | the arm that records a first callable-bearing occurrence also reads `capabilities.whole` | `need04_reference_group_demands_no_value`, unchanged: `Same(x, x) = 0` / `P = tick()` / `Same(P, P)` is `0` with no tick |
| `need04-mixture-after-value-demand`, replacing `need04-pending-before-anchor` | a value-only occurrence of a callable group is refused after its projection, before its own VALUE is demanded | the arm that refuses it reads `capabilities.whole` first | `need04_mixture_refused_before_value_demand`, replacing `need04_anchor_value_before_pending`: `Same(x, x) = x` / `P = tick() * 0 + 5` / `Same(P, tick() + 4)` is a type failure with no tick |

`RequiredKillers` of the second entry stays `hunt-need-repeated-name-value-contribution-anchors`.
That case now reads `Same(x, x) = true` / `Same(x, y) = false` / `P = tick() * 0 + 5` /
`Same(P, tick() + 4), tick()` and gives `S[false, 1]`: the refused argument's tick never runs, so the
row's own tick is the first.

The runner was not run for this change. Both entries were measured by hand in a scratch Lake
workspace outside the tracked tree. It held the configuration, the model, the three corpora that
import the model alone and the witness module. Each substitution was applied to the LF-normalized
model with a script that requires exactly one match of the anchor, and `lake build KatLang` was
followed by one `lake env lean` per module. The unmodified model was clean on all four.

| Candidate | LanguageSpec | SemanticExplorer | SEM-2C | Witnesses |
| --- | --- | --- | --- | --- |
| unmodified model | clean (23 s) | clean (52 s) | clean (25 s) | clean |
| `need04-reference-value-at-once` | no guard reported: Lean aborted the module after 3 min 28 s | 6 failing guards | 0 | 2 failing guards, both NEED-04 witnesses |
| `need04-mixture-after-value-demand` | 1 failing guard, `hunt-need-repeated-name-value-contribution-anchors` | 0 | 0 | 1 failing guard, its witness |

The six SemanticExplorer guards are the specials `repeatedNameCallableThenValue`,
`repeatedNameFailedThenValue`, `repeatedNameAcrossCollectorCallable`,
`repeatedNameAcrossNestedGroupFailed`, `repeatedNameDotReceiverFailed` and
`repeatedNameValuelessBeforeVerdict`. Each writes a definition before a value, so the mutant's
demand runs or fails where the model refuses the mixture. The earlier substitution of this entry
also ended the specification corpus without a guard, and its note attributed that to the two
`reference-cycle-…` cases, where demanding a cyclic reference never ends in the model. The cause
was not re-examined here.

Not measured: the host-parent corpus, which imports laws modules, and the verdict the runner itself
gives each entry. `-CheckCatalog` over the six groups accepts all 24 entries. The weekly campaign
runs both entries against every corpus.
