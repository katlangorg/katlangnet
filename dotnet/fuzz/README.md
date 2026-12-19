# KatLang parser fuzzing

Coverage-guided fuzzing harness for the **raw** KatLang parser, targeting:

```csharp
Parser.ParseSyntax(source)   // the raw syntax boundary, before front-end elaboration
```

## Targets (`KATLANG_FUZZ_MODE`)

One harness, several targets. The environment variable selects which one the libFuzzer loop
drives; every target has a matching deterministic replay subcommand.

| `KATLANG_FUZZ_MODE` | Target | Replay subcommand |
|---|---|---|
| *(unset)* | `Parser.ParseSyntax` — the raw parser | *(paths only)* |
| `frontend` | `FrontEndPipeline.Process` — the elaborated front end; a source that loads also gets in-memory modules and deferred branches | `frontend-replay` |
| `evaluator` | the terminating evaluator subset | `evaluator-replay` |
| `metamorphic` | trusted program **pairs** under a declared relation | `metamorphic-replay` |
| `utf16` | difficult **UTF-16 source text**: lexer, parser, spans, line/column | `utf16-replay` |
| `editor` | **editor-tooling semantic model** (`KatLang.Semantics`): classification, hover, symbol lookup, navigation, outline, signatures | `editor-replay` |

The first three feed arbitrary bytes to the language as source text. The last three do not —
see [Operational-metamorphic fuzzing](#operational-metamorphic-fuzzing),
[UTF-16 fuzzing](#utf-16-fuzzing) and [Editor-tooling fuzzing](#editor-tooling-fuzzing).

`ParseSyntax` is the default target because it is the pure parser: it does **not** run load
elaboration, parameter detection, implicit-argument resolution, evaluation, or any
network path. The default target deliberately does not fuzz `Parser.Parse` (which adds the
front end), the evaluator, or module loading; the other targets do, and module loading only
through the frontend target's in-memory modules, never over a network.

The harness uses [SharpFuzz](https://github.com/Metalnem/sharpfuzz) (2.3.0) with the
libFuzzer engine via the `libfuzzer-dotnet` fork-server driver.

## Layout

```
dotnet/fuzz/
  KatLang.ParserFuzz/
    KatLang.ParserFuzz.csproj   # standalone harness; NOT in dotnet/KatLang.slnx
    Program.cs                  # libFuzzer entry point + byte->source decoding
    FuzzInvariants.cs           # the two post-parse invariants
    Replay.cs                   # deterministic replay mode (no fuzzing loop)
    Testcases/                  # tracked seed corpus (many tiny inputs)
    Metamorphic/                # operational-metamorphic target (case model, relations,
                                #   decoder, templates, executor, comparator, replay)
    MetamorphicTestcases/       # tracked metamorphic seeds (template payloads, not sources)
    Utf16/                      # UTF-16 target (tables, decoder, source builder, executor,
                                #   relations, fingerprint, replay)
    Utf16Testcases/             # tracked UTF-16 seeds (payloads in hex, never source text)
    Semantic/                   # SEM-2B grammar-aware semantic testing (generator, profiles,
                                #   runner, descriptors, replay, supervisor, coverage)
    SemanticTestcases/          # tracked kl-sem2b-case v1 descriptors (directly replayable)
  katlang.dict                  # libFuzzer dictionary of KatLang fragments
  run-campaign.sh               # WSL-side: get the verified driver + run libFuzzer
  libfuzzer-driver.sh           # WSL-side: pinned, digest-verified driver build + cache
  tests/libfuzzer-driver.tests.sh  # offline security tests for the driver bootstrap
  README.md                     # this file
  artifacts/                    # gitignored: publish output, corpus, crashes, logs
scripts/
  fuzz-parser.ps1               # Windows-side orchestration (publish + instrument + run)
```

The harness project stays outside `dotnet/KatLang.slnx`, with two deliberate exceptions: the
`Metamorphic/` and `Utf16/` folders are compiled into `dotnet/tests/KatLang.Tests` as
shared source, so `MetamorphicFuzzHarnessTests` and `Utf16FuzzHarnessTests` exercise exactly the
decoder, template, executor and replay driver the campaign runs instead of a second copy. `Utf16/`
also pulls in the five harness files it reuses rather than reimplements — `SourceSpanValidator.cs`,
`FuzzInvariants.cs`, `FrontEndInvariants.cs`, `FrontEndModuleStage.cs`, `FrontEndFingerprint.cs` —
and the shared metamorphic, semantic and editor sources call the capture owner-depth check of
`FrontEndInvariants.cs` from there (see Capture owner depths). The SEM-2B `Semantic/`
folder is shared the same way, and in the other direction this project links the test project's
symbol-addressed grammar model (`dotnet/tests/KatLang.Tests/StructuralFuzz/StructuralModel.cs` and
`StructuralFuzzer.cs`) so its `semantic-*` commands rebuild cases with exactly the generator the
tests run. Nothing else in `dotnet/fuzz/` is part of normal validation, and none of the shared files may
reference SharpFuzz. The whole harness is still compiled on every pull request: the build-only
`Standalone tool build` CI job runs `scripts/build-standalone-tools.ps1`, which builds this project in
Debug and Release (locally: `pwsh -NoProfile -File ./scripts/build-standalone-tools.ps1`).

## Invariants

After every parse the harness asserts three properties (a violation throws and is
recorded as a crash). Ordinary parser **diagnostics are expected and are not failures** —
the harness never asserts that malformed input is rejected.

1. **Diagnostic spans are well-formed and in bounds.** Every diagnostic span has
   line/column `>= 1`, an end not preceding its start, a line within the source, and a
   column within the line's width (allowing the one-past-end EOF position). The check
   reproduces the lexer's exact bookkeeping: a line boundary is `\n` only, `\r` is
   transparent, and every other character advances the column by one — so CRLF,
   lone-CR, empty input, and EOF spans do not produce false positives. Only two kinds of
   diagnostic have no span: the whole-document source-length limits, and the
   `DiagnosticCountExceeded` marker that ends a list truncated at the diagnostic limit
   (1,000 by default). An unpositioned marker earlier in the list fails the check. Before
   2026-12-02 the check rejected the final unpositioned marker as well, so an input with
   more raw diagnostics than the limit crashed the raw, frontend and UTF-16 targets
   (`FuzzRawDiagnosticSpanInvariantTests`).
2. **AST traversal is total and terminates.** The full raw AST (every algorithm,
   property, branch, pattern, expression, and nested block) is walked via the shared
   `AstWalker`, without assuming the program is semantically valid.

### Capture owner depths (frontend target)

The `frontend` target runs the stages listed in `FrontEndInvariants.cs` on every input, and the
UTF-16 target calls the same stages. One of them reads the exposure metadata the front end
publishes:

**No published capture requirement has a negative owner depth.** A local-only property names
each owner it needs by position: `0` is its declaring owner, `1` or more an enclosing one,
counted in runtime scope levels. A negative depth names no level. No activation can supply it,
so the evaluator refuses the member wherever it is read. Owner decision Q1 (2026-11-14) retired
such entries, and the exposure resolver answers `-1` only for an owner on no level of the
declaring chain. A tree that publishes one fails the input, with the declaration, the required
name, the depth and the captures the declaration published (here the seed
`px_consulted_level_reader` on the front end of `aac4b59d`, before the repair named below):

```text
FAIL [FrontendTraversal] px_consulted_level_reader
     FrontEndInvariantException: frontend tree publishes a capture requirement with no reachable owner: property 'X' declared at [13:12, 13:13) requires 'z' at owner depth -1 (published captures: p@0, q@1, z@-1, z@0).
```

* **Which trees.** The check covers the frontend result, its repetitions, the intervening
  input-independence probe and the sampled `Parser.Parse` root. For a source that loads, stages 8
  and 9 add the tree the in-memory modules give it, before and after the selections, and every
  body a selection publishes (see Deferred branches below). The UTF-16 frontend modes reuse
  that checked result for diagnostic bounds. The UTF-16 engine-parse mode also checks its own
  public parse. The structural fingerprint those stages compare (`FrontEndFingerprint`)
  holds no capture position, so each tree is checked by itself, and the fingerprint's text is
  unchanged. A recovery tree is checked like a clean one: the front end publishes its metadata
  beside the diagnostics.
* **Which declarations.** All of them, once. The walk (`PublishedRequirementWalker`) passes
  declarations written inside output rows, call arguments and captures, and expands a shared node
  once. The [build comparison](#comparing-two-builds) reads requirements through the same walk, with
  the text it had before.
* **What is not judged.** Every non-negative depth passes, including one past the outermost level
  of the declaring chain and one that lands on a level binding no such name. Which level binds the
  name, and so which owner a position selects, is exposure semantics: the resolver's decision,
  pinned by `ExposureConsultedLevelLandingTests`, `ExposureCheckSiteTests` and the exposure
  census.
* **Deferred branches.** Stages 1 to 7 call the no-download pipeline, which defers nothing.
  Stages 8 and 9 process a source that loads again with the in-memory modules, so its
  load-bearing clause branches become deferred regions. `FrontEndInvariants.CheckCaptureOwnerDepths`
  checks the eager tree with each placeholder as stored and the captures published on the clause
  family, then each body a selection publishes, which the walk enters from its region. Reading
  metadata never materializes a region.
* **Other targets.** Each of the following already owns an elaborated `Parser.Parse` tree and
  calls the same check on it, a recovery tree included, without parsing again: the evaluator
  target on its first parse, sampled determinism and input-independence observations, and replay
  and classification parses. The elaborated editor mode checks the tree it hands to the model.
  The semantic runner and reducer check each member they parse with the host fixture's operations.
  The evaluator surfaces of the metamorphic target also check their parses, including when a
  semantic profile calls them. The engine surfaces (`KatLangEngine.Run`, `RunAsync`, `EvaluateToAtoms`, the
  exact formatter) parse inside the engine and expose no tree, so they are not checked. A violation
  escapes as a crash in every target, never as a finding or a mismatch.

```powershell
# the frontend seeds, then the archived cohorts of the off-chain differential (when present)
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- frontend-replay dotnet\fuzz\KatLang.ParserFuzz\FrontendTestcases
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- frontend-replay C:\Temp\f5scc\fuzz\s1 C:\Temp\f5scc\fuzz\s2 C:\Temp\f5scc\fuzz\s3 C:\Temp\f5scc\fuzz\s4
```

The invariant comes from the archived input `g44_03532.kat`. Until `cceb2dc2` (2026-11-28) the
settlement share handed four of its declarations a sibling's `z` at depth `-1`
(`evaluator-and-hosting.md`, THE CONSULTED LEVEL IS A LANDING). On 2026-11-30, `frontend-replay`
over the 24,000 archived programs of that differential failed exactly that input with the front
end of `aac4b59d` (the repair's parent) and none with `cceb2dc2` or `b80f35b3`; the 4,000
generated off-chain programs and the tracked seeds pass as well. On 2026-12-02 all 24,000 passed
again on `7f2e5d2c` through the module-aware replay entry point. The off-chain
audit's generators recreate every file exactly (`gen_fuzz.py` with seeds 11 and 33,
`gen_fuzz2.py` with seeds 22 and 44, for 4,000, 6,000, 6,000 and 8,000 programs). The SHA-256 of
the [per-file manifest](manifests/f5scc-fuzz.sha256) in `sha256sum` format is
`1a30fb14465e349f25e42e7c533846d4ca4e356e5ccebf52340915029757db29`. None of them loads a
module, so every one skips stages 8 and 9: 1,450 have no diagnostics and skip without the load
search, and 22,550 skip after it. These cohorts therefore test the capture check on no-download
trees only.
The seeds `px_consulted_level_reader` (that input, minimized), `px_consulted_level_clean` and
`px_capture_depths` keep the shape in the frontend corpus, and
`FrontEndCaptureOwnerDepthInvariantTests` gives the invariant the old publication on every pull
request. Under the check-site rule (2026-11-29) those inputs no longer depend on the consulted
level's landing. The seed `px_consulted_level_reentry` does: a reader inside the consulted level
re-enters it by name, and a scratch build without the landing publishes `X`'s `z` at depth `-1`
there, which the invariant fails (`ExposureConsultedLevelLandingTests`, the re-entry shapes).
The fuzz grammar generates 50 re-entry cases, each with an outer-binding control. The first 27
cover the inside route (name or transparent alias), inside holder and outside reader. Nine more
select through the enclosing namespace's name (`M.L.D`). The absence series is the landing tests'
hand-written deeper program, then the same program with 16 and 17 owners that neither reader's
chain holds: the absence record's limit, and one owner past it. One recovery tree carries four
front-end diagnostics. The shared-settlement series (2026-12-04) gives the absence series' program
`M`'s own reader `Z = M.L.D + m` at 15, 16 and 17 owners. `M`'s level is settled first, so the
other readers meet `Z`'s settlement in the share. The bound-owner series (2026-12-04) sets the
qualified member reader's program inside 13 to 16 enclosing owners `Wk(vk)`, each one's output its
call of the next, with `U` also reading every `vk`. The inside reader's reference is then settled
again above `L` with those owners bound, and from 15 owners (16 in the control) a reused settlement
is past the bound-owner footprint's limit while every absence record stays complete. The
mixed-footprint series (2026-12-06) sets that program inside 8 enclosing owners, with `D` also
reading the members of 6, 7 or 8 root-level owners in a branch no run takes: from 7 such owners (8
in the control) a reused settlement is past the footprint's limit with present and missing
memberships together, while either kind alone stays below it. The family's
first case reproduces the tracked seed byte for byte. The family tests run the frontend checks on
all 100 sources. Wrapper parity and input independence follow their usual sampling. All 100 skip the
module stages. On the 2026-12-03
scratch build without the landing, the capture invariant failed 39 of the then 40 re-entry cases
and passed all 40 controls. The 17-owner case passed, because its inside settlement's absence
record is past the limit and answers only its own site. On the 2026-12-04 build it failed the same
39 and passed all 43 controls. The shared-settlement series' re-entry cases at 15 and 16 owners
publish `z@-1` in ExactBoundOwners only, where the family's mode comparison fails them. With the
bound-owner series a later scratch build of that day published `z@-1` in 43 re-entry cases in both
sharing modes, the series' four among them, and in none of the 47 controls. On 2026-12-06 a
scratch build without the landing published it in 46 re-entry cases in both sharing modes, the
mixed-footprint series' three among them, in the same two cases in ExactBoundOwners alone, and in
none of the 50 controls (`docs/design/differential-observations.md`, Consulted-level re-entry
family).

List the case IDs, then pass an ID to print its ordinary source:

```powershell
dotnet run --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-reentry-source
dotnet run --no-build --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-reentry-source clr/root-level/name-member/row-name
```

### Deferred branches (frontend target, stages 8 and 9)

A clause branch that owns a `load` is a deferred region only when the front end has a
downloader, so stages 1 to 7 never meet one. Stages 8 and 9 (`FrontEndModuleStage.cs`) run for a
source whose no-download result kept a load directive. A diagnostic-free result ends at stage 7
immediately. A result with diagnostics also ends there if the production load walker finds no directive.

1. **Module process (stage 8).** `FrontEndPipeline.ProcessAsync` processes the source with a
   downloader over the frozen table `FrontEndModules` and source-processing limits of 16 downloads
   and an import depth of 8 per input. The check reads the tree before any selection: each
   placeholder's provisional body as stored, and the captures its clause family publishes. Every
   region must still be unselected (no attempt, no published body, no waiting consumer), and
   reading the metadata requests nothing.
2. **Deferred selection (stage 9).** Only a result without front-end errors has a branch selected,
   since no other is ever evaluated; a recovery tree keeps its provisional check and every branch
   untaken. The regions are taken in walk order: the eager tree's, then those each published body
   adds. Within each walk's regions the first and every second one after it are selected, at most
   four in all, through `DeferredModuleRegion.MaterializeAsync`, the call an evaluation makes on
   selecting the branch; the others stay untaken. A selection makes exactly one attempt. A refused
   one publishes nothing. A successful one publishes the body it returns, and a second selection
   returns that body with no attempt and no request. Each published body is checked, every untaken
   branch is still unselected afterwards, and the whole tree is checked again: that walk must reach
   exactly the published bodies and the listed regions.

| Module (`https://katlang.org/fuzz/…`) | What it holds |
|---|---|
| `a.kat` | a value member, `A` |
| `f.kat` | a callable member, `Inc(x)` |
| `n.kat` | `N(p)`, whose body declares a capture of `p` |
| `e.kat` | declarations held by an output row (in `E`) and by a call argument (in `H`) |
| `d.kat` | a load-bearing family of its own, `D`, deferred again inside the body that loads it |
| `y.kat` | `X = y * 10`, refused when a branch loads it on demand inside an owner of `y` (`DeferredBranchForwardsEnclosingParameter`) |
| `cycle.kat` | a module that loads itself (`LoadCycle`) |
| `bad.kat` | module source with a syntax error |

Any other URL fails the way a missing file does (`LoadFetchFailed`). The downloader completes
every request synchronously and logs it, and nothing reads the network, the clock or a random
source, so an input replays from its bytes. `frontend-replay` adds a line counting what its passing
inputs that load reached (the frontend seeds on 2026-12-02):

```text
frontend-replay: 103 input(s), 0 failure(s).
frontend-replay modules: 20 passing input(s) with a load, 13 with deferred branches; 23 branch(es): 15 materialized, 3 refused, 5 untaken.
```

The `md_*` and `mc_*` seeds of `FrontendTestcases/` and `Testcases/clause_load_branch` reach
both stages. The `md_*` seeds cover selected and untaken branches of one family, a deferred family
inside a published body, declarations in output rows and call arguments, refused selections, a
recovery tree and eagerly loaded modules. The `mc_*` seeds are clean clause families: with the
modules served they have no front-end error, so stage 9 selects their branches, and every selected
branch publishes its body. They cover a value member (`mc_value`), a body that captures the clause
binder and the host's parameter (`mc_capture`), a load held by a declaration (`mc_load_holder`),
three load-bearing branches with one untaken (`mc_alternating`) and bodies published inside
published bodies: a family written in the input at depth 1 (`mc_nested_root`) and a module's
family at depth 2 (`mc_nested_module`). `Testcases/` is the corpus a default `-Mode frontend`
campaign starts from; pass `-SeedDir "$PWD\dotnet\fuzz\KatLang.ParserFuzz\FrontendTestcases"` to
`scripts\fuzz-parser.ps1` to start from the frontend seeds. `katlang.dict` lists every served URL,
so the mutator can write a load the downloader answers. `FrontEndCaptureOwnerDepthInvariantTests`
pins what each seed reaches and the URLs it requests in order, and for each `mc_*` seed the depth
and origin of every published body and the value an evaluation returns. It also pins that an
evaluation of the same source requests the stages' modules first, that one input requests at most
16, and that a negative depth on any declaration these trees hold fails the invariant.

**Which seeds reach stages 8 and 9 (measured 2026-12-02).** Matched 600-second campaigns ran on
`7f2e5d2c` with the invariant repair above, all with the same build, engine seeds 7101 to 7103 and
`-Mode frontend -MaxLen 16384 -Timeout 5 -RssLimitMb 2048`. They started from
`Testcases/` (T), `FrontendTestcases/` before the `mc_*` seeds (F) or a directory holding copies
of both (U). Each writable corpus started empty. The retained files differed from the seed files by content.
The configured input bound was the same, but libFuzzer's observed mutation length limit stayed
at the largest seed size (123 bytes for T and 2,801 for F and U). The following counts are
means over the three engine seeds unless marked otherwise.

| | T | F | U |
|---|---:|---:|---:|
| executions (exec/s) | 72,019 (119) | 38,842 (64) | 44,529 (73) |
| retained inputs that kept a load (stage 8) | 836 | 1,299 | 1,254 |
| ... with deferred branches | 218 | 764 | 703 |
| ... that made a selection (stage 9) | 4.3 | 12.3 | 9.0 |
| ... with a refused selection | 2.7 | 11.0 | 8.7 |
| ... that published a body | 1.7 | 1.3 | 0.3 |
| ... that fetched a served module | 47 | 156 | 215 |
| capture requirements read before selection | 201 | 3,316 | 2,553 |
| additional capture requirements observed after selection | 1.7 | 3.7 | 1.0 |
| distinct stage 8/9 outcomes over the three runs | 21 | 84 | 70 |

F gave the broadest selection and refusal coverage at 54% of T's throughput and a similar
feature gain. Outcomes distinguish region counts, selections, publications, refusals and URL
observations. U shared 49 outcomes with F and added 21 that F missed. It also fetched served
modules in more retained inputs. About 98% of retained mutants with deferred branches had
front-end errors that precluded selection. A separate repeat of seed 7101 for each arm found
five body-publishing inputs in U, including a nested region. These sparse counts do not
establish a best corpus for materializing bodies.

Use `FrontendTestcases/` for broader stage-8 and refusal coverage. Three same-seed repeats
agreed for the first 55 to 343 logged NEW/REDUCE events before diverging. Replay of the
saved bytes gave identical module counts. Before a fresh run,
rename the previous `dotnet/fuzz/artifacts/corpus-frontend` instead of passing `-FreshCorpus`,
which deletes it.

**Clean clause-family seeds (measured 2026-12-02).** Twelve 600-second campaigns compared the
frontend seeds without the `mc_*` seeds (C, 97 files) and with them (P, 103 files). All used one
instrumented publish of `d4f44922` and the settings above. Engine seeds 7101 to 7105 ran in
alternating arm order, and seed 7101 ran once more for each arm. Each writable corpus started
empty. Deterministic replay of the starting seeds gave these counts before any mutation.

| Initial seeds | Inputs | Kept a load | Made a selection | Published a body (nested) | Branches selected / published / refused / untaken |
|---|---:|---:|---:|---:|---:|
| C | 97 | 14 | 6 | 4 (1) | 8 / 5 / 3 / 4 |
| Six additions alone | 6 | 6 | 6 | 6 (2) | 10 / 10 / 0 / 1 |
| P | 103 | 20 | 12 | 10 (3) | 18 / 15 / 3 / 5 |

The mutation counts exclude the initial seeds and three retained files with the same bytes as
a seed in that run's starting set. The table gives means over the five matched starts.

| | C | P |
|---|---:|---:|
| executions (exec/s) | 25,275 (41) | 25,682 (42) |
| features gained after the seeds (`ft` at DONE minus INITED) | 67,614 | 63,960 |
| retained mutated inputs | 3,156 | 3,235 |
| ... that kept a load (stage 8) | 972 | 1,386 |
| ... with deferred branches | 520 | 815 |
| ... that made a selection (stage 9) | 9.2 (5 to 14) | 20.8 (18 to 27) |
| ... that published a body | 1.4 (0 to 3) | 6.6 (5 to 8) |
| ... with a nested publication | 0.4 (0 to 1) | 1.2 (1 to 2) |
| ... that had a selection refused | 7.8 | 17.2 |
| ... that published one body and refused another | 0 | 3.0 (0 to 5) |
| branches selected / published / refused | 12.2 / 1.8 / 10.4 | 26.6 / 7.8 / 18.8 |
| branches left untaken | 781 | 1,093 |

Over the five starts C retained 15,780 mutated file occurrences (15,776 distinct by SHA-256)
and P retained 16,176 (16,175 distinct). C had 7 distinct publishing inputs, including 2 with
nested publications. P had 33, including 6 with nested publications. Of the 6, one published
a nested family written in the input. The others published a family from a module. Text similarity
puts 21 of P's 33 closest to an `mc_*` seed. This cannot establish parentage. The closest seed
was an `mc_*` seed for 2,825 of P's 6,932 stage-8 inputs and 472 of C's 4,860, even though C
never saw one.

A publication shape records the depth and origin of each body stage 9 published, retaining
multiplicity. The six seeds added three shapes to the starting set. The two depth-0 bodies of
`mc_alternating` occurred only in seed replay. P's mutants retained the shape of
`mc_nested_root` once in the matched starts and that of `mc_nested_module` once in the repeat.
Every observed mutant shape already occurred in at least one seed. Six further *outcomes*
combined a publication with a refusal. The table below gives one retained input for each.
Recovery trees still held 98% (C) and 97% (P) of the mutants with deferred branches, and P
gained 5% fewer features after initialization. For engine seed 7101 the original and repeat runs
retained 3 and 4 publishing inputs in C, and 5 and 4 in P. Their retained files overlapped by
6.7% and 8.5% respectively (Jaccard).

Each listed edit applies to the seed's LF bytes. The parenthesized digest is the first 12 hex
digits of the resulting SHA-256. These are harness selections. In ordinary evaluation the
`G(0)` mutant returns 0 after fetching only `a.kat`, and the depth-2 mutant reports
`UnresolvedImplicitParams` before fetching a module. Their unmodified seeds evaluate to 3 and 2.

| Published; refused | Input | Run |
|---|---|---|
| depth 0 and 1, both written in the input | `mc_nested_root`; mutant `G(1)` to `G(0)` (`0a0295df854c`) | P-7105 |
| depth 0, 1 and 2 (`d.kat`) | `mc_nested_module`; delete the three bytes `= n` from `F(n) = n`, keeping the preceding space (`626bacc8282a`) | P-7101, repeat |
| depth 0; depth 0, `InvalidLoadUrl` | `mc_alternating`, `katlang` to `katlalg` in the first URL (`4b47cb8e2784`) | P-7103 |
| depth 0; depth 0, `LoadFetchFailed` | `mc_alternating`, 37 bytes `0xA6`, one `0xE6` and 48 `0xA6` inserted after `fuz` in the first URL (`de9cc59293a6`) | P-7105 |
| depth 0; depth 0, `UndeclaredIdentifier` | `mc_alternating`, `F(n) = {` to `F(nnot) = {` (`f8df45ce7581`) | P-7103 |
| depth 0; depth 1, `InvalidLoadUrl` | `mc_nested_module`, the `/` after `katlang.org` in the second URL to byte `0xAF` (`d03bd80fd27a`) | P-7101, repeat |
| depth 0; depth 1, `LoadFetchFailed` | `mc_nested_module`, `fuzz` to `fuzj` in the second URL (`74ac2b0c9f1d`) | P-7102 |
| depth 0; depth 1, `UnforwardableParameter` | `mc_nested_root`, `Inc(m)` to `InC(m)` (`e5b2c484f858`) | P-7104 |

To rerun one pair from the repository root, start with the driver's writable directories
(`corpus-frontend` and `crashes-frontend`) absent. Rename any earlier runs you want to keep.
The driver prints its libFuzzer exit code and crash count. Both were zero for all twelve runs.

```powershell
$ErrorActionPreference = 'Stop'
$artifacts = "$PWD\dotnet\fuzz\artifacts"
$pair = [guid]::NewGuid().ToString('N')
$P = "$PWD\dotnet\fuzz\KatLang.ParserFuzz\FrontendTestcases"
$C = New-Item -ItemType Directory -Path "$artifacts\seeds-C-$pair"
Get-ChildItem -File "$P\*" -Exclude 'mc_*' | Copy-Item -Destination $C.FullName
$seedDirs = @{ C = $C.FullName; P = $P }
$options = @('-Mode', 'frontend', '-FuzzerSeed', '7101', '-MaxTotalTime', '600',
             '-MaxLen', '16384', '-Timeout', '5', '-RssLimitMb', '2048')
foreach ($arm in 'C', 'P') {
    if ((Test-Path "$artifacts\corpus-frontend") -or (Test-Path "$artifacts\crashes-frontend")) {
        throw 'Archive the previous frontend corpus and crash directories before starting a new arm.'
    }
    $log = "$artifacts\campaign-$arm-$pair.log"
    powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 -SeedDir $seedDirs[$arm] @options |
        Tee-Object -FilePath $log
    if ($LASTEXITCODE -or !(Select-String -Quiet -Path $log -Pattern '^libFuzzer exit code: 0$') -or
        !(Select-String -Quiet -Path $log -Pattern '^crash artifacts: 0 ')) { throw "Check $log" }
    Rename-Item "$artifacts\corpus-frontend" "corpus-$arm-$pair"
    Rename-Item "$artifacts\crashes-frontend" "crashes-$arm-$pair"
    dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- frontend-replay "$artifacts\corpus-$arm-$pair"
    if ($LASTEXITCODE) { throw "Replay failed for $arm" }
    $options += '-SkipBuild'
}
```

Replay reports raw totals for each saved corpus. For mutation-only counts, exclude files whose
SHA-256 matches any seed in that arm. Keep repeated starts separate from the matched means.
`frontend-clause-census` (below, Module clause family) does both.

**Module clause family.** `Semantic/ModuleClauseFamily.cs` grows the `mc_*` seeds into 25
deterministic sources. Like the consulted-level re-entry family, it enumerates every path of a
choice tree (`SemanticGrammar.BuildModuleClause`), so the list and every id are stable. A
publishing case (`mcf/{lead}/{nest}/{capture}`, 19 cases) takes one of three depth-0 leads:
`single` (one load-bearing branch), `alternating` (three, the first and third selected and the
second untaken) or `eager-module` (the root also opens `d.kat`, whose family is listed and
selected first). The selected body nests nothing (`leaf`), opens `d.kat` (`module`), holds a
family written in the input (`input`) or continues that chain: `input-module`, `input-input`,
`input-alternating` (two selected depth-1 bodies) and `input-input-module` (`d.kat`'s family at
depth 3). Only `single` reaches depth 3. Under `alternating` the module would need a fifth
selection. Under `eager-module` its region was already listed at depth 0. The deepest written declaration reads no binder (`none`), its own (`own`), or
every binder and the parameter of a `Host(y)` wrapper (`all`); the capture rotates with lead and
nesting. A mixed case (`mcf/mixed/{site}/{cause}`, 6 cases) writes one of the six mixed outcomes
of the table above as a clean program: a sibling depth-0 branch refused by an `http` URL, by a
module nothing serves or by an undeclared name in its output row, or the nested family's branch
refused by the same two URLs or by a name its row forwards (`UnforwardableParameter`). Every case
uses only the modules above. Its outcome (regions, publications by depth and origin, refusals,
requests, and the evaluation's value or error) is constructed from its factors, not recorded from
a run.

```powershell
# list the ids; print one case; write every case as a seed file (identical files are kept, a differing one fails)
dotnet run --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-source
dotnet run --no-build --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-source mcf/single/input-input-module/none
dotnet run --no-build --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-source --write dotnet/fuzz/artifacts/clause-family
# every case, or the named ones, through the stages and an evaluation, against its constructed outcome
dotnet run --no-build --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-replay
# what stages 8 and 9 reach on any file, or each file of a directory, in the same terms (nothing is evaluated)
dotnet run --no-build --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-observe dotnet/fuzz/artifacts/clause-family
```

The 19 publishing cases reach 17 publication shapes. Under `eager-module`, `module` and
`input-module` repeat the shapes of `leaf` and `input`: a module is elaborated once per program,
so a nested `open` of the `d.kat` the root opened adds no region. Five shapes already occur in the
tracked seeds: one or two bodies at depth 0, a written family at depth 1, and `d.kat`'s family at
depth 1 or 2. The other twelve are new. Each row below names the case that replays one; origins
are the input unless a module is named.

| Published | Case |
|---|---|
| depth 0, 1 and 2 | `mcf/single/input-input/own` |
| depth 0, 1 and 2, then 3 in `d.kat` | `mcf/single/input-input-module/none` |
| depth 0, then 1 twice | `mcf/single/input-alternating/all` |
| depth 0 twice, then 1 in `d.kat` | `mcf/alternating/module/all` |
| depth 0 twice, then 1 | `mcf/alternating/input/none` |
| depth 0 twice, 1, then 2 in `d.kat` | `mcf/alternating/input-module/own` |
| depth 0 twice, 1 and 2 | `mcf/alternating/input-input/all` |
| depth 0 twice, then 1 twice | `mcf/alternating/input-alternating/none` |
| depth 0 in `d.kat` and in the input | `mcf/eager-module/leaf/all` |
| depth 0 in `d.kat` and in the input, then 1 | `mcf/eager-module/input/own` |
| depth 0 in `d.kat` and in the input, 1 and 2 | `mcf/eager-module/input-input/none` |
| depth 0 in `d.kat` and in the input, then 1 twice | `mcf/eager-module/input-alternating/own` |

`ModuleClauseFamilyTests` pins the ids and the factor coverage. For every case it checks that the
front end is clean with the modules served, and that the stage report and an independent walk find
the constructed publications, refusals, requests and deepest captures. It also checks the
evaluation, the three commands, and that the twelve shapes are absent from the tracked seeds.

**The family against the `mc_*` seeds (measured 2026-12-03).** Twelve 600-second campaigns
compared P, `FrontendTestcases/` as tracked (103 files, the six `mc_*` seeds included), with G:
the same files without the `mc_*` seeds, plus the 25 cases written by `frontend-clause-source
--write` (122 files). All used one instrumented publish of the candidate on `385856d6` and the
settings above. Engine seeds 7101 to 7105 ran in alternating arm order, and seed 7101 ran once
more for each arm. Each writable corpus started empty. libFuzzer's length limit stayed at 2,801
bytes in every run: the largest seed, present in both arms. Before any mutation:

| Initial seeds | Inputs | Kept a load | Made a selection | Published a body (nested) | Published and refused | Publication shapes |
|---|---:|---:|---:|---:|---:|---:|
| P | 103 | 20 | 12 | 10 (3) | 0 | 6 |
| G | 122 | 39 | 31 | 29 (16) | 6 | 18 |

The means below cover the five matched starts. The mutation counts exclude two retained copies of
a G seed (`cf_public_mismatch` in G-7101, `md_nested` in G-7104).

| | P | G |
|---|---:|---:|
| executions (exec/s) | 34,870 (57) | 29,280 (48) |
| features at initialization / gained after it | 77,040 / 67,984 | 83,912 / 62,852 |
| retained mutated inputs | 3,753 | 3,521 |
| ... that kept a load (stage 8) | 1,679 | 2,025 |
| ... with deferred branches | 925 | 1,641 |
| ... that made a selection (stage 9) | 21.2 (9 to 28) | 42.0 (33 to 51) |
| ... that published a body | 6.8 (5 to 8) | 28.4 (19 to 35) |
| ... with a nested publication | 1.4 | 10.8 |
| ... with a body published at depth 2 or more | 0.2 | 2.2 |
| ... that had a selection refused | 17.6 | 35.8 |
| ... that published one body and refused another | 3.2 (2 to 6) | 22.2 (14 to 28) |
| branches selected / published / refused | 28.0 / 8.4 / 19.6 | 89.8 / 49.8 / 40.0 |

Over the five matched starts, each retained input counted once by what it reached:

| | P | G |
|---|---:|---:|
| inputs with a publication shape no seed publishes | 0 | 0 |
| inputs repeating a seed's shape without a refusal (shapes) | 18 (5) | 31 (14) |
| ... a shape only the family's cases publish | 0 | 17 (9) |
| inputs refused without publishing | 72 | 68 |
| inputs that published and refused (distinct outcomes) | 16 (6) | 111 (37) |
| ... outcomes that no seed of either arm reaches (inputs) | 0 | 31 (68) |
| seed shapes that no mutated input published, including mixed inputs | 1 of 6 | 3 of 18 |

Negative findings: no mutated input of either arm, the repeats included, published a shape that
no seed publishes, and the published part of every input that also had a refusal was a seed's
shape too. The G seeds introduce twelve shapes. G's matched mutants repeated nine of them in
37 inputs (17 without a refusal and 20 mixed). Neither they nor G's repeat published `depth 0,
then 1 twice`, `depth 0 twice, then 1 in d.kat` or `depth 0 twice, then 1 twice`. P's matched
mutants missed just `mc_alternating`'s two depth-0 input bodies. Three G matched mutants
published that shape with a refusal, and one G repeat mutant published it without a refusal.
G ran 16% fewer executions, with more of its inputs keeping a load, and gained 7.5% fewer
features after initialization, though it ended 1.2% higher. Recovery trees still held
98% (P) and 97% (G) of the mutants with deferred branches. P's six mixed outcomes are the six
that the family writes as seeds, and G's mutants reached all six again.

All 31 additions from G are mixed outcomes. Each refusal keeps its depth, origin and diagnostic
code together. Five outcomes (5 inputs) refuse two selections. Three of those publish one input
body at depth 0 and refuse selections at depths 0 and 1. Input `754f82ebc13a` gets
`InvalidLoadUrl` at both depths. Input `0c63ae3b8ba1` gets `LoadFetchFailed` at depth 0 and
`InvalidLoadUrl` at depth 1, and input `6e612a47074a` gets those codes in reverse order. Of the
outcomes with one refusal, six (11 inputs) refuse at depth 2, eight (31) publish the eager
`d.kat` body and refuse at depth 0 or 1, ten (17) publish several input or nested-module bodies
and refuse at depth 0 or 1, and two (4) pair a code with a depth absent from the seed mixed
outcomes (`UnforwardableParameter` at depth 0, `UndeclaredIdentifier` at depth 1). The closest
seed by byte similarity for each G representative was a family case.

| Published; refused | Input | Run |
|---|---|---|
| `d.kat`'s body at depth 0; depth 0, `InvalidLoadUrl` | `mcf/eager-module/module/none`, byte `0xF2` inserted before the third URL's `https` (`39faa0064963`) | G-7104 |
| depth 0 and 1; depth 2, `InvalidLoadUrl` | `mcf/single/input-input-module/none`, the first `/` of the third URL to `.` (`bed96767df48`) | G-7105 |
| depth 0 and 1; depth 0 `LoadFetchFailed`, depth 2 `InvalidLoadUrl` | `mcf/alternating/input-input/all`, `"a"` inserted before `.kat` in the first URL and `#` before the `g` of `org` in the fifth (`0074b8c18215`) | G-7103 |
| depth 0 twice, then 1; depth 1, `InvalidLoadUrl` | `mcf/alternating/input-alternating/none`, the first `/` of the fourth URL to `.` (`3c9ef892d9fe`) | G-7103 |
| depth 0; depth 0, `UnforwardableParameter` | `mcf/alternating/leaf/own`, `V = A + k` to `V = AA+ k` (`1073010f4ff1`) | G-7102 |

The same-seed repeats of 7101 shared 3.1% (G) and 4.1% (P) of their retained files with the
first runs (Jaccard). They retained 21 and 4 publishing inputs, against 19 and 6. G's repeat
reached 7 of the 31 new outcomes again and none outside them. To reconstruct and verify every
example from the repository root, run the commands below. The [example manifest](manifests/module-clause-mixed.tsv)
has one representative for each of the 31 G additions and each of P's six mixed outcomes.
Every row records its run, SHA-256, starting seed, publications, paired refusals, and byte edits
in descending seed-offset order (`offset:bytes-to-remove:hex-to-insert`). The script prints the
paths of the reconstructed inputs so any one can be passed to `frontend-clause-observe`.

```powershell
dotnet build dotnet/fuzz/KatLang.ParserFuzz
pwsh -NoProfile -File dotnet/fuzz/replay-module-clause-examples.ps1
```

To rerun a campaign pair, take the recipe
above, build G's directory in place of C's, and loop over `'P', 'G'`:

```powershell
$G = New-Item -ItemType Directory -Path "$artifacts\seeds-G-$pair"
Get-ChildItem -File "$P\*" -Exclude 'mc_*' | Copy-Item -Destination $G.FullName
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- frontend-clause-source --write $G.FullName
$seedDirs = @{ P = $P; G = $G.FullName }
```

`frontend-replay` gives each corpus's totals, and `frontend-clause-observe` lists the published
places and refused selections in sorted order. The workloads were matched by engine
seed, settings and elapsed fuzzing time. The execution counts differed. All campaign measurements
use the original instrumented publish; the saved bytes allow independent replay after changes
to the observation code.

**The census (`frontend-clause-census`).** One command counts this section's tables from saved
inputs. It applies `frontend-clause-observe`'s observation to each file and evaluates nothing.
`--seeds NAME=DIR` names a seed set. `--matched NAME=DIR` and `--repeat NAME=DIR` name a corpus
that a matched start or a separate repeat retained from set NAME, labelled by its directory's
name. A corpus file with the bytes of a seed of its own set is a seed copy, listed and left out.
Every other file is a mutation, and one with another set's seed bytes is listed too. Counts are
file occurrences, and the pooled and outcome counts also give distinct contents (SHA-256), each
observed once. The means and pools cover the matched starts; repeats are pooled apart. A shape
keeps the depth, origin and multiplicity of every published body. An outcome adds the refusals,
each with its depth, origin and code, in selection order. So inputs `0c63ae3b8ba1` and
`6e612a47074a`, whose two codes are swapped between depths 0 and 1, are two of the 31 additions.
Keying them by sorted places and sorted codes apart would merge them.

The census then compares those additions by start and by group, always as the same outcomes. A
corpus's start is the part of its directory's name after the last hyphen (or the full name if
there is no suffix). In the names below, that is the engine seed, and `7101r` is a start of its
own. If several corpora of one set and role have the same suffix, the census gives each its
own row with its directory name in parentheses. They all contribute to the group's totals.
Only unambiguous pairs contribute to the win counts. For each start, the census lists every
set's distinct additions and their inputs, including starts with none.
It also counts the additions its sets reached in all and in common. Each later set is compared
with each earlier one over the matched starts: more, equal or fewer distinct additions. A group
is the matched starts or the repeats of one set. For each group the census gives its pooled
additions, the additions per start, how many starts reached each addition, and the mean Jaccard
overlap of two starts' additions. Then come the corpus pairs that share an addition, the
additions shared by each pair of groups, and every addition with each group's starts and inputs.
`ModuleClauseCensusTests` pins a repeated file, a mixed outcome, reversed refusals, starts
without additions, repeated starts and an addition shared across groups. From the repository
root, with the saved directories present:

```powershell
$a = 'dotnet/fuzz/artifacts'
$h = 'dotnet/fuzz/KatLang.ParserFuzz'
$census = @('--seeds', "P=$a/mcf-seeds-P", '--seeds', "G=$a/mcf-seeds-G", '--seeds', "T=$h/Testcases")
foreach ($arm in 'P', 'G') {
    foreach ($s in 7101..7105) { $census += '--matched', "$arm=$a/corpus-frontend-mcf-$arm-$s" }
    $census += '--repeat', "$arm=$a/corpus-frontend-mcf-$arm-7101r"
}
dotnet run -c Release --project $h -- frontend-clause-census @census
```

On 2026-12-03 it read the 44,233 saved files (43,598 distinct contents) without a failure. It
reproduced every count above that inputs determine: the initial seeds, the per-run counts and
their means, the outcome table, the shape and repeat findings, the overlaps and the kinds of the
31 additions. Executions, features and the length limit come from the libFuzzer logs, which it
does not read. Within each initial seed set and each arm's matched pool, two duplicates account
for the differences between file and content counts. `cf_one` and `pd_explicit` hold
the same 12 bytes, so P has 103 seed files and 102 contents, and G has 122 and 121. G-7103 and
G-7105 retained one identical file, so G's matched starts pooled 17,604 mutation files and
17,603 contents. Within each matched pool, every input that made a selection has distinct bytes.
Every mixed mutation in the matched starts and repeats already lists its refusals in sorted
order. Some inputs that only refused selections reached their diagnostics in a different order.

On 2026-12-07 the same command added the comparison by start and by group, and every earlier
line of its output was unchanged. G's matched starts reached 6, 7, 11, 13 and 11 additions, and
P's starts none. Of G's 31 additions, 18 occurred in one start, 9 in two and 4 in three; two
starts' additions overlapped by 12.4% on average (Jaccard, 10 pairs). G's repeat start `7101r`
reached 7 additions, all of which G's matched starts also reached, so the two G groups share 7
and the other 24 are the matched starts' alone. P's repeat start reached none.

For a new directory of inputs, name the seed set its campaign started from, or pass the
directory alone as a seed set:

```powershell
dotnet run -c Release --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-census --seeds P=dotnet/fuzz/KatLang.ParserFuzz/FrontendTestcases --matched P=path/to/corpus
```

#### Which reconstructed examples belong in the default corpus? (2026-12-05)

**Keep the 136 seeds in `Testcases/` for the default `-Mode frontend` run.** Expanding it by
seven or by all 37 examples did not meet the repeatability rule below. All 37 examples remain
available for deterministic replay through the manifest and `replay-module-clause-examples.ps1`.
The historical deferred-clause campaigns explicitly selected `FrontendTestcases/` (103 files).
All 37 improved discovery with that starting corpus. The recipe below builds that expansion for
an opt-in run.

The subset was fixed before either comparison. The December 3 census and MODA archive recorded
31 G additions and six P outcomes. Adding the 37 known examples to that census made all 31
additions disappear. To measure future discovery, each comparison started fresh campaigns from
B (its baseline), S (B plus seven examples) and A (B plus all 37). W denotes the 37 on their own
and was used only as a census reference.

The subset covers five archived addition kinds, all four refusal codes, refusal depths 0–2,
publications in `d.kat` at each of those depths, both assignments of the two URL codes to depths
0 and 1, and all three generating family leads. Seven G examples are necessary to cover these
20 features, and 52 seven-example sets do. The selection preferred non-URL codes, matched runs
and smaller edits. Each of the six P examples is one edit from an `mc_*` seed, and their six
outcomes were already observed among the historical P mutations.

| Subset example (SHA-256 prefix) | Publications | Refusals in selection order |
|---|---|---|
| `0c63ae3b8ba1` | 0 input | 0 input `LoadFetchFailed`, 1 input `InvalidLoadUrl` |
| `6e612a47074a` | 0 input | 0 input `InvalidLoadUrl`, 1 input `LoadFetchFailed` |
| `aed57336c2a0` | 0 input, 1 input | 2 input `UndeclaredIdentifier` |
| `46e48c4e0449` | 0 d.kat, 0 input | 1 input `UnforwardableParameter` |
| `a82c2041aa74` | 0 input, 1 d.kat | 0 input `LoadFetchFailed` |
| `a839e50588e4` | 0 input, 1 input, 2 d.kat | 0 input `InvalidLoadUrl` |
| `1073010f4ff1` | 0 input | 0 input `UnforwardableParameter` |

Both comparisons used one instrumented publish of `fe6bf06d`, the pinned libFuzzer driver and
the tracked dictionary. Each arm ran with a fresh writable corpus, frontend mode, a 600-second
budget, max length 16,384, timeout 5 seconds and RSS limit 2,048 MiB. The three arms of an engine
seed ran concurrently. The historical comparison ran one triplet at a time. The launcher-default
comparison ran four triplets at a time. All 48 runs finished with libFuzzer exit 0 and zero crash
artifacts. Execution counts are comparable within matched triplets. The different machine loads
also affect throughput across the two comparisons.

**Starting-seed replay.** Columns give B / S / A. Each of the 37 manifest rows was reconstructed
and checked against its full SHA-256, published places and ordered refusals.

| Baseline | Seed files | Distinct contents | Kept a load | Made a selection | Published a body | Distinct mixed outcomes |
|---|---|---|---|---|---|---|
| Launcher default | 136 / 143 / 173 | 136 / 143 / 173 | 2 / 9 / 39 | 1 / 8 / 38 | 1 / 8 / 38 | 0 / 7 / 37 |
| Historical | 103 / 110 / 140 | 102 / 109 / 139 | 20 / 27 / 57 | 12 / 19 / 49 | 10 / 17 / 47 | 0 / 7 / 37 |

**Discovery by retained mutations.** The tracked census counted distinct mixed outcomes outside
the common reference B ∪ W. It excludes retained copies of an arm's own seeds (one in the
launcher-default comparison and three in the historical comparison). The replayed 37 therefore
give every arm the same starting point for counting new outcomes. All entries use B / S / A.

| Engine seed | Launcher executions | Launcher mixed inputs | Launcher new outcomes | Historical executions | Historical mixed inputs | Historical new outcomes |
|---|---|---|---|---|---|---|
| 7101 | 11,819 / 7,601 / 5,606 | 0 / 8 / 16 | 0 / 1 / 1 | 21,732 / 17,991 / 17,135 | 3 / 13 / 19 | 0 / 0 / 4 |
| 7102 | 11,067 / 8,801 / 6,478 | 0 / 3 / 15 | 0 / 0 / 0 | 19,472 / 17,338 / 16,367 | 3 / 10 / 13 | 0 / 0 / 3 |
| 7103 | 11,670 / 9,088 / 6,184 | 0 / 0 / 18 | 0 / 0 / 1 | 21,378 / 18,520 / 17,122 | 3 / 5 / 16 | 0 / 0 / 2 |
| 7104 | 10,923 / 8,789 / 5,760 | 0 / 4 / 9 | 0 / 0 / 0 | 21,609 / 18,905 / 18,891 | 4 / 6 / 23 | 0 / 0 / 0 |
| 7105 | 12,426 / 8,111 / 6,056 | 0 / 0 / 13 | 0 / 0 / 0 | 21,247 / 19,807 / 20,151 | 2 / 5 / 27 | 0 / 0 / 2 |
| 7106 | 11,833 / 7,680 / 6,436 | 0 / 10 / 14 | 0 / 0 / 1 | 23,634 / 24,506 / 17,989 | 1 / 6 / 15 | 0 / 0 / 1 |
| 7107 | 12,756 / 8,358 / 5,696 | 0 / 3 / 13 | 0 / 0 / 0 | 23,939 / 20,866 / 19,661 | 3 / 4 / 20 | 0 / 0 / 2 |
| 7108 | 12,555 / 9,559 / 5,288 | 0 / 4 / 24 | 0 / 0 / 2 | 25,394 / 21,626 / 20,174 | 1 / 4 / 24 | 0 / 0 / 5 |

For the **launcher default**, the census observed 33,381 distinct contents in 33,852 file
occurrences with zero failures. B, S and A produced 0, 1 and 5 pooled additions. All six were
different, and each appeared in just one run. The two expansions found different outcomes even
when they tied on count in 7101. Mean executions were 11,881 / 8,498 / 5,938. S cost 28.5%
of baseline executions and A cost 50.0%. The final mutation length limits were 123 / 481 / 484
bytes despite the same configured maximum. The longer seeds also changed the lengths the engine
attempted during the budget.

For the **historical baseline**, the census observed 68,453 distinct contents in 68,796 file
occurrences with zero failures. B and S added nothing and A found 14 distinct additions in 20
inputs. Eleven appeared in one start each, one in two starts and two in three starts. The mean
pairwise Jaccard overlap of A's addition sets was 6.4%. Mean executions were 22,301 / 19,945 /
18,436. A ran 17.3% fewer executions than B. The mutation length limit stayed at 2,801 in all
three arms.

**Decision rule.** Count wins on distinct additions within each matched start. Drop ties and
require a one-sided exact sign test at p ≤ 0.05. Prefer the smaller expansion when it improves on
B, and adopt A only for a repeatable gain over both B and S. This rule was recorded after the
first two historical triplets had been examined and before any launcher-default run. In the
historical comparison A won seven times against each other arm, with one tie (nominal p = 0.0078).
In the launcher-default comparison S beat B once (p = 0.5), A beat B four times (p = 0.0625),
and A beat S three times (p = 0.125). All remaining starts tied on the respective comparison.
These runs leave the gain for the default workload inconclusive. The measurement covers retained
mixed outcomes at this budget. The 2026-12-07 ablation below compares the six P and 24 G
examples among the remaining 30.

From the repository root, choose the original baseline and reconstruct the 37 examples from the
manifest. Use a new study directory for each comparison. The following commands assume the two
baseline directories contain the seed files from `fe6bf06d`.

```powershell
$ErrorActionPreference = 'Stop'
$a = 'dotnet/fuzz/artifacts/dcs-repeat'
$harness = 'dotnet/fuzz/KatLang.ParserFuzz'
$baseline = "$harness/Testcases" # use "$harness/FrontendTestcases" for the historical comparison
New-Item -ItemType Directory $a | Out-Null
dotnet build $harness
if ($LASTEXITCODE) { throw 'Harness build failed' }
pwsh -NoProfile -File dotnet/fuzz/replay-module-clause-examples.ps1 -OutputDirectory "$a/replay"
if ($LASTEXITCODE) { throw 'Manifest replay failed' }
foreach ($arm in 'B', 'S', 'A', 'W') { New-Item -ItemType Directory "$a/dcs-seeds-$arm" | Out-Null }
foreach ($arm in 'B', 'S', 'A') {
    Get-ChildItem -File "$baseline/*" | Copy-Item -Destination "$a/dcs-seeds-$arm"
}
$subset = '0c63ae3b8ba1', '6e612a47074a', 'aed57336c2a0', '46e48c4e0449', 'a82c2041aa74', 'a839e50588e4', '1073010f4ff1'
foreach ($file in Get-ChildItem -File "$a/replay/examples") {
    $id = $file.Name.Substring(0, 12)
    $arms = @('A', 'W')
    if ($id -in $subset) { $arms += 'S' }
    foreach ($arm in $arms) { Copy-Item -LiteralPath $file.FullName -Destination "$a/dcs-seeds-$arm/mx_$id" }
}
```

In WSL, use one instrumented publish for every arm. The launcher
`scripts/fuzz-parser.ps1` writes it to `dotnet/fuzz/artifacts/publish-linux` after instrumentation.
Run the following from the repository root. The launcher-default comparison ran four matched
triplets per batch, and the historical comparison ran one.

```bash
(
  set -eu
  a="$PWD/dotnet/fuzz/artifacts/dcs-repeat"
  batch=4  # set to 1 for the historical comparison
  arms=(B S A)  # (P6 G24 A) for the 2026-12-07 ablation
  for seed in {7101..7108}; do
    for arm in "${arms[@]}"; do
      for path in "$a/dcs-corpus-$arm-$seed" "$a/dcs-crashes-$arm-$seed" "$a/$arm-$seed.log"; do
        if [[ -e "$path" ]]; then echo "Archive the previous run at $path" >&2; exit 1; fi
      done
    done
  done
  for ((first=7101; first<=7108; first+=batch)); do
    pids=()
    for ((seed=first; seed<first+batch && seed<=7108; seed++)); do
      for ((i=0; i<3; i++)); do
        arm=${arms[$(((seed-7101+i)%3))]}
        KATLANG_FUZZ_MODE=frontend KATLANG_FUZZ_SEED=$seed bash dotnet/fuzz/run-campaign.sh \
          "$PWD/dotnet/fuzz/artifacts/publish-linux" "$a/dcs-seeds-$arm" "$a/dcs-corpus-$arm-$seed" \
          "$a/dcs-crashes-$arm-$seed" "$PWD/dotnet/fuzz/katlang.dict" 600 16384 5 2048 > "$a/$arm-$seed.log" 2>&1 &
        pids+=("$!")
      done
    done
    failed=0
    for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
    (( failed == 0 )) || exit 1
  done
)
```

Count the saved inputs with the tracked census. Its additions by start give each run's new
outcomes and the wins the decision rule counts, and its tables of additions list the runs that
reached each outcome. The libFuzzer logs give the executions and features.

```powershell
$a = 'dotnet/fuzz/artifacts/dcs-repeat'
$census = @('--seeds', "B=$a/dcs-seeds-B", '--seeds', "S=$a/dcs-seeds-S", '--seeds', "A=$a/dcs-seeds-A", '--seeds', "W=$a/dcs-seeds-W")
foreach ($s in 7101..7108) { foreach ($arm in 'B', 'S', 'A') { $census += '--matched', "$arm=$a/dcs-corpus-$arm-$s" } }
dotnet run -c Release --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-census @census
```

**Additions by start (measured 2026-12-07).** Run on the saved directories of both comparisons,
the census's comparison by start gives the new-outcome columns of the discovery table, with 0 for
every start without one, and the wins stated under the decision rule. For every matched start,
pooled count, histogram, Jaccard mean and addition, it agrees with `census_runs.py`, the scratch
script that derived the 2026-12-05 figures from the census's additions tables. Within each
comparison, no addition was reached by two arms. Across the two comparisons, the two A arms
share two additions: `published [0 input]; refused [1 input InvalidLoadUrl, 1 input
InvalidLoadUrl]` (launcher-default 7108; historical 7101, 7102 and 7105) and `published [0 input,
1 input]; refused [0 input InvalidLoadUrl, 2 input InvalidLoadUrl]` (launcher-default 7101;
historical 7103, 7105 and 7108). A third launcher-default addition has the two refusals of a
historical one in the other selection order, so they stay two outcomes. Together the six arms
reached 18 distinct additions. Only the launcher-default comparison reached S's one addition
and three of A's five. One census over both comparisons confirms this. There, the six arms
are separate sets, with W read once. A corpus is labelled by its directory's name, so each
corpus is read through a temporary Windows directory junction named by comparison, arm and engine seed. Each
comparison's figures stay as in its own census:

```powershell
$ErrorActionPreference = 'Stop'
# the saved directories of the launcher-default (L) and historical (H) comparisons
$dirs = @{ L = 'dotnet/fuzz/artifacts/dcs-launcher-review-76289cc0'; H = 'dotnet/fuzz/artifacts' }
$census = @('--seeds', "W=$($dirs.H)/dcs-seeds-W")
$j = [IO.Directory]::CreateTempSubdirectory('katlang-census-')
$links = [Collections.Generic.List[IO.DirectoryInfo]]::new()
try {
    foreach ($arm in 'B', 'S', 'A') {
        foreach ($study in 'L', 'H') {
            $d = $dirs[$study]
            $census += '--seeds', "$study$arm=$d/dcs-seeds-$arm"
            foreach ($s in 7101..7108) {
                $corpus = Join-Path $j.FullName "$study$arm-$s"
                $links.Add((New-Item -ItemType Junction -Path $corpus -Target (Resolve-Path "$d/dcs-corpus-$arm-$s").Path))
                $census += '--matched', "$study$arm=$corpus"
            }
        }
    }
    dotnet run -c Release --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-census @census
    if ($LASTEXITCODE) { throw "Census failed with exit code $LASTEXITCODE" }
} finally {
    foreach ($link in $links) { $link.Delete() }
    $j.Delete()
}
```

#### Which of the 37 examples drive A's gain? (2026-12-07)

**Keep all 37 examples in the historical opt-in recipe.** Across eight matched starts, A
reached four distinct mixed outcomes absent from the seeds and both December 5 studies.
G24 reached two, one shared with A, and P6 reached none. One more outcome appeared only
in the serial baseline. These starts leave the discovery difference between A and G24
unresolved. G24 averaged 3% more executions than A across seven complete wave pairs and
10% more across three serial pairs. The launcher default remains the 136 seeds in `Testcases/`.

The ablation repeated the historical comparison with A beside two partial expansions of its
baseline B (`FrontendTestcases/`, 103 files). P6 adds the six P examples (109 files) and G24 the
24 G examples outside S (127 files). A holds both groups and S's seven (140 files). B, A and W
are byte for byte the historical comparison's sets. The design and the decision rule were fixed
before the first run. Every run used one instrumented publish of `61e70712`, the pinned driver,
the tracked dictionary and the settings above, each with a fresh writable corpus. For engine
seeds 7101 to 7108, the three arms of a seed ran at the same time, one triplet at a time, in the
launch order of the loop above. A serial baseline followed to measure throughput without
competing campaigns. B, P6, G24 and A ran one campaign at a time for engine seeds 7101 to 7103,
in rotating order. The census left out one retained seed copy in G24-7104 and observed
98,314 distinct contents in 101,238 file occurrences with zero failures. The table counts a
mixed outcome once per arm and start. “Outside seeds” excludes every outcome in B ∪ W, as
specified before the study. “First seen” also excludes every outcome retained in either
December 5 study. All columns give P6 / G24 / A.

| Engine seed | Executions | Mixed inputs | Outside seeds | First seen |
|---|---|---|---|---|
| 7101 | 21,881 / 20,263 / 19,259 | 6 / 13 / 14 | 0 / 0 / 2 | 0 / 0 / 1 |
| 7102 | 17,133 / 15,005 / 14,089 | 7 / 9 / 14 | 0 / 0 / 2 | 0 / 0 / 0 |
| 7103 | 17,586 / 15,173 / 14,736 | 5 / 20 / 17 | 0 / 1 / 0 | 0 / 0 / 0 |
| 7104 | 17,583 / 14,910 / 15,347 | 3 / 18 / 15 | 0 / 0 / 1 | 0 / 0 / 0 |
| 7105 | 18,468 / 15,058 / 14,762 | 2 / 20 / 23 | 0 / 2 / 2 | 0 / 1 / 2 |
| 7106 | 18,745 / 13,453 / 13,279 | 4 / 19 / 20 | 0 / 3 / 3 | 0 / 1 / 2 |
| 7107 | 18,961 / 11,630 / 14,029 | 3 / 18 / 30 | 0 / 3 / 4 | 0 / 2 / 1 |
| 7108 | 16,100 / 14,120 / 13,053 | 7 / 20 / 22 | 0 / 2 / 1 | 0 / 1 / 0 |

Outside the seeds, G24 reached 7 distinct outcomes in 12 inputs and A reached 11 in 17.
They shared 3, giving 15 distinct outcomes in the waves, each with two or more refusals.

**Decision rule for outcomes outside the seeds.** The 2026-12-05 rule was applied to each pair
in both directions, without a multiplicity correction. In each start, the arm with more distinct additions wins. Ties are
dropped, and a one-sided exact sign test at p ≤ 0.05 decides. The table adds the 95%
Clopper–Pearson interval for the chance that the first arm wins an untied start. It also gives
the mean difference in additions per start with its 95% t-interval.

| Comparison | More / equal / fewer | One-sided p | Chance of winning an untied start | Difference per start |
|---|---|---|---|---|
| A vs G24 | 4 / 2 / 2 | 0.34 (G24 over A: 0.89) | 0.22 to 0.96 | +0.50 (−0.50 to +1.50) |
| A vs P6 | 7 / 1 / 0 | 0.0078 (reverse: 1) | 0.59 to 1.00 | +1.88 (+0.83 to +2.92) |
| G24 vs P6 | 5 / 3 / 0 | 0.031 (reverse: 1) | 0.48 to 1.00 | +1.38 (+0.29 to +2.46) |

A and G24 each beat P6 under the prespecified rule. G24 alone can therefore produce
discoveries outside the seeds. Only six starts distinguished A from G24 on this measure.
At a true 80% chance of winning an untied start, the rule has 26% power with six untied
starts. The interval for their mean difference allows A half an outcome fewer to one and a
half more per start. This comparison cannot isolate the contribution of S's seven examples
or their interaction with P6. B and S ran in the earlier waves on a different build.

**One wave run stopped early.** G24-7107 stopped after 11,630 executions with libFuzzer exit 70
and a timeout artifact. Its log reports the unit running for −1 seconds and a timeout after
18,446,744,073,709,551,615 seconds, which is −1 read as an unsigned count. libFuzzer times a
unit by the wall clock, and WSL logged a clock change about every 31 seconds, one of them within
a second of the artifact's timestamp. Through the same driver the saved input ran once in 1.4
seconds and five times in 1.4 seconds. The timing and replay evidence point to a clock step.
The prespecified analysis includes the run. The G24 versus P6 result depends on it.
Without start 7107, G24 beats P6 in 4 starts and ties in 3 (p = 0.0625), and A against G24 is
3 / 2 / 2 (p = 0.5).

**Cost.** Campaigns that run at the same time compete for the machine, so the waves compare
throughput only within a wave. There P6 ran 1.24 times A's executions (1.14 to 1.41 by seed) and
G24 1.03 times (0.97 to 1.08, without G24-7107). No other campaign ran beside a serial run.
For P6, G24 and A, complete serial runs reached 1.4 to 2.0 times the executions of the same
arm and seed in the waves. The serial columns give B / P6 / G24 / A regardless of launch order.

| Engine seed (order) | Executions | exec/s | Mixed inputs | Outcomes outside seeds |
|---|---|---|---|---|
| 7101 (B P6 G24 A) | 27,813 / 29,835 / 29,580 / 27,953 | 46 / 49 / 49 / 46 | 3 / 3 / 15 / 16 | 0 / 0 / 1 / 0 |
| 7102 (P6 G24 A B) | 29,792 / 34,700 / 27,520 / 23,976 | 49 / 57 / 45 / 39 | 3 / 1 / 10 / 13 | 0 / 0 / 1 / 1 |
| 7103 (G24 A B P6, P6 partial) | 29,789 / 19,107 / 27,195 / 24,656 | 49 / 35 / 45 / 41 | 4 / 1 / 17 / 16 | 0 / 0 / 3 / 3 |

Against B of the same seed, A ran 0.88 of B's executions (1.01, 0.80 and 0.83; 95% interval
0.61 to 1.15) and G24 0.97 (0.76 to 1.18). By seed, G24 ran 1.10 times A's executions (1.06 to
1.15 across the three starts). For features gained after initialization, the average ratios
to B were 0.90 for A and 0.91 for G24. P6 ran 1.12 times B's executions in its two complete
runs. P6-7103 stopped after about 538 seconds, when the command running the serial
batch reached a two-hour limit. It has no final statistics, so its row shows its last status
line, and the ratios leave it out. With three starts, the paired sign test cannot reach p ≤ 0.05.
Outside the seeds, the serial runs reached 0 / 0 / 5 / 4 distinct outcomes. A's waves had reached
all four of A's, and G24's waves had reached none of G24's five.

**Outcomes first observed in this study.** The joint census read 72 matched and 12 serial
corpora from all three studies (203,812 file occurrences, zero failures). Eleven of this
study's 17 distinct additions were already present in the December 5 corpora. The six remaining
outcomes are below. The numbers before each place or refusal code give the selection depth.
All refusals occurred in the input document, in the order shown. The hash identifies one
retained input for each outcome.

| Published places | Ordered refusals | A wave starts | G24 wave starts | Serial starts | Input SHA-256 prefix |
|---|---|---|---|---|---|
| 0 d.kat, 0 input | 1 InvalidLoadUrl, 1 UnforwardableParameter | 7105 | — | G24 7103 | `16a686f42d17` |
| 0 input | 0 InvalidLoadUrl, 0 InvalidLoadUrl | 7107 | — | — | `2d1621cbeb65` |
| 0 input | 0 InvalidLoadUrl, 1 UndeclaredIdentifier | 7106 | — | — | `257ad911640d` |
| 0 input | 0 LoadFetchFailed, 1 LoadFetchFailed | — | 7105, 7107 | — | `b1d7c7a5b6bf` |
| 0 input | 0 LoadFetchFailed, 1 UndeclaredIdentifier | — | — | G24 7101 | `eaa96cfd1275` |
| 0 input | 1 InvalidLoadUrl, 1 LoadFetchFailed | 7101, 7105, 7106 | 7106, 7107, 7108 | A 7103 | `a30e4bb5f4c5` |

On these outcomes A beat G24 in three starts, tied in three and lost in two (one-sided
p = 0.50, exact 95% interval 0.15 to 0.95 for an A win given an untied start). A and G24
each beat P6 in four starts and tied in four (p = 0.0625 each). None of the three differences
meets the 0.05 threshold. As a sensitivity check on the census key, sorting refusals merges
two of the 17 additions, from A-7106 and G24-7108. Both were already known. The resulting
16 keys all differ from the seed keys, and every wave's counts outside the seeds stay the same.

To repeat the study, build the seed sets with the recipe above, using the historical baseline
`"$harness/FrontendTestcases"`. In the same session, add P6 and G24 (109 and 127 files):

```powershell
$manifest = Import-Csv dotnet/fuzz/manifests/module-clause-mixed.tsv -Delimiter "`t"
foreach ($arm in 'P6', 'G24') {
    New-Item -ItemType Directory "$a/dcs-seeds-$arm" | Out-Null
    Get-ChildItem -File "$baseline/*" | Copy-Item -Destination "$a/dcs-seeds-$arm"
}
foreach ($row in $manifest) {
    $id = $row.sha256.Substring(0, 12)
    if ($row.run.StartsWith('P-')) { $arm = 'P6' }
    elseif ($row.run.StartsWith('G-') -and $id -notin $subset) { $arm = 'G24' }
    else { continue }
    Copy-Item -LiteralPath "$a/replay/examples/$($row.sha256)" -Destination "$a/dcs-seeds-$arm/mx_$id"
}
```

Run the waves with the loop above, with `batch=1` and `arms=(P6 G24 A)`. The study's own driver
went on after a failed run and recorded every exit code, whereas the loop above stops after the
failing triplet. Then run the serial baseline from the repository root. Its twelve runs take
just over two hours:

```bash
(
  set -eu
  a="$PWD/dotnet/fuzz/artifacts/dcs-repeat"
  arms=(B P6 G24 A)
  for seed in {7101..7103}; do
    for arm in "${arms[@]}"; do
      for path in "$a/serial-corpus-$arm-$seed" "$a/serial-crashes-$arm-$seed" "$a/serial-$arm-$seed.log"; do
        if [[ -e "$path" ]]; then echo "Archive the previous run at $path" >&2; exit 1; fi
      done
    done
  done
  for seed in {7101..7103}; do
    for ((i=0; i<4; i++)); do
      arm=${arms[$(((seed-7101+i)%4))]}
      KATLANG_FUZZ_MODE=frontend KATLANG_FUZZ_SEED=$seed bash dotnet/fuzz/run-campaign.sh \
        "$PWD/dotnet/fuzz/artifacts/publish-linux" "$a/dcs-seeds-$arm" "$a/serial-corpus-$arm-$seed" \
        "$a/serial-crashes-$arm-$seed" "$PWD/dotnet/fuzz/katlang.dict" 600 16384 5 2048 > "$a/serial-$arm-$seed.log" 2>&1
    done
  done
)
```

Count both with the census. On the saved study directory, the following command reproduces the
census figures above. The libFuzzer logs give the executions and features.

```powershell
$a = 'dotnet/fuzz/artifacts/dcs-ablation-2026-12-07' # the saved study; use your dcs-repeat for a new one
$census = @()
foreach ($arm in 'B', 'P6', 'G24', 'A', 'W') { $census += '--seeds', "$arm=$a/dcs-seeds-$arm" }
foreach ($s in 7101..7108) { foreach ($arm in 'P6', 'G24', 'A') { $census += '--matched', "$arm=$a/dcs-corpus-$arm-$s" } }
foreach ($s in 7101..7103) { foreach ($arm in 'B', 'P6', 'G24', 'A') { $census += '--repeat', "$arm=$a/serial-corpus-$arm-$s" } }
dotnet run -c Release --project dotnet/fuzz/KatLang.ParserFuzz -- frontend-clause-census @census
```

The design, the decision rule, the logs, the scripts and the census outputs are kept, untracked,
in `artifacts/validation/deferred-clause-ablation-2026-12-07/`. There, `tools/census-joint.ps1`
runs the census over the three studies. In its “Every addition by group and start” table, keep
the rows with a December 7 occurrence and a dash in all six December 5 columns. Each remaining
row is one first-seen outcome and lists every group and start that found it. The seed sets,
the corpora and the publish are in
`dotnet/fuzz/artifacts/dcs-ablation-2026-12-07/`.

## Prerequisites

* A **stable .NET 11 or later SDK** on Windows to build and publish the `net11.0`
  harness, and the **.NET 11 runtime** for framework-dependent replay.
* The **.NET 10 runtime**, which the pinned `SharpFuzz.CommandLine` 2.3.0 instrumenter runs
  on (the package ships `net8.0`/`net9.0`/`net10.0` builds; with the .NET 11 SDK the
  `net10.0` build is selected). Roll-forward is disabled for the tool, so a machine with only
  the .NET 11 runtime fails at the instrumentation step instead of silently running it on
  another runtime.
* A **WSL distro with `clang`** (e.g. Ubuntu). WSL runs the actual libFuzzer campaign.
* `sha256sum` (coreutils) and `curl` in that distro, for the verified driver bootstrap.
* Internet access on first run, to fetch the pinned `libfuzzer-dotnet` driver source and to
  restore the pinned local tools. No global SharpFuzz install is needed.

### SharpFuzz instrumenter (pinned local tool)

The `sharpfuzz` instrumenter is a **repository-local .NET tool**. The repository's
manifest [`.config/dotnet-tools.json`](../../.config/dotnet-tools.json) pins `sharpfuzz.commandline` to
exactly `2.3.0` with `"rollForward": false`, beside the existing `dotnet-stryker` entry.
The launcher runs `dotnet tool restore --tool-manifest <repo>/.config/dotnet-tools.json` and then
`dotnet tool run sharpfuzz <publish>/KatLang.dll`, both from the repository root, so the
same manifest is used whatever directory you start it from. It never installs anything
globally, never looks for `sharpfuzz` on `PATH`, and does not fall back to a global tool if
restore or instrumentation fails: either failure stops the run before libFuzzer starts.
Any SharpFuzz you installed globally earlier is left alone and simply not used.

Restoring is a no-op when the pinned version is already in the NuGet package cache, so
offline runs work once the tools have been restored. To restore and instrument by hand,
from the repository root:

```powershell
dotnet tool restore
dotnet tool run sharpfuzz dotnet\fuzz\artifacts\publish-linux\KatLang.dll
```

`dotnet tool run` finds the manifest by searching upward from the current directory, so
run it inside the repository. Pass the assembly path directly after `sharpfuzz` (no `--`;
the tool would read `--` as the assembly path).

The pin controls which version is restored; it is not an independent verification of the
package contents beyond what NuGet itself checks. To move to a new SharpFuzz release
deliberately:

1. Identify the release and review its changes.
2. Check that it supports the harness's target framework and the installed runtimes.
3. Update the exact `version` of `sharpfuzz.commandline` in `.config/dotnet-tools.json`.
4. Update the `SharpFuzz` `PackageReference` in `KatLang.ParserFuzz.csproj` if the release
   requires it (the library and the CLI are separate packages, kept on the same version).
5. Run `dotnet tool restore`, an instrumentation run (`scripts\fuzz-parser.ps1
   -MaxTotalTime 60`), and the deterministic replay below.
6. Review the manifest and dependency diffs and commit them together.

The launcher itself never checks for or installs newer versions.

### Native driver (pinned libfuzzer-dotnet)

The native fork-server driver is built from ONE reviewed upstream revision, never a branch:

| | |
| --- | --- |
| Upstream | <https://github.com/Metalnem/libfuzzer-dotnet> |
| Commit | `bd39d4e88d715ab460a929943645be2a186cde52` |
| File | `libfuzzer-dotnet.cc` |
| SHA-256 | `90f019e2e9ad3a0b93c7ecc2c5afb2fbfc8b5aab6aac51c7e0d349ec79354f36` |

Both values are pinned in [`libfuzzer-driver.sh`](libfuzzer-driver.sh), the only supported way
to obtain the driver; `run-campaign.sh` calls it, and so should any manual workflow:

```bash
DRIVER=$(bash dotnet/fuzz/libfuzzer-driver.sh)          # optional argument: DRIVER_DIR
```

It prints the verified driver path on stdout and its `[driver]` log on stderr:

* **Verification.** On a cache miss it downloads the file from
  `raw.githubusercontent.com/Metalnem/libfuzzer-dotnet/<commit>/libfuzzer-dotnet.cc` (HTTPS
  only) into a private temporary directory, compares its `sha256sum` with the pinned digest,
  and only then runs `clang -fsanitize=fuzzer`. Download or verification failures and missing
  `sha256sum`/`curl`/`clang` stop before compilation. A compile failure also stops with a nonzero
  exit before publication or execution; the campaign is not started and nothing falls back to `master`.
* **Caching.** A completed build is published by one rename into
  `DRIVER_DIR/libfuzzer-dotnet-<commit prefix>-<digest prefix>/` (default `DRIVER_DIR` is
  `$HOME/katlang-fuzz`) with the verified source, the driver, and a `driver.manifest` recording
  the commit, source digest, build flags, compiler version, and the driver's SHA-256. Every reuse
  re-checks the manifest against the pin, the cached source against the pinned digest, and the
  driver against its recorded digest; any mismatch or missing piece means "rebuild". The
  recorded driver digest detects accidental or unexpected cache changes; it is not a signature
  and does not vouch for the compiler. Changing the pin selects a new cache directory.
* **Legacy cache.** The executable earlier runners built from mutable `master`
  (`DRIVER_DIR/libfuzzer-dotnet`) has no verification metadata and is ignored (logged, never
  run, never deleted); remove it and its `.cc` whenever convenient.
* **Offline.** A valid cache needs no network. Without one the run fails with a message asking
  for one online run; there is no other source.
* **Clearing.** To force a rebuild, delete the `libfuzzer-dotnet-*` directory (and any stale
  `.build.*` directory left by a killed build, which is never used) under `DRIVER_DIR`.

To update the driver deliberately:

1. Choose a full upstream commit SHA (not a branch or tag) and review the
   `libfuzzer-dotnet.cc` diff since the pinned commit.
2. Fetch that exact file (e.g. `git show <commit>:libfuzzer-dotnet.cc` from a clone, or the
   raw URL at the commit), compute `sha256sum`, and cross-check it against a second source
   (the other of those two, or the blob SHA from the GitHub contents API).
3. Update `LIBFUZZER_DOTNET_COMMIT` and `LIBFUZZER_DOTNET_SHA256` in `libfuzzer-driver.sh` and
   the table above together.
4. Run `bash dotnet/fuzz/tests/libfuzzer-driver.tests.sh` (offline) and a short campaign
   (`scriptsuzz-parser.ps1 -MaxTotalTime 60`); the log must show the new commit, "source
   sha256 verified", and a fresh build in a new cache directory.
5. Review and commit the pin, digest, and documentation in one change.

The bootstrap never looks for newer upstream revisions.

### Why WSL?

libFuzzer needs the native `libfuzzer-dotnet` driver, which is built with
`clang -fsanitize=fuzzer`. This machine has no native Windows clang, but its WSL Ubuntu
already has clang. To avoid needing .NET inside WSL, the harness is **cross-published
self-contained for `linux-x64`** on the Windows side (it bundles the .NET 11 runtime),
so WSL only builds the tiny C driver and runs the campaign.

## Running a campaign

From the repo root (Windows PowerShell 5.1):

```powershell
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1
```

Defaults match the standard bounded campaign: `-MaxTotalTime 600` (10 min),
`-MaxLen 16384` (16 KiB), `-Timeout 5` (per input), `-RssLimitMb 2048` (~2 GiB).
Useful switches: `-FreshCorpus` (clear the writable corpus first), `-SkipBuild` (reuse
an existing publish + instrumentation; it neither restores nor runs SharpFuzz),
`-Distro <name>` (pin a WSL distro).

The script:

1. Restores the pinned local tools from `.config/dotnet-tools.json`, then `dotnet publish` the
   harness self-contained for `linux-x64` into `dotnet/fuzz/artifacts/publish-linux`.
2. Instruments `KatLang.dll` with the pinned local tool (`dotnet tool run sharpfuzz`).
3. Runs `dotnet/fuzz/run-campaign.sh` in WSL, which obtains the pinned, digest-verified
   `libfuzzer-dotnet` driver (see "Native driver" above) and launches libFuzzer with the seed
   corpus + dictionary.

New coverage-increasing inputs land in `dotnet/fuzz/artifacts/corpus` (the writable corpus);
the tracked `Testcases/` seeds are read-only. Crash/timeout artifacts are written to
`dotnet/fuzz/artifacts/crashes/`. Everything under `dotnet/fuzz/artifacts/` is gitignored.

### Manual / Linux-native equivalent

If you already have a Linux box with a stable .NET 11 or later SDK, the .NET 10 runtime, and clang,
publish + instrument there (from the repository root) and run the driver directly:

```bash
dotnet tool restore
dotnet publish dotnet/fuzz/KatLang.ParserFuzz -c Release -r linux-x64 --self-contained -o out
dotnet tool run sharpfuzz out/KatLang.dll
# the pinned, digest-verified driver (built once, then reused from the cache):
DRIVER=$(bash dotnet/fuzz/libfuzzer-driver.sh)
"$DRIVER" --target_path=out/KatLang.ParserFuzz \
  -max_len=16384 -timeout=5 -rss_limit_mb=2048 -max_total_time=600 \
  -dict=dotnet/fuzz/katlang.dict -artifact_prefix=crashes/ -print_final_stats=1 \
  corpus dotnet/fuzz/KatLang.ParserFuzz/Testcases
```

## Reproducing a finding (no fuzzing loop)

The harness has a deterministic **replay mode**: pass one or more files/directories and
it parses each once with the invariants enabled and no fuzzing engine. This is the
triage reproducer and a cross-platform smoke test that works with the plain .NET SDK on Windows:

```powershell
# replay the whole seed corpus (expect: "0 failure(s)")
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- dotnet\fuzz\KatLang.ParserFuzz\Testcases

# replay recorded crash artifacts
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- dotnet\fuzz\artifacts\crashes
```

**Instrumented versus ordinary replay:** The `dotnet run` commands above use an
ordinary, uninstrumented harness. After the SharpFuzz step, `dotnet/fuzz/artifacts/publish-linux`
and the manual `out/` publication contain an instrumented `KatLang.dll`. Passing replay
file or directory arguments directly to an instrumented apphost enters `Replay.Run`,
bypassing SharpFuzz's coverage-memory initialization, and may terminate the process
with an access violation. To replay an input with an instrumented publication, pass
the input file to the native `libfuzzer-dotnet` driver with `--target_path` pointing to
that apphost; this uses `Fuzzer.LibFuzzer.Run` to initialize coverage tracking.

Minimize a crashing input with libFuzzer before triaging:

```bash
DRIVER=$(bash dotnet/fuzz/libfuzzer-driver.sh)
"$DRIVER" --target_path=out/KatLang.ParserFuzz -minimize_crash=1 \
  -exact_artifact_path=min -runs=100000 crashes/crash-<hash>
```

## Seed corpus & dictionary

`Testcases/` holds many tiny inputs — both valid and intentionally invalid — spanning
every grammar area: numbers (decimals, exponents, digit separators, malformed forms),
strings (incl. unterminated and Unicode), identifiers, operators and precedence,
parentheses/braces/exact-list brackets and their empty/nested forms, comma vs bare same-line
adjacency (the latter now a targeted parse error, SYN-07A — kept as recovery input),
newline/CRLF/lone-CR boundaries, comments, property/`public` definitions,
ordinary and conditional clause definitions, calls/brace-calls, dot-calls and
leading-dot continuation, `open` declarations, `[...]` postfix selection (and the retired `:` form, kept as recovery input), `~` grace, prefix `*name` collect markers, postfix `expr*` spreading,
deconstruction and movable-collecting patterns, and malformed delimiter/semicolon/unexpected-
character mixtures. Keep new seeds small and reviewable; do not commit generated corpora
(they belong in `dotnet/fuzz/artifacts/corpus`).

`katlang.dict` lists KatLang keywords, operator spellings, paired delimiters, and a few
common definition/call/open shapes so the mutator can reach deeper grammar states. It also names
every in-memory module the frontend target serves, so a mutated input can load one (Deferred
branches above); `Testcases/clause_load_branch` is a load-bearing clause family for the same reason.

## Depth-limit probing (`DepthProbe.cs`)

A process-isolated depth probe characterizes the parser's recursion boundaries per
grammar family (parentheses, lists, braces, mixed delimiters, calls, prefix `-`/`not`,
right-associative `^`, clause-head patterns, and malformed/unclosed variants). Because a
deep parse can trigger an uncatchable `StackOverflowException`, the dangerous parse runs
in a **child** process; a **parent** coordinator uses exponential + binary search to find
each family's boundary and records results under `dotnet/fuzz/artifacts/depth-probe/`. Running
each family in `parser`-only vs `parser+invariants` mode isolates a genuine parser
overflow from an AST-walker overflow.

```powershell
# characterize on Windows (writes depth-probe-windows.json + a table)
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- probe --out dotnet\fuzz\artifacts\depth-probe\depth-probe-windows.json --platform windows
# a single isolated parse (child mode): FAMILY DEPTH MODE MAXBYTES
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- probe-child paren 5000 invariants 4000000
```

Cross-platform (Linux) probing runs the self-contained publish under WSL (see
`scripts/fuzz-parser.ps1` for the publish step, then invoke the apphost's `probe`
subcommand). The parser now bounds recursion via `Parser.MaxNestingDepth`, so every
family is `success-through` (a structured "nesting is too deep" diagnostic, never a
crash) on both platforms.

The **near-boundary** campaign fuzzes around the recursion limit with generated
(untracked) seeds at depths near `Parser.MaxNestingDepth` plus a larger `-max_len`
(e.g. 64 KiB); the nesting diagnostic is an ordinary result, not a crash. Seeds live in
`dotnet/fuzz/artifacts/nearboundary-seeds/` and are not tracked.

## Source and module input-size probing (`SourceModuleProbe.cs`)

The Phase-6 measurement backbone for the source/module input-size policy
(`SourceProcessingLimits`). It measures how source text and module graphs become tokens,
AST nodes, diagnostics, and downloader work BEFORE the evaluator runs. Counts (UTF-16
source length, tokens, nodes, diagnostics, module count, aggregate source, import depth)
are deterministic and architecture-independent; elapsed time, GC allocation, and peak
working set are recorded for **calibration only** and are never proposed as public limit
units. No network access — the module probe uses a generative in-memory downloader keyed
by URL.

```powershell
# deterministic source shapes: per-stage counts + amplification ratios (tok/src, node/src,
# post/raw, diag/src) for long/flat, wide, deep, many-declaration, and diagnostic-heavy sources
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -c Release -- source-probe --out dotnet\fuzz\artifacts\perf\source.json
# one big source in an isolated child (peak working set for calibration): SHAPE N
# (N must keep the source within the 2 MiB ceiling: many_funcs 96332 is 2,097,089 code units,
# while 130000 is 2,897,785 and measures only the length rejection.) Attribution only: the child
# also keeps a separate raw parse alive — use the fe-mem probe below for faithful peak memory.
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -c Release -- source-probe-child many_funcs 96332
# module-graph scenarios via a fake downloader: chain, wide, diamond, repeat, cycle,
# many-tiny, one-large, aggregate, failed; with default ceilings active
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -c Release -- module-probe
# isolated deep-chain no-crash/resource-error validation under production ceilings
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -c Release -- module-depth-search --max 5000
```

The full deterministic table records source length, tokens, raw/frontend nodes, diagnostics,
and timing/allocation calibration across 104 rows. In this run the observed ratios reached
1.05 tokens, 1.568 nodes, and 1.02 diagnostics per code unit; these are MEASURED samples,
not universal proof bounds. `frontendNodes = parserNodes` across the included shapes after the
sibling-map cloning and declaration duplicate-scan fixes. The formerly quadratic per-construct
paths were subsequently bounded too: linear wide-deconstruction elaboration, and then the
conditional clause-family duplicate check (`many_clauses`: hashed match-equivalence lookup
replacing the all-pairs scan; since SEC-03 ordered canonical keys and binder maps, independent of
hash collisions: O(S log(N + 1) + T log(B + 1)) for N clauses, S key units, T binder-name units and
at most B names/head) plus the evaluate-all deconstruction bind (`eval_all_deconstruct`:
one shared run-scoped bind per group). The import loader overflowed the host stack at ~562 transitive levels on the
measured Windows configuration — calibration for the 2 MiB per-source, 64 import-depth, 8 MiB
aggregate, and 256 module-count ceilings, not a cross-platform stack measurement. With those
ceilings active the module probe shows each limit firing structurally and
`module-depth-search` reports "completed through max" (the stack-overflow crash is gone).
Aggregate and module-count totals cover accepted sources; failed downloads and policy-rejected
fetches remain uncharged and may be attempted again, so the probe reports downloader work
separately from accepted-source accounting.
The resource-error boundaries themselves are reproduced deterministically by
`SourceProcessingLimitsTests`, not by byte-fuzz seeds: they require inputs (multi-MiB
source, a fake module graph) outside the byte-fuzz input space, so no new libFuzzer mode
was added.

## Comparing two builds

Use [compare-builds.ps1](../../scripts/compare-builds.ps1) when a task asks to compare programs
before and after a change. It replaces `fe-mem-diff` so one command can use both the test project's
corpus readers and the fuzz harness's fingerprints. It adds no validation level or CI job.
The fast tier runs only the small fixtures in `BuildComparisonTests` for this tool.

From the repository root, compare commit `7e54444b` with the current working tree, including local edits.

```powershell
pwsh -NoProfile -File ./scripts/compare-builds.ps1 -Before 7e54444b
```

Supply `-After 7e54444b` with `-Before 91d3ad3e` to compare those two commits instead. Each specified
revision is exported with `git archive` to a fresh temporary directory outside the checkout.
The script builds the same [reader](../tools/BuildComparison/) into each revision's Release test
assembly with a separate entry point. It runs no tests. If an internal member compiled against by
the reader is missing or incompatible in either revision, that revision's build fails and the
command exits `2` (`not comparable`, see `build-before.log` / `build-after.log`). A change to the
set or types of numeric `EvaluationBudget` counters also fails the schema check with exit `2`.
Changes to reflected `EvalError`/`ErrorContext` properties or revision-local fuzz fingerprint
formats appear as field differences (`1 different`); check those helpers when investigating a tree
or payload difference.

The **after** build writes a single plan for both runs. It reads the language specification,
semantic explorer, generated cases (all members with their identity prelude), consulted-level
re-entry family, tutorial, the three source seed directories (`Testcases`, `FrontendTestcases`,
`EvaluatorTestcases`) and distinct C# string literals under `dotnet/tests` via Roslyn. Pass
`-Folders path/to/corpus` for additional input (a string array in PowerShell). Every file under
each directory is read as UTF-8, including extensionless seeds. Use dedicated input directories
outside the output directory. Newlines are preserved.

`-Forms plain,module,wrapped` selects all forms by default. To select a subset, pass a comma-separated
list such as `-Forms module,wrapped`.

* `plain` uses the original source without a downloader. It records synchronous and asynchronous
  counted evaluation and both public entries.
* `module` tries empty, value and function modules for possible directives (a `load` identifier
  or an `open` keyword and a string, including malformed programs).
* `wrapped` runs each source as the body of a selected clause opening the value module. An
  existing leading open list receives that URL as its first target.

Loading is async-only. Both loading forms serve the planned text for every admitted URL in memory.
They run counted async evaluation, the forced async twin on the same parsed root and a fresh public
async entry. Parse errors retain their diagnostics, fingerprints and public results. They block
counted evaluation. The runs use seed 7 and a uniform 50,000-step limit to bound runaway inputs.
Reaching the limit produces a comparable evaluation error. Dedicated 64 MiB worker stacks, disabled
tiering and `DOTNET_GCgen0size=0x10000000` are set by the tool.

The command prints its fresh directory under `artifacts/validation/`. Keep its contents local as
they include source data. `revisions.txt` records both sides, `plan.txt` records the input counts
and uniform step-limit reason, `jobs.jsonl` lists each ID, base64 UTF-16 source, module text and
limit, and `omissions.jsonl` lists duplicate literals and module exclusions with `{ id, reason }`.
`before.jsonl` and `after.jsonl` have a counter schema line, one JSON record per job and a
completion line.
Each record includes the job hash, tree, requirements and editor fingerprints, provisional
elaboration counts, diagnostics and per-route fetches, typed value and emitted count or error
fields. Counted routes also expose individual budget counters.

* **0 identical** means all fields agree for the complete plan.
* **1 different** means `differences.jsonl` lists every changed field by job ID with both values.
* **2 not comparable** covers build or worker failure, exceptions and mismatched or incomplete
  input coverage. A timeout or interruption that prevents the command from finishing also leaves
  no valid comparison. Disregard partial files.

## Front-end memory probe (`FrontEndMemoryProbe.cs`, SEC-S1)

Faithful process-memory measurement of the front end, kept apart from attribution. The parent
launches ONE isolated child per (shape, size, route), serially, under `DOTNET_GCHeapHardLimit`
(default 2 GiB), a Windows job-object commit limit (default 3 GiB; elsewhere the parent polls
private bytes and kills over the envelope) and a wall-clock timeout; a timeout, cap hit, or OOM is
reported as an incomplete measurement and makes the parent exit nonzero, even without an envelope.
Empty campaigns and supposedly valid shapes with diagnostics also fail. The child waits for the parent's handshake
before generating anything, warms the SAME route on a 1 KiB instance of the same shape, generates
the source before its baseline, then runs exactly one public operation.

```powershell
dotnet build dotnet\fuzz\KatLang.ParserFuzz -c Release
$probe = "dotnet\fuzz\KatLang.ParserFuzz\bin\Release\net11.0\KatLang.ParserFuzz.exe"
# A — faithful: one public call per child (routes: lex, parse, parse-async, parse-async-dl, run, run-async)
& $probe fe-mem --sizes 16k,64k,256k --routes parse --repeat 3 --out dotnet\fuzz\artifacts\perf\fe-mem.txt
& $probe fe-mem --shapes dense_props,dense_funcs,wide_decon --sizes 2m --routes parse --repeat 3 --timeout-ms 600000
# opt-in regression envelope: fails on any child above it and on any incomplete measurement
# (caps/envelopes use MiB despite the historical -mb spelling; on 2026-11-16 the front end measures
# ~1,132 MiB here and passes, 5d756643 ~1,262 MiB fails; SEC-S1 measured ~443 MiB on 2026-10-23 —
# recalibrate on another host/runtime)
& $probe fe-mem --shapes dense_props --sizes 2m --routes parse --max-peak-commit-mb 1200 --timeout-ms 600000
# heap-hard-limit check, less sensitive to collector scheduling: an OOM under the limit is incomplete
# and fails the run (2026-11-16: completes at 576 MiB, not 544; 5d756643 needed 704 MiB)
& $probe fe-mem --shapes dense_props --sizes 2m --routes parse --heap-limit-mb 640 --timeout-ms 600000
# B — attribution (explicit retention, NOT production peaks): per-stage retained bytes, distinct
# objects, token kinds, per-pass allocation (admission separately), sampled allocation-by-type.
# From 04225cf7 until 2026-11-17 the census threw ArgumentNullException (it ran detection and
# resolution without an admitted operation); FrontEndMemoryProbeCensusProcessTests now runs every
# shape's census at 4 KiB in a child process of the ordinary .NET suite
& $probe fe-mem --mode census --shapes dense_props,wide_decon --sizes 64k
# live set during the operation (forced full GCs every 5 ms: perturbs time on purpose)
& $probe fe-mem --sizes 256k --env FE_MEM_LIVE_SAMPLE_MS=5
# cancellation latency (2.06): cancel the source-processing token N ms after Parser.Parse starts;
# open_chain sizes 159700 and 405700 are exactly 2,000 and 5,000 links
& $probe fe-mem --shapes open_chain --sizes 159700,405700 --routes parse-cancel-500,parse-cancel-3000 --repeat 3 --timeout-ms 1200000
# which pass a latency row hit: the synchronous passes timed one by one (trees retained, so slower than Parse)
& $probe fe-mem --shapes dense_props --sizes 2m --routes parse-stages --timeout-ms 600000
# the longest interval between consecutive elaboration-pass cancellation checkpoints, by checkpoint kind and pass
& $probe fe-mem --shapes open_chain --sizes 159700 --routes parse-gaps --timeout-ms 1200000
```

`open_chain` is `ExposureOpenChainComplexityTests.NestedOwnerChain(N, last: "p")` — N links
`P1`…`PN` inside `O(p)`, each opening the next and reading its public member, the last reading `p`,
read by `R` through `open P1` — whose exposure settlement makes N(N + 3) frames (EXPOSURE-OPEN-1 /
OOS-22). A shape's unit is one link, so a size is a character count: the generator stops at the last
link that leaves the shape's suffix reserve (160 here, 64 for the other shapes), and the two sizes above
give 2,000 and 5,000 links. `parse-cancel-N` reports `cancelled latencyMs=…` (from the token's
cancellation to the escaping `OperationCanceledException`) or `completed-before-cancel` with the
diagnostic count, since a shape the static-query ledger refuses at 2 MiB (`wide_decon`,
`implicit_lift`, `ancestor_blocks`) completes with that one diagnostic. `parse-stages` composes the
passes as `FrontEndPipeline.FinalizeElaboration` does and reports each one's time, or
`outcome=static-query-refusal` where the ledger stops it. `parse-gaps` runs the observed test entry
(`Parser.ParseObserved`) with a live token and reports, per checkpoint kind, the count and the longest
interval that followed one (`kind=count/ms#ordinal`); an interval is an upper bound on the latency
there, because it also spans the phase-boundary and static-query token checks the hook does not see.
The pass boundaries the observer reports (`FrontEndPassStage`: `admit`, `detect`, `resolve`, `collisions`,
`open-providers`, `outputs`, `exposure`) name the pass each interval fell into. The former fields keep their
order and meaning; appended before `diags=` are `maxGapPass=PASS` for the longest interval, `KIND.pass=PASS`
for each kind's longest one (`A>B` when the interval crossed from pass A into pass B), and per pass
`pass.NAME=RUNSx/TOTALms/CHECKPOINTScp/maxMAXms@FROM` — the pass's longest stretch without a checkpoint,
split at its own boundaries, where `FROM` is `begin` or the `KIND#ordinal` that started it. Time outside every
pass (parsing, the gates between passes) belongs to none, and a pass that throws is closed by the next event.
The pass names a gap directly, so attributing it no longer needs cross-checking `parse-cancel-after-…` runs.

Reported per child: UTF-16 length, UTF-8 bytes and SHA-256, diagnostics, operation-attributed allocation
(`GC.GetTotalAllocatedBytes(precise)` delta — process-wide, so valid across async transitions;
the only other thread is an allocation-free sampler), sampled managed-heap peak, peak process
commit (the job object's `PeakProcessMemoryUsed`) and peak working set, managed heap retained
with the result alive and after release (separate forced collections after the peak
measurement), gen-2 count, and time. `parse-async-dl` loads the shape as a module through an
in-memory downloader that yields first, so acquisition genuinely suspends; the downloader-less
async routes complete synchronously in the recorded runs (`syncCompleted=True`). The differential
runs in its own supervised child (512 MiB managed heap, 1 GiB process commit, 10 minute timeout),
includes metadata in output blocks, and compares tagged calculation values rather than display text.
The census follows references stored inline in struct fields and collection entries, counts physical
objects once, and reports array capacity separately; its reflection boxes are not graph objects.
Every measured route's result was reclaimable
after release.

Measured October 23 2026 (Windows 11 x64, .NET 11.0.0-rc.2.26504.105, workstation GC, Release,
16 logical processors / 32 GiB host; medians of three; baseline `211452a1`, candidate SEC-S1).
Counters ending in `Kb` are KiB (bytes / 1024); the table converts them to GiB and MiB.
Peak commit includes startup, warmup, source generation and post-operation collections; retained
memory is a separate forced-GC experiment. Each route receives three small-input warmups; further
JIT/tiering in the measured call remains included. These are not a fully warmed steady-state or
cold-route claim. Peak commit MiB,
`Parser.Parse`:

| shape (about 2 Mi UTF-16 units) | allocated GiB | retained MiB | peak commit MiB | time s |
| --- | --- | --- | --- | --- |
| dense_props (2,097,075) | 1.94 → 1.77 | 64 → 64 | 653 → 443 (−32%) | 5.2 → 4.4 |
| dense_funcs (2,097,089) | 2.23 → 2.06 | 80 → 80 | 539 → 417 (−23%) | 6.0 → 5.7 |
| wide_decon (2,097,114) | 6.83 → 6.12 | 236 → 236 | 1,866 → 1,133 (−39%) | 18.6 → 15.7 |
| implicit_lift (2,097,089) | 2.52 → 1.98 | 88 → 88 | 958 → 597 (−38%) | 7.9 → 6.6 |
| ancestor_blocks (2,097,078) | 3.67 → 3.27 | 149 → 149 | 971 → 698 (−28%) | 9.8 → 9.3 |

The sources above are ASCII, so encoded UTF-8 bytes equal code units. At about 256 Ki units the
live set sampled during the operation fell from 47.6 → 28.5 MiB (dense_props),
177.4 → 74.1 MiB (wide_decon), 95.5 → 41.1 MiB (implicit_lift) and 77.0 → 47.4 MiB (ancestor_blocks); the
low-token controls (whitespace, comments, long literals) and malformed `diag_tokens` are unchanged
(they never reach elaboration). Small timing samples vary: `wide_params` at 16 Ki units took
20.6 → 23.2 ms (+13%) despite unchanged allocation; a universal 5% timing nonregression was not
established. The larger representative inputs improved, and the measured routes show the same
memory reduction (`run`, `run-async`, `parse-async`, and the suspending module route). The measured
geometric series (16 Ki → 2 Mi UTF-16 units) does not establish universal linear complexity.

The table above is historical (2026-10-23). The static-structure resolver (`04225cf7`, 2026-10-30)
raised `dense_props` from 452 to 1,222 MiB and `dense_funcs` from 405 to 1,114 MiB, and made a
ceiling-size `wide_decon` a static entry-bound refusal; the bisect and attribution are in
`docs/design/static-structure-resolver-2026-10.md` § 3. Re-measured
November 16 2026 (same host, .NET 11.0.0, medians of three; `5d756643` → the same day's trims of that
resolver's dead and empty per-body state; live peak with `--env FE_MEM_LIVE_SAMPLE_MS=50`, one run;
minimum heap is the smallest `--heap-limit-mb` step of 32 MiB that completes), `Parser.Parse`:

| shape (about 2 Mi UTF-16 units) | allocated GiB | retained MiB | peak commit MiB | live peak MiB | minimum heap MiB | time s |
| --- | --- | --- | --- | --- | --- | --- |
| dense_props | 2.57 → 2.50 | 151 → 140 | 1,262 → 1,132 | 655 → 545 | 704 → 576 | 6.0 → 5.5 |
| dense_funcs | 2.37 → 2.34 | 150 → 144 | 1,059 → 1,091 | 490 → 458 | 544 → 512 | 6.1 → 5.2 |
| dense_exprs | 2.40 → 2.37 | 106 → 100 | 905 → 913 | — | — | 5.1 → 5.2 |
| wide_decon | refused | — | 1,058 → 1,032 (refusal) | — | — | — |

The `dense_funcs` peak commit rose with two gen-2 collections fewer (10 → 8) while its live peak fell:
default-GC peaks follow collector scheduling, so the heap-limit check above is the steadier gate.

Re-measured November 17 2026 (same host, .NET 11.0.0, medians of three; `77ac0578` → the same day's
trims of empty per-body opens and properties lists, empty input-graph edge lists and a discarded
entry table; design doc § 3), `Parser.Parse`:

| shape (about 2 Mi UTF-16 units) | allocated GiB | retained MiB | peak commit MiB | minimum heap MiB | time s |
| --- | --- | --- | --- | --- | --- |
| dense_props | 2.49 → 2.46 | 139.6 → 131.3 | 1,130 → 1,117 | 576 → 576 | 6.2 → 6.0 |
| dense_funcs | 2.33 → 2.31 | 143.9 → 138.0 | 1,086 → 1,082 | 512 → 512 | 5.6 → 5.6 |
`SEC-S1` itself (`25cf9962`) still peaks at 456–460 MiB for `dense_props` on .NET 11.0.0.

The historical "600-900 MB" figure in `SourceProcessingLimits` was introduced alongside
`source-probe-child` in `4c5bb6b5`; the original measurement invocation is unavailable, so its
precise provenance remains unverified. That child keeps a separate raw parse alive; on the identical 2,097,089-unit source it reports
~604 MiB peak working set and 2.61 GiB process allocation where the faithful probe measures
~561 MiB and 2.23 GiB (about 8% and 17% inflation respectively). Its exact original inputs were not recorded.

## Operational-metamorphic fuzzing

`KATLANG_FUZZ_MODE=metamorphic` (source: `KatLang.ParserFuzz/Metamorphic/`).

### What it is, and how it differs from evaluator fuzzing

The raw, frontend, and evaluator targets take one arbitrary byte string, treat it as KatLang
source, and assert *properties of a single run* (no crash, well-formed spans, plain/counted
agreement). They can only find defects that make one program misbehave visibly on its own.

The metamorphic target asks a different question: **do two programs that must mean the same
thing also behave the same way, and cost the same?** That catches a class the single-run
targets structurally cannot — a form that computes the right answer while charging the wrong
amount of work, or that crosses a resource boundary its equivalent form does not. (The
duplicate dotted-receiver materialization recorded in the git history of `SEMANTIC-ALIGNMENT.md`
is exactly that shape: correct values, doubled item accounting.)

Consequently the fuzz input is **not a program**. A metamorphic testcase is

```
a trusted template  +  mutation parameters  +  execution policy  +  a declared relation
```

and the bytes only choose the parameters. Equivalence is guaranteed by how the template
*constructs* the pair, never by rewriting an arbitrary mutated program — a textual rewriting
of unknown source would make every mismatch ambiguous between "the language is wrong" and
"the rewriting was not meaning-preserving".

### Registered families

Every family is one entry in `MetamorphicFamilyRegistry`, declaring its stable id, payload
dimensions, supported limit modes, precondition validator, template builder, relations, Lean
representability, and fingerprint features. Nothing dispatches on source text.

| Family id | Group | Left / right |
|---|---|---|
| `dotted-collection-call` | dotted-builtin | `count(range(1, N))` / `range(1, N).count` |
| `dotted-collection-builtin` | dotted-builtin | `F(R, suffix…)` / `R.F(suffix…)` |
| `user-extension-call` | dotted-user | `MmF(R, suffix…)` / `R.MmF(suffix…)` |
| `dotted-chain` | dotted-chain | nested ordinary calls / the equivalent dotted chain |
| `builtin-callback-wrapper` | callback-wrapper | `Rows.map(count)` / `Rows.map(MmWrap)` |
| `optimizer-generic-parity` | optimizer | one source with optimizations **on** / the same source with them **off** |
| `cached-property-reuse` | cache | a reused zero-argument property / the independently rebuilt form |
| `entry-point-parity` | entry-point | one source through **two runtime entry points** |
| `budget-law` | budget | resource-budget laws: boundary sweeps, neutrality, failed reservations, isolation |

The first five compare two *programs*. Phase 3's four compare two *executions*: same program (or two trusted
equivalent programs) under a different optimizer policy, a different entry point, or a different budget. That
is why Phase 3 added a per-side **execution profile** rather than more templates.

**Phase 1 family.** `count(range(1, N))` against `range(1, N).count`. KatLang's `range` is
**inclusive** and counts downward when `start > stop`, so it always yields at least one element:
there is no empty range, `range(1, 1)` is the smallest form, and `range(1, 0)` descends to two
items.

**Group A — dotted collection builtins.** Seventeen builtins whose first fixed parameter is the
receiver (the sixteen `BuiltinRegistry` collection builtins plus `atoms`), crossed with twelve
receiver value shapes covering atoms, strings, sequences, exact lists, the empty sequence, the
empty list, singletons, nested lists, lists of sequences, and sequences of lists. The suffix
dimension covers every suffix kind the table declares:

* **none** — `count`, `sum`, `first`, `last`, `min`, `max`, `avg`, `order`, `orderDesc`,
  `distinct`, `atoms`, written as `F(R)` / `R.F`;
* **whole-number boundary variants** — `take`/`skip` at `0`, `1`, `count-1`, `count`, `count+1`,
  and a negative, each derived from the *receiver's own* item count;
* **value arguments** — `contains` against an atom, a string, an exact list, and the empty
  sequence;
* **callback arguments** — `map`/`filter` with two user callbacks and a builtin-as-callback;
* **reducer plus initial value** — `reduce` with a user reducer at two initial accumulators, and
  with the two-argument `contains` builtin over a list accumulator.

Deliberately **excluded**: `if`/`while`/`repeat` (control flow, not receiver-first) and `range`.
`range` parses and evaluates fine in dotted form — `1.range(5)` is `[1, 2, 3, 4, 5]` — but its
first parameter is a scalar range *bound* rather than a collection, so a `receiver.range(…)` pair
would not be an instance of the Group A receiver contract. It is a different shape, not an
unparsable one.

**Group B — user-defined extension calls.** Eighteen reviewed algorithm bodies (return the
receiver, inspect its count, index into it, wrap it in a list, spread it, call a collection
builtin, emit multiple outputs, return an exact list, return a sequence, chain dotted calls, …)
with zero, one, or two suffix parameters. The receiver is a property bound to a compact
collection construction, so evaluating it twice would be visible as doubled materialization.

**Group C — bounded dotted chains.** Twelve fixed link lists of two or three links. Both members
are generated from the **same ordered link list** — the dotted form appends `.F(suffix)` per
link, the ordinary form wraps `F(inner, suffix)` per link — so the ordinary equivalent is never
recovered by reparsing or rewriting dotted source.

**Group D — builtin callback versus user wrapper.** Consumers `map`, `filter`, and `reduce`
against direct builtin callbacks and equivalent user wrappers, over nine input shapes chosen to
put non-scalar values (nested lists, sequence rows, strings, empty rows) first, because those are
what expose accidental rematerialization.

### Phase 3: comparing two EXECUTIONS of one program

Phase 1 and Phase 2 vary the program and hold the execution fixed. Phase 3 does the opposite. A case
therefore carries a per-side **execution profile** — entry point, limits, optimizer policy — plus a
**run plan** (what, if anything, is interposed between the two observations), an **execution order**,
and an **evidence gate**. Every one of those defaults to the Phase 1/2 value, so a Phase 1 or Phase 2
case is exactly the case it always was: both sides observed through `Evaluator.RunCountedObserved`
under one shared limits instance and one shared optimizer policy, run sequentially, left first, with
no evidence requirement (pinned by
`MetamorphicPhase3FamilyTests.EveryLegacyParameterPoint_KeepsItsExactPrePhase3ExecutionShape`).

#### Group A — optimized versus generic

One trusted source run twice: optimizations **on** as the left member, **off** as the right. Direction
is fixed and recorded (`direction=optimized-left`), and since Q-09b both members must charge exactly the
same work (`ExactObservedWorkEqual`, § Declared relations); what the payload varies instead is the
**execution order**, because a relation that only holds when a policy runs on a clean process is a
state leak rather than an optimization.

**Optimizer-hit proof.** A case is *not* classified as optimizer-versus-generic unless the optimized
run is measured to have taken the intended path. The evidence comes from the runtime's own
`LoopOptimizationDiagnostics` and `SequencePipelineDiagnostics`, attached through two optional
parameters on the internal `Evaluator.RunCountedObserved` — the same channel the internal
`Evaluator.Run` overloads already expose. They are write-only counters incremented through a
null-conditional call, so supplying one cannot change optimizer eligibility, evaluation order, or any
result (pinned by `ObservedExecution_DoesNotChangeSemanticsOrCounters`). No public API changed.

Replay records these optimizer diagnostics for the 32 Group A sources:

| Path | Meaning |
|---|---|
| `OptimizedLoopSelected` | a loop plan was selected and entered |
| `PlannedExpressionExecuted` | a planned expression really ran inside that plan |
| `GenericExpressionInsideOptimizedLoop` | the plan was selected but the body fell back per expression |
| `LoopFallbackExecuted` | the loop took the fallback, including when optimizations were disabled |
| `GenericLoopExecuted` | the generic loop ran *after* a recorded fallback |
| `LoopShortCircuited` | the loop returned before the optimizer was consulted at all |
| `FusedPipelineExecuted` / `PipelineFallbackExecuted` | sequence-pipeline fusion hit, or fell back |

`LoopShortCircuited` is separate from `GenericLoopExecuted` on purpose: `RepeatLoopCounted` returns the
initial state when the count is zero, *before* the optimizer flag, the shape check, or the state-slot
check are reached, so nothing records a fallback. Collapsing the two would let the zero-iteration
template claim it exercised a fallback it never reached. Proving that an outer loop *wrapper* ran is
explicitly not enough, which is why `LoopExecutions` alone is never a requirement.

**Limit policy.** Only the modes this table was measured under are generated (`Default`,
`PerCollectionItems`, `Generous`, where generous configures only the per-collection ceiling). A
configured cumulative-item, step, or string budget once disabled sequence fusion or loop planning by
production policy, which would have stopped the sources from showing their declared optimizer hit;
since Q-09b (October 2026) no limit selects a strategy, so those modes are no longer impossible here,
merely not generated (the transparency law itself is pinned by `LimitConfigurationTransparencyTests`
and by the budget-law family's in-budget-neutral law). The per-collection ceiling *is* kept, because
the runtime explicitly promises it is optimizer-independent (a fused pipeline reserves, and so rejects,
exactly the collection sizes a generic one does — `EvaluationBudget.TryReserveCollection`).
`PerCollectionItems` adds the secondary offset to the left member's **cumulative** materialized
item count, with a minimum ceiling of 1. Each individual collection must fit that ceiling. If the
source range exceeds it before fusion records a hit, the harness rejects the comparison with
`left-optimizer-path-not-exercised`. See [Seeds](#seeds) for the recorded example.

#### Group B — cached versus rebuilt

A program that reuses one zero-argument property against a rebuilt form that binds a *distinct* property
per use. Both are generated from one (value, use) pair and one reuse count, so the rebuilt side is the
cached side with the single binding replicated — deliberately **not** an inlined expression, which would
remove the property-access machinery from one side and make the comparison about something else. The
rebuilt side must record zero cache hits. The cached side must record at least `uses - 1` hits
for every source that reaches its repeated uses. The `erroring-property` source fails on its
first lookup, so both sides record one miss and zero stores.

Three entries in the table pin the cache in a builtin's collection slot: a bare property reference there
reads the cache like every other consumer, whether written as the ordinary argument (`sum(MmA)`), as the
dotted receiver (`MmA.sum` — dot-call passes the receiver as the ordinary leading argument), or redundantly
grouped (`(MmA).sum`), because how a property value is consumed does not affect caching. They were once
**measured not to cache** (the slot demanded the property's algorithm directly, a missed reuse that made the
consumed value depend on the consumer). Since September 27 2026 all three entries require reuse
evidence (`BuiltinCollectionSlot_ReadsTheCache_InEverySpelling`).

Cumulative budgets are **rejected** by name (`rebuilt-form-does-not-share-the-cumulative-budget`) for the
same reason Group A excludes them. Per-*object* ceilings are kept: both forms build the same individual
collections and strings, so those boundaries genuinely coincide.

#### Group C — entry-point parity

One source through two of eight registered surfaces:

| Surface | Projects |
|---|---|
| `evaluator-run-counted-observed` | outcome, structured error, value, emitted count, **counters** |
| `evaluator-run-counted` | outcome, structured error, value, emitted count |
| `evaluator-run` | outcome, structured error, value (no emitted count at all) |
| `evaluator-run-flat` | outcome, structured error, host atoms |
| `evaluator-run-counted-with-top-level-property` | outcome, structured error, value, emitted count, top-level properties (`MinDecimalPlaces` then `MaxDecimalPlaces`) |
| `engine-run` | outcome, value, emitted count, host atoms, rendered text |
| `engine-evaluate-to-atoms` | outcome, host atoms |
| `engine-exact-formatter` | outcome, value, emitted count, host atoms, rendered text |

A pair compares the **intersection** of the facets its adapters project. Each registered pair must
share at least one facet beyond the outcome. On a failed run, a shared value, emitted count or atom
projection can be absent on both sides. For some seeds the failed outcome is then the only
substantive comparison. The public `KatLangError` exposes `Code`, `IsResourceLimit` and, for an
evaluation failure, `Source`. Engine Run and the exact-formatter adapter record the failed outcome,
its stage and the rendered text. The atoms adapter records only the failed outcome. All three omit
the structured-error facet. The comparator does not compare the stage
(§ Seeds, Group C error fields). Only the observed evaluator entry point returns a budget, so the
pairs in this table skip counter comparisons.

**Rendering.** Each observation records which **projection** produced its text, and rendered text must
be exactly equal wherever the two projections coincide, while the strict length bound is checked on both
sides always. `Run(...).ToDisplayString()` and the canonical `exact` formatter render the same projection,
so the `engine-run` / `engine-exact-formatter` pair compares their text exactly, success and failure
alike. The `engine-exact-formatter` adapter performs two independent engine invocations sharing one
immutable `RunOptions` — one rendered by the formatter, one supplying the structured outcome — which is
itself the "independent runs reusing one configuration agree" property. (Until the September 2026 public
API audit this surface was `KatLangEngine.EvaluateToString`, a lossy atom-join convenience that was
removed. The two seeds that select pair `06` now run the exact formatter on the right. The mixed-rows
seed gained a text equality check because the two adapters now use the same success projection.)

**Limits** are held at the default or comfortably generous. Resource-failure coverage comes from source
templates that exceed the always-on ceilings on their own, because the flat surfaces (`evaluator-run-flat`,
`engine-evaluate-to-atoms`) additionally bound the host-atom projection by the per-collection ceiling and
fail on it, while `RunCounted` and `KatLangEngine.Run` succeed whatever the flattened size is; tightening
that budget would compare two genuinely different contracts rather than two entry points. An engine run
surface reads its host atoms by one explicit `RunResult.Success.TryGetHostAtoms` request on the completed
result and records a refused request as `refused:<code>` beside the success.

#### Group D — budget laws

Not arbitrary limit sweeps: every case knows which resource it exercises and where the boundary came
from. Eight dimensions, and exactly **one limit varies** between the two members:

| Dimension | Boundary from | One below the boundary |
|---|---|---|
| depth (`MaxDepth`) | measured `PeakDepth` | `EvaluationDepthExceeded` |
| steps (`MaxSteps`) | measured `ConsumedSteps` | `EvaluationStepLimitExceeded` |
| per-collection (`MaxCollectionItems`) | bounded deterministic search | `CollectionSizeLimitExceeded` |
| cumulative items (`MaxMaterializedItems`) | measured `MaterializedItems` | `MaterializationLimitExceeded` |
| per-string (`MaxStringLength`) | bounded deterministic search | `StringSizeLimitExceeded` |
| cumulative strings (`MaxMaterializedStringChars`) | measured `MaterializedStringChars` | `StringMaterializationLimitExceeded` |
| rendered output (`MaxDisplayLength`) | measured rendered length | a **bounded truncated rendering**, not an error |
| loop nesting (`MaxLoopNesting`, Q-39) | measured `PeakLoopNesting` | `EvaluationLoopNestingExceeded` |

Five boundaries are read straight off the run's own `EvaluationBudget`, which makes them exact rather
than estimated: a run that charged `S` steps succeeds at `MaxSteps = S` and fails at `S - 1`, and a run
that reserved `M` item slots fails at `M - 1` on its last reservation (both budgets check before moving
any counter, so a rejected reservation leaves the total untouched), and a run that kept `L` loops running
at once succeeds at `MaxLoopNesting = L` and fails at `L - 1` when its `L`-th simultaneous loop is
admitted (below the limit the admission only counts; a refused loop charges no round and moves no counter
or peak). The two per-*object* ceilings are not
accumulated anywhere, so they use a deterministic exponential-then-binary probe with a fixed ceiling and
a fixed 32-probe budget. That search *assumes* monotonicity but never asserts it — whatever it finds is
verified by the below/at/above executions the law performs, so a violation surfaces as a mismatch rather
than as a silently wrong boundary. Nothing allocates from an encoded integer and no unbounded search runs.

**Loop nesting (Q-39)** counts simultaneously active loops. Call depth, fold continuation depth and
steps have separate counters. The new dimension and sources follow the existing entries in their
decoder tables, preserving every historical canonical payload. The nest in `nested-loops` needs
three slots. The two inner loops in `sequential-loops` run in turn and share a slot beside the outer
loop, for a peak of two. In `waiting-fold`, four loops remain active while waiting for their accumulators.
A source with one loop has no legal limit one below its boundary and is rejected
(`loop-nesting-boundary-below-smallest-usable-limit`).
`MetamorphicLoopNestingBoundaryTests` checks every derived boundary against loop counts written from the
programs, and the refusal, peaks, steps, effects and cleanup just below, at and above it.

**Holding the policy constant matters.** Every dimension measures with default limits
(`Baseline` is `null`), and both members enable optimizations. Under Q-09b,
`Evaluator.CreateRootCtx` passes the loop-planning and fusion flags through unchanged. The tracked
`counted-loop` executes six planned expressions at step limits 6 and 7. The tracked `string-rows`
has no loop or fusible pipeline. A source that does use fusion, `fuse-string-list-source`, still
fuses at both its per-string and cumulative-string boundaries. A binding evaluation limit can stop
execution before a hit. For example, a per-collection ceiling below a pipeline's source range stops
the range before fusion records a hit. The ordinary one-below sweep checks the resource error or
truncated rendering and leaves optimizer evidence unobserved.

**Stack sufficiency is deliberately absent.** The host-stack backstop can only stop a run earlier than
the deterministic depth limit and is machine-dependent, so it is never a boundary: a case that hits it is
rejected with its own reason (`platform-dependent-stack-backstop`) rather than compared. The depth
dimension tests the deterministic `MaxDepth` limit only.

The five laws:

* **`BoundarySweep`** — left at the boundary, right at boundary + offset. A negative offset is the exact
  failure law (`SameResourceBoundary`: at the boundary must succeed, one below must stop with the
  dimension's own structured error, or — for rendering — return a bounded, *different* text). A
  non-negative offset is `MonotonicSuccess` plus `IdenticalWork`, because a limit that does not bind must
  not change the work either.
* **`InBudgetNeutral`** — the dimension's baseline policy against a comfortably generous limit, requiring
  `SemanticEqual` **and** `IdenticalWork`. Identical work here includes the recorded **optimizer path**,
  which is how the law proves the generous limit did not quietly switch an optimizer off.
* **`FailedReservationStability`** — control run, then a run at boundary − 1 that must genuinely fail (the
  executor rejects the case if it does not), then the control run again, requiring `IndependentRunStable`.
  The rendering dimension is rejected by name here: a display limit bounds the output, it does not fail a
  reservation.
* **`RunIsolation`** — the same control run repeated after interleaved unrelated runs, or observed from a
  bounded set of **distinct coexisting threads** sharing one immutable limits/options instance. Results are
  collected **by index, never by completion order**, and the lowest differing index is reported, so a leak
  is a deterministic mismatch rather than a flaky pass. No timing is asserted. See
  [Why the threaded plan hands the evaluator over](#why-the-threaded-isolation-plan-does-not-overlap)
  for why the threads do not evaluate simultaneously *inside the fuzzing loop*.
* **`EquivalentFormBoundaryParity`** — two trusted Phase 1/2 equivalent forms at the *same* derived limit.
  Applied only where the declared relation is exact: a dotted **builtin** link charges one extra step and
  one extra depth level than its ordinary spelling, so such a pair may sweep only the materialization and
  rendering dimensions (`equivalent-forms-do-not-share-a-work-boundary`). Fused chains are absent
  entirely — their materialization relation is directional by design, so requiring a shared boundary would
  contradict what Phase 2 established.

### The dotted rewrite contract, and structural-member exclusion

`A.F(B, C)` means `F(A, B, C)`: the receiver is supplied as **one leading argument boundary**,
never `F(A*, B, C)`. Templates therefore never introduce a spread when building the dotted
form; the one spread body Group B generates places the spread identically in the **suffix** of
both members, because a spread receiver has no dotted spelling at all.

Dotted **structural member access** (`Object.Value`, where `Value` is a member of an algorithm
rather than a callable rewrite) is a different language construct and is out of scope. Every
receiver in the tables evaluates to an ordinary `Result` value — never a block with exposed
members — which is what makes `.F` an extension-style call. Tests assert this directly: every
receiver evaluates to a value, and no generated source contains `public `.

### Callback-wrapper preconditions, and why similar-looking pairs are rejected

A callback binds each value it is supplied exactly as an ordinary call does (the callback law: an
element is ONE ordinary argument), but a consumer supplies a fixed number of values per invocation
(one for `map`/`filter`, two for `reduce`), so only a wrapper that binds exactly those values
positionally sees what the direct builtin sees. Two projections
are therefore **rejected**, not compared:

* **Collecting** (`MmWrap(*xs)`) — a collecting parameter *collects* the supplied slots into an exact list,
  so the wrapper receives `[element]` where the builtin receives `element`. Measured:
  `[[1, 2], [3]].map(count)` is `[2, 1]` while the collecting wrapper gives `[1, 1]`. That is correct
  language behaviour and a false equivalence, not a defect.
* **Arity-mismatched** — a callee whose parameter count differs from the consumer's supply is the
  ordinary arity error of the direct call with that supply (a flat two-parameter callee receives a
  `map`/`filter` element as ONE argument), so it matches neither a one-value nor a two-value
  consumer.

Both are still *generated*, so the rejection path is exercised and counted, and both have
dedicated tests proving the non-equivalence they guard against.

**Algorithm/value duality** is preserved: the callback is written as a NAME on both sides, so the
builtin's callable-algorithm channel is used by both and no algorithm-only argument is forced
into a value. A materialization difference between the two forms would mean a prepared callback
value was reconstructed through `Result → Expr → evaluator` — a production operational defect,
never a reason to weaken the relation.

### Declared relations

* **Semantic — `SemanticEqual`** (all families). Success/failure outcome, neutral structural
  value, emitted count, innermost structured error kind, and — for resource limits, whose
  payloads are machine-independent counts — the structured payload. Error *prose* and source
  context are deliberately excluded: they may legitimately differ between two spellings of one
  call. A resource-limit stop stays distinguishable from an ordinary semantic failure.
* **`ExactMaterializationEqual`** (Phase 1 family, Group A, Group D). Exact equality of
  materialized collection-item slots and materialized string UTF-16 units, plus the same
  resource-limit verdict. Steps and both peaks (depth, loop nesting) are recorded but are **not**
  failure conditions: a dotted zero-argument link charges one extra step, and a user wrapper adds a
  whole invocation.
* **`ExactObservedWorkEqual`** (Group B). Everything above *plus* exact steps, peak dynamic depth and
  peak loop nesting — declared only because the repository already establishes that contract
  (`OperationalMetamorphicTests.UserExtensionCall_ChargesTheSameInBothForms` asserts
  `EvaluationSteps`). The committed exhaustive family sweep
  (`MetamorphicPhase2FamilyTests.UserExtensionCall_AgreesOnExactWorkAtEveryParameterPoint`)
  verifies exact observed-work equality for every accepted user-extension parameter point.
* **Group C (dotted chains) is `ExactMaterializationEqual` everywhere.** The dotted spelling is the
  one the sequence-pipeline optimizer can **fuse**; the nested ordinary form is not. Since Q-09b
  (October 2026) a fused pipeline RESERVES exactly the item slots the generic composition
  materializes — without allocating them — so the two spellings charge identical materialization
  whether or not fusion applies, and fusion stays eligible under every configured limit. (Until then
  a fused pipeline charged less, so Group C declared a directional `MaterializationNeverIncreases`
  relation wherever fusion was effectively eligible, and a configured string, step, or
  cumulative-item budget switched fusion off; that relation is deleted.) One helper still owns the
  eligibility rule (`MetamorphicLimitPolicy.SequencePipelineFusionCanApply`, now the optimizer flag
  alone) and the tests read it, so an approximate copy cannot drift in. Cumulative-item modes are
  accepted: both spellings charge the same cumulative counter, fused or not.

Phase 3 adds five more, all declared for the same reason: the relation must match the pair.

* **Semantic — `SameStructuredOutcome`** (entry-point parity). Agreement on every facet **both**
  surfaces project, and nothing else. Demanding `SemanticEqual` would compare fields one surface cannot
  produce and pass on two `null`s.
* **Semantic — `MonotonicSuccess`** (boundary sweeps at or above the boundary). One-directional: if the
  left member succeeded, the right member at a larger effective limit must also succeed and agree on
  every shared facet. A left member that did not succeed places no obligation, which is what makes this
  a monotonicity law rather than an equality.
* **Semantic — `SameResourceBoundary`** (one below the boundary). The left member must succeed *at* the
  derived boundary and the right member must stop the way the case **declared** — with the dimension's
  structured resource error, or with a bounded truncated rendering. Both the stop kind and the expected
  error live on the case, so a new dimension adds data rather than a comparator branch.
* **Semantic — `IndependentRunStable`** (failed-reservation stability, run isolation). Two independent
  executions must be indistinguishable in *every* recorded respect — semantics, projections, counters,
  optimizer path, cache profile. Any difference at all means run state survived a run boundary.
* **`WorkNeverIncreases`** (Group B). The **left** member never charges more materialized items,
  string units, or steps than the right: a cached run against the rebuilt form, where the member
  permitted to do less is the left one. Neither peak (depth, loop nesting) is part of it.
* **Group A (optimized against generic) is `ExactObservedWorkEqual`.** Since Q-09b every execution
  strategy charges every budget identically, so the optimized and generic runs of one source agree
  exactly on materialized items, string units, steps, peak dynamic depth and peak loop nesting (every
  strategy admits a loop at the same point, Q-39; the optimizer EVIDENCE differs by design, which is
  why it is not `IdenticalWork`). It was `WorkNeverIncreases` while planned loops charged no
  per-iteration step and fused pipelines reserved nothing.
* **`IdenticalWork`** (in-budget neutrality, isolation, at/above boundary sweeps). Materialized items,
  string units, steps, peak depth, peak loop nesting **and** the recorded optimizer and cache evidence
  all equal.
* **`NotCompared`** — declared where at least one surface cannot report counters at all, so the case is
  a purely semantic comparison and says so rather than pretending equality.

**One qualification applies to every operational relation above.** Operational counters are
compared only when **both executions complete**. When either side stops at a structured resource
limit, semantic outcome, resource-limit kind, and structured payload remain comparable, but
partial work counters are not: an aborted run's counters are the prefix recorded at the abort
point, and two equivalent forms may legitimately have done different preparatory work before
reaching the same limit (`reduce(R, contains, [1, 2])` materializes its initial accumulator before
forcing `R`; the dotted form prepares the receiver first and stops earlier). Ordinary,
non-resource semantic failures are **not** exempt — their counters are compared exactly like a
successful run's. The gate is `MetamorphicComparator.WorkIsComparable`, and
`MetamorphicPhase2FamilyTests.OperationalCounters_AreComparedUnlessAResourceLimitAbortedARun`
pins all three cases. The fingerprint records which side of the gate each case landed on
(`work=compared` / `work=partial`), so a campaign summary shows how much of its coverage reached
the work comparison.

Observations come from the run's own `EvaluationBudget`, obtained through
`Evaluator.RunCountedObserved`. Nothing re-evaluates, nothing rebuilds a value, there are no
static counters, each side gets a fresh budget and a fresh zero-argument property cache, and
the executor verifies afterwards that observing left every counter untouched. The two sides
deliberately *share* one immutable `EvaluationLimits` instance, because "reused limits carry no
run state" is one of the properties worth exercising.

### Limits are measured, not modelled

Phase 1 could compute its single family's item total from the range bounds. Phase 2 spans every
builtin, receiver kind, chain, and callback, so a closed-form model would be a second
implementation of the evaluator's accounting. Instead the left member is run once with **default**
limits and its own run-scoped budget is read, and limits are then placed relative to those real
totals — just below, exactly on, just above, and comfortably clear. No zero-valued configuration
is ever used to infer zero work.

### Payload backward compatibility

Bytes 0–5 are the common prefix and keep their exact Phase 1 meaning; family-specific dimensions
are **appended** at byte 6 and beyond, never overloaded onto an existing byte. A payload of
**six bytes or fewer is a version-zero payload** and always decodes to the Phase 1 family with
the Phase 1 tables — Phase 1's family table had a single entry, so byte 0 could not select
anything else, and forcing the family for short payloads reproduces that exactly. Reaching a
Phase 2 family requires a seventh byte. The Phase 1 limit-mode table stays frozen at four
entries for that family even though later families support seven, so byte 2 cannot change meaning
either. Tests pin this: the Phase 1 decoder is reimplemented as an oracle and checked against
every byte value at every position, and every tracked Phase 1 seed is asserted to decode to the
same case and re-encode to the same six bytes.

Phase 3 kept the same discipline. Its four families were **appended** at registry indices 5–8, its
dimensions are appended at byte 6 and beyond, and it added one new limit mode (`FamilyDerived`,
used only by `budget-law`, which derives both sides' limits itself and reads the primary offset byte
as the *boundary* offset). No existing family's supported-mode list, dimension size, or byte meaning
changed, so `ShortPayloads_NeverSelectAPhase3Family` and
`EveryLegacyParameterPoint_KeepsItsExactPrePhase3ExecutionShape` hold by construction. The Phase 3
additions to the case model are all `init` properties whose defaults are the Phase 1/2 values, so a
legacy case is not merely decoded the same — it is *executed* the same. For later changes to Phase 3's
own Group A source selectors, see [Seeds](#seeds).

What appending a family *does* change is the meaning of byte-0 values at or above the old family
count for payloads **longer than six bytes**: the family index is a modulus over the registry, so a
seven-byte payload whose first byte was `5` used to wrap to index 0 and now reaches the first Phase 3
family. That was equally true when Phase 2 appended to Phase 1's single-entry table. It is why every
tracked seed carries a first byte inside the family range, why version-zero payloads force index 0
unconditionally, and why the registry's first five entries are pinned by identity *and* order
(`TheFirstFiveRegistryEntries_KeepTheirExactIdentityAndOrder`). Untracked campaign corpora under
`dotnet/fuzz/artifacts/` are regenerated scratch data and carry no compatibility claim.

### Why Lean is not an operational oracle

Lean is the authority on what a KatLang program **means**, not on what the C# runtime
**does**. `lean/KatLang.lean` models an unbounded evaluator with no fuel, no budget, and no
notion of an allocated item slot, and adding operation counters to it would make the formal
specification depend on a machine property it does not describe. So both members of a pair are
ordinary Lean-representable programs whose *semantics* the existing differential corpus already
pins — while the operational half of the relation is a C#-to-C# comparison only. No Lean
change is part of this layer.

### Running it

```powershell
# 300-second smoke campaign (exports the curated seeds, then runs libFuzzer under WSL)
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 -Mode metamorphic `
  -MaxTotalTime 300 -MaxLen 4096 -Timeout 5 -RssLimitMb 2048
```

`-Mode` forwards `KATLANG_FUZZ_MODE` into WSL through `WSLENV` and gives the target its own
`dotnet/fuzz/artifacts/corpus-metamorphic` and `dotnet/fuzz/artifacts/crashes-metamorphic` directories, so no
other campaign's corpus is touched.

Deterministic replay (no fuzzing loop, works with the plain .NET SDK on Windows):

```powershell
# replay every curated seed; each case runs twice, so non-determinism is itself a failure
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- metamorphic-replay dotnet\fuzz\KatLang.ParserFuzz\MetamorphicTestcases

# replay one payload straight from a mismatch report
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- metamorphic-replay --payload 000401010100

# replay recorded crash/corpus artifacts, whose CONTENT is the raw payload
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- metamorphic-replay --raw dotnet\fuzz\artifacts\crashes-metamorphic
```

### Seeds

`KatLang.ParserFuzz/MetamorphicTestcases/seeds.txt` holds 156 seeds, including ten for loop nesting.
Replay accepts 148 of them and rejects 8.
A metamorphic seed is a **template payload**, not a source file — storing
sources would duplicate text the template regenerates deterministically — so each line is
`family=<id> bytes=<hex> desc=<note>`. The declared family is redundant on purpose: replay
checks it against the family the payload decodes to, so a seed whose family moved is reported
instead of silently replaying a different case. `metamorphic-seeds OUTDIR MANIFEST` materializes
the raw payload bytes as a libFuzzer seed corpus.

Replay does **not** check which entry of its family's tables a payload selects, so an entry
inserted into a table moves every later selector. The Group A source table grew that way from 28 to
32 entries: three Boolean loop sources after index 6 (`e4d19cc9`, September 2026) and
`repeat-clause-family-step` after the list-state sources (`8f0ceb85`, October 2026). Every original
canonical source index from `07` through `1b` now names a different source. Ten of the thirteen
original Group A seeds use such a selector and replay a different source than the one they were
recorded for. Their payloads are kept. The fingerprint's `optimizerSource=` identifies the selected
source.

A moved seed can stay accepted, and then neither replay nor the rejection-annotation check below
notices it. `MetamorphicPhase3FamilyTests.GroupASeeds_SelectTheirRecordedOptimizerSources` therefore
pins the source, limit mode, and execution order of every Group A seed in hand-written rows, and
names each seed whose selection changed. In a check with one planned loop inserted after index 6,
17 of the 20 Group A seeds selected a different source. All 20 stayed accepted. The pin failed while replay,
`EveryTrackedSeed_ReplaysDeterministicallyWithoutMismatch`, and `OptimizerSources_TakeExactlyTheDeclaredPath`
still passed.

The seven Group A additions are at the end of the manifest so existing replay locations and
exported filenames keep their line numbers. Replay measured the following routes (optimized side first).

| Payload | Source | Restores | Routes |
|---|---|---|---|
| `05 00 00 01 01 00 10 01` | `fuse-dotted-range-filter-count` | fusion with the right member observed first | `FusedPipelineExecuted` / `PipelineFallbackExecuted` |
| `05 00 01 01 00 00 10 00` | `fuse-dotted-range-filter-count` | a fused non-empty range under a per-collection ceiling of 17, one below the 18 measured items | `FusedPipelineExecuted` / `PipelineFallbackExecuted` |
| `05 00 00 01 01 00 1c 00` | `fuse-then-callback-error` | a callback error after fusion: both members fail with `IllegalInEval` | `FusedPipelineExecuted` / `PipelineFallbackExecuted` |
| `05 00 02 01 01 00 1d 00` | `loop-and-fusion` | both optimizers in one program, under generous limits | `OptimizedLoopSelected+PlannedExpressionExecuted+FusedPipelineExecuted` / `LoopFallbackExecuted+GenericLoopExecuted+PipelineFallbackExecuted` |
| `05 00 00 01 01 00 1e 00` | `loop-with-string-constant` | a selected plan that runs a body expression generically | `OptimizedLoopSelected+GenericExpressionInsideOptimizedLoop` / `LoopFallbackExecuted+GenericLoopExecuted` |
| `05 00 00 01 01 00 0d 00` | `repeat-nested-list-state` | the nested list `[[1, 2], [3]]` carried as loop state | `OptimizedLoopSelected+PlannedExpressionExecuted` / `LoopFallbackExecuted+GenericLoopExecuted` |
| `05 00 00 01 01 00 0f 00` | `repeat-clause-family-step` | a fallback on the optimized side, the route the nested-list seed took when recorded | `LoopFallbackExecuted+GenericLoopExecuted` / the same |

The existing `fuse-then-callback-pipelines` seed (`1a`) already exercises a left-first fused
range/filter/count under default limits. The original nested-list case exercised two things that
now require separate seeds. Since `8f0ceb85`, the optimizer plans the nested-list loop (`0d`).
The only source where the enabled loop optimizer takes the fallback is the clause-family step (`0f`).

Seed coverage and sweep coverage are separate. The seeds are the tracked replay set and the starting
corpus of a campaign. `OptimizerFamily_AgreesSemanticallyAndChargesExactlyTheGenericWork` does not
read them. Its deterministic sweep runs every source in both orders under default limits. It
also varies the policy at three (source, order) pairs, currently (`00`, left), (`10`, right),
and (`1f`, right). The left-first per-collection `10` and generous `1d` seeds are outside that
sweep. `OptimizerSources_TakeExactlyTheDeclaredPath` runs every source directly.

An audit compared the 147 original payloads with replay at their respective recording commits.
In three other families, seeds now select
different entries. In Group B, `50c74c1b` inserted `grouped-receiver-property` at `0c`, which moved
six seeds, and `68b36070` replaced `cached-receiver-sum` at `0b` in place. The `0a` seed kept
`argument-position-property`, but its reuse requirement changed on September 27 2026 (`ebf623eb`),
when every consumer started reading the cache. In Group C, `3613d588`
replaced the `engine-run-vs-engine-string` pair with `engine-run-vs-exact-formatter` in place. In
Group E, `73648e93` replaced all six spread contexts in place. Phase 1, Phase 2 and Group D seeds
still select what they were recorded for. The only change there is the rename of one callback
projection from `Rest` to `Collecting`. Phase 1 has frozen tables and literal program/limit expectations in
`MetamorphicPhase2FamilyTests`. The first five registry slots are also pinned. Phase 2 checks
seed categories, and Group D checks the set of loop-nesting source, law, and offset combinations.

The descriptions of the eight changed Group B seeds and all ten Group E seeds now name the entry
the seed selects and what replay observes. Hand-written rows pin both families as the Group A pin
does. `MetamorphicPhase3FamilyTests.GroupBSeeds_SelectTheirRecordedCacheSources` checks the source,
reuse count, limit mode, optimizer policy, execution order, and the cache hits the evidence gate
requires of each side. `MetamorphicPhase2FamilyTests.GroupESeeds_SelectTheirRecordedSpreadContexts`
checks the context, operand, limit mode, optimizer policy, and operational relation. Four mutation
checks changed the templates: a cache source inserted at `0a` moved 10 of the 14 Group B seeds, a spread
context inserted at index 1 moved 8 of the 10 Group E seeds, and two kept every ID but made
`argument-position-property` claim no reuse or `fluentRoot` claim no work relation. Every moved
seed stayed accepted. Each time, only the matching pin failed; replay and the other 186 fast tests
of the four metamorphic classes that read the seeds passed.

The thirteen Group C seeds retain their recorded source IDs. Only the pair at index `06` was
replaced (§ Group C — entry-point parity). Five descriptions needed clarification.

| Payload | Source; left / right surface | Former description | What replay compares |
|---|---|---|---|
| `07 00 00 01 01 00 09 02 00` | `top-level-property`; `evaluator-run-counted` / `evaluator-run-counted-with-top-level-property` | top-level property channel through both counted surfaces | the output `1.5` and its emitted count; only the right surface returns the property channel |
| `07 00 00 01 01 00 0c 05 00` | `resource-failure-collection`; `evaluator-run-counted` / `engine-run` | the collection ceiling stops both surfaces | the failed outcome alone. Only the left adapter keeps `CollectionSizeLimitExceeded`, and a failed run has no value or emitted count |
| `07 00 00 01 01 00 0d 04 00` | `resource-failure-depth`; `evaluator-run-flat` / `engine-run` | depth-limit failure through the flat and engine surfaces | the failed outcome alone. Only the left adapter keeps `EvaluationDepthExceeded`, and a failed run has no host atoms |
| `07 00 00 01 01 00 0f 06 00` | `parse-failure`; `engine-run` / `engine-exact-formatter` | only the two engine surfaces can observe it | both adapters report a front-end failure and compare the rendered diagnostic. The engine atom adapter can also observe a failed outcome for this source |
| `07 00 00 01 01 00 00 01 01` | `scalar-success`; `evaluator-run-counted` / `evaluator-run`, right first | plain Run against counted Run, right member observed first | the outcome and the value `3`; the plain `Run` is observed first and has no emitted count |

`MetamorphicPhase3FamilyTests.GroupCSeeds_SelectTheirRecordedSourcesAndSurfaces`
pins the source, both concrete surfaces, limit mode, execution order, and precondition of every Group C
seed in hand-written rows. The same rows record what each side returns and which observations the
comparator checks between sides. For example, changing a character of the mixed-rows text on
either side must produce a `RenderedText` mismatch. Swapping `list-success` and `sequence-success`
made the pin report both affected payloads (`02 05 00` and `03 07 00`). Replay accepted both.

**Group C error fields.** Each failed engine run in the table returns one `KatLangError` carrying
`Message`, `Span`, `Code`, `IsResourceLimit` and nullable `Source`. The run variant supplies the
stage. Engine Run and the exact-formatter adapter keep the failed outcome, stage and rendered
diagnostic, including the message and start position. The formatter itself returns a string.
Its adapter gets the variant and error list from a second engine call. Neither adapter keeps the
span as a field. The evaluator returns an `EvalError` with its code and span. Its adapter keeps the
innermost variant, payload, resource verdict and strict detail. It has no stage field because
its input has already passed the front end. An unprojected verdict occupies a default `false` slot.

| Payload; pair | Left keeps | Right keeps | Returned but not kept | Compared |
|---|---|---|---|---|
| `0c 05 00`; `evaluator-run-counted` / `engine-run` | `CollectionSizeLimitExceeded`, `limit=100000,requested=200000`, verdict `true`, host-only detail | stage `evaluation`, text | both return the same code and span `[1:1, 1:17)`. The engine also returns verdict `true` and the matching `Source` | outcome |
| `0d 04 00`; `evaluator-run-flat` / `engine-run` | `EvaluationDepthExceeded`, `limit=128`, verdict `true`, host-only detail | stage `evaluation`, text | same fields as the collection failure, with the depth code and span `[2:14, 2:19)` | outcome |
| `0f 06 00`; `engine-run` / `engine-exact-formatter` | stage `front-end`, text | stage `front-end`, text | both: `Code` `UnsupportedSemicolon`, verdict `false`, span; `Source` is null | outcome, rendered text |
| `min([])` on pairs `05`, `04`, `06` | evaluator keeps `IllegalInEval`, verdict `false`, category-only detail and no payload. Engine keeps stage `evaluation` and text | stage `evaluation`, text | both public paths expose code `IllegalInEval` and span `[1:1, 1:8)`. The engine returns the contextual `Source` and verdict `false` | outcome on `05` and `04`, also text on `06` |
| Successes `02 05 00` and `08 06 00` | no error or stage | no error or stage | no error fields on either result | outcome, value and emitted count. Pair `06` also compares atoms and text |

An equal failed outcome therefore hides the resource classification, and equal rendered text hides the
stage. The collection-limit seed accepts the engine observation of `min([])`, an ordinary
`IllegalInEval`, in place of its own, and the RunCounted observation of `min([])` against its engine
side. The depth-limit seed accepts the engine observation of the collection limit or of `min([])`.
Both accept a front-end stage on the engine side. The malformed-source seed accepts an `evaluation`
stage on either side, because a `ParseFailure` and an `EvalFailure` that hold the same errors render
the same text. Between two evaluator adapters (`0a 00 00`), a changed verdict or kind is reported. The
same changes to the RunCounted side of `min([])` through `counted-vs-engine-run` (`0a 05 00`) are
accepted. Through the three pairs above, `min([])` is compared on the same fields as the seeds.
`MetamorphicPhase3FamilyTests.GroupCErrorSeeds_RecordTheErrorFieldsEachEntryPointReturnsAndEachAdapterKeeps`
records every field of each side for these rows and controls.
`GroupCErrorSeeds_AnEqualFailedOutcomeOrRenderedTextHidesStageAndResourceDifferences` checks each
accepted substitution and change. A public `KatLangErrorCode` is not an error kind: `BadArity` and
`VariadicArityMismatch` share `ArityMismatch`, and some codes (`AstDepthLimitExceeded`,
`ArityMismatch`, `DuplicateProperty`, …) name both a front-end diagnostic and an evaluation error.

Five proposed checks were tried on the 13 tracked Group C seeds (12 accepted, four failing on
both sides) and 307 stratified points (295 accepted, 101 failing on both sides). The coverage
column counts additional checks involving an engine adapter. Two evaluator failures already share
the structured-error facet and both would get the same derived stage. Test costs for S, S+ and E
come from experimental harness builds run against 467 fast-tier metamorphic and SEM-2B tests.

| Check | Compares, where both sides project it | Newly compared (seeds; points) | Disagreements | Tests that change |
|---|---|---|---|---|
| S | the stage that engine Run and the formatter record | `0f 06 00`; 14 | none | the `0f 06 00` pin row and the substitution test; a stage mismatch kind also needs a broken pair in `MetamorphicPhase4AuditTests.EveryMismatchKind_IsProducedByADeliberatelyBrokenPair` |
| S+ | S, with `evaluation` recorded for every evaluator failure | the three seeds; 38 | 4 `no-program-output` points: the evaluator reports `MissingOutput`, and engine Run returns `NoProgramOutput`, recorded as stage `other:NoProgramOutput` | four Group C pin rows, both family sweeps (`EntryPointFamily_AgreesOnEverySharedFacet`, `EveryStratifiedParameterPoint_SatisfiesItsDeclaredRelations`), both error-field tests |
| R | public resource verdict (any returned error has `IsResourceLimit`) | the three seeds (both malformed-source verdicts are `false` by contract); 65 | none | inferred: record a nullable verdict or declare a resource facet, update the three comparison rows and the field and masking tests |
| K | ordered public codes qualified by stage or inferred origin | the three seeds; 65 | 6 `no-program-output` points | inferred: add the code sequence, extend the pin's one-field mutations and field rows, and reconcile the two family sweeps' no-output cases |
| E | kind, payload, verdict and strict detail from `KatLangError.Source` | `0c 05 00`, `0d 04 00`; 61 | none | `EverySurface_IsRegisteredWithAnAdapterAndHonestFacets`, `E6_ASurfaceWithoutStructuredErrorsIsNeverCreditedWithAStrictComparison`, three pin rows, both error-field tests, and four SEM-2B tests: the nine `SemanticTestcases` descriptors record each profile's facets and must be re-exported, and `FixedCorpusDigest` re-pinned |

With outcome and text held fixed, changing only a resource verdict on either resource seed was
detected by R and E. Changing only the engine stage on either of those seeds was detected by S+
and K (which includes the qualifier). Changing only the stage on the malformed-source pair was
detected by S, S+ and K. All five preserved the existing rendered-text check. Substituting the
collection failure for the depth failure kept the resource verdict true. K distinguished the codes
and E distinguished the variants.

S and S+ can use the existing nullable stage without changing facet declarations. K derives
`evaluation` from an evaluator failure. On an atoms exception it infers diagnostic origin from
`Source`, since the exception carries no run variant. The six K differences all have the same
underlying code, `MissingOutput`. Four compare evaluator and Run, and two compare atoms and Run.
The Run variant is `NoProgramOutput`. Those two atoms comparisons establish no stage agreement.
A K rule restricted to recorded stages would cover only the Run/formatter failures in Group C.

E's experimental build added `StructuredError` to Run, RunAsync, atoms and the formatter. The
extra strict check requires an actual source on both sides. A static facet alone threw on the
four malformed-source points (pairs `06` and `07`, both orders). A front-end stage guard stopped
the exceptions, but still compared two default verdicts on the malformed-source seed. Its third
changed pin row therefore supplies no evidence for E. A projection-aware E credits only the two
resource rows. Independently comparing the public front-end verdict would require R.

The caller-visible costs depend on the representation. A new declared R or K facet on SEM-2B
profiles has the same descriptor and digest cost as E. A nullable observation can avoid changing
the facet strings. A dedicated mismatch kind also needs a broken-pair test. The applicable seed
descriptions, Group C tables and `SameStructuredOutcome` documentation would follow the rows
whose comparisons change. The existing seed payloads and their order serve every option.

After the `50c74c1b` insertion, no seed selected `cached-multi-output-property` or `erroring-property`. The two
Group B additions at the end of the manifest select them again, with the reuse count and order of
the seeds recorded for them. Replay measured these cache profiles (requests/hits/misses/stores,
cached side first):

| Payload | Source | Restores | Outcome | Cache profile |
|---|---|---|---|---|
| `06 00 00 01 01 00 10 01 00` | `cached-multi-output-property` | `MmA = 1, 2, 3` reified as one cached sequence, three uses (recorded as `0f 01 00`) | success on both sides | `3/2/1/1` / `3/0/3/3` |
| `06 00 00 01 01 00 13 00 01` | `erroring-property` | a property that fails at its first use, right member observed first (recorded as `12 00 01`) | `IllegalInEval` on both sides | `1/0/1/0` / `1/0/1/0` |

The hits, misses, and stores equal those of the recording replay. The error kind differs: `min([])`
failed with `BadArity` when the seeds were recorded. `ErroringProperty_IsNotCachedAndBothFormsReportTheSameError`
checks the same source with the left member first. The dotted receiver at `0b` replays the program
and cache profile that the replaced `cached-receiver-sum` had when recorded. Every other source the
moved seeds were recorded for is still selected by a tracked seed, some with a different reuse
count, order, or policy. No seed can restore a reference that is not cached, because every
spelling reads the cache since `ebf623eb`.

Eight seeds exercise the **rejection** path, and exactly those eight have a description that starts
with `REJECTED:` (`MetamorphicPhase3FamilyTests.EveryTrackedSeed_ReplaysDeterministicallyWithoutMismatch`
checks both directions). These cover two non-equivalent callback projections,
two cumulative budgets a cached and a rebuilt form cannot share, a malformed source aimed at an
evaluator surface, a display limit asked to fail a reservation, an equivalent-form pair asked to
share a work boundary it does not have, and a single loop asked for a limit below one.

`05 00 01 01 00 00 0c 00` was originally a rejection. Its selector then named
`fuse-dotted-range-filter-count`, and before Q-09b the fused run charged no materialized items, so
the ceiling one below its measured total was clamped to 1; that stopped the 12-item range before the
fused stage recorded its hit (`left-optimizer-path-not-exercised`). Since the first insertion it selects
`repeat-string-state`, which builds no collection, so the clamped ceiling never binds. The Q-39
replay at `7853ddbf` already accepted it while the annotation still said `REJECTED:`.
The fused source is accepted under the same limit bytes today as well
(`05 00 01 01 00 00 10 00`, now a tracked seed): its run now reserves the generic composition's 18
items, so the ceiling is 17 and clears the range. All 384 distinct canonical Group A payloads
replay as accepted at this revision. Each of the 32 sources has two orders and six limit settings
(default, generous, and four per-collection offsets).

### Phase 4: running and triaging a full campaign

The families and relations are what make a finding meaningful; this section is the procedure that
turns a long run into reviewable evidence.

**Inventory.** Nine families in four groups plus the Phase 1 pair, five semantic relations, six
operational relations, eight runtime surfaces in eight reviewed pairs, five budget laws, and eight
resource dimensions. `MetamorphicPhase4ReadinessTests` asserts that a deterministic stratified
sample reaches every one of them, so "the campaign covered X" is a measured claim rather than an
assumption. Set `KATLANG_METAMORPHIC_READINESS_REPORT` to a path to have the distribution written
out.

**Staged campaign.** Each stage must be clean before the next one starts. Preserve the previous
corpus by RENAMING it first (`dotnet/fuzz/artifacts/` is gitignored, and `-FreshCorpus` deletes the
writable corpus), then run fresh:

```powershell
# Stage A — smoke. Everything reachable, nothing unexplained, throughput and RSS sane.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 -Mode metamorphic `
  -MaxTotalTime 300 -MaxLen 12288 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 40001 -FreshCorpus

# Stage B — main.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 -Mode metamorphic `
  -MaxTotalTime 1800 -MaxLen 65536 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 40002 -FreshCorpus

# Stage C — independent confirmation: a fresh corpus, the same seeds, a DIFFERENT engine seed.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 -Mode metamorphic `
  -MaxTotalTime 1800 -MaxLen 65536 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 40003 -FreshCorpus
```

`-FuzzerSeed` forwards libFuzzer's `-seed` through `WSLENV` exactly as `-Mode` forwards the target.
It is what makes Stage C an independent sample rather than a second draw from the same stream, and
what makes any stage reproducible. Zero (the default) leaves the engine to choose, as before.

**Replay every corpus twice.** A corpus is only evidence if it replays; replaying it twice is what
catches a case that is stable within a run but not across runs. Replay is not a second
implementation — it decodes, builds, executes, and compares through the same code the campaign
ran, and internally runs each case twice as well:

```powershell
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- metamorphic-replay --raw dotnet\fuzz\artifacts\corpus-metamorphic
```

**Merging** uses libFuzzer's own workflow — there is no corpus-management layer here. Merge into a
fresh directory, then replay it before trusting it:

```bash
"$(bash dotnet/fuzz/libfuzzer-driver.sh)" --target_path=<publish>/KatLang.ParserFuzz \
  -merge=1 <merged-dir> <corpus-b> <corpus-c>
```

**Retained artifacts.** Corpora are working state, not repository content: nothing under
`dotnet/fuzz/artifacts/` is tracked. What gets tracked is a *seed* — one line in
`MetamorphicTestcases/seeds.txt` — and a seed is added only when the payload it pins is worth
re-running forever: a reproducer for a fixed defect, a newly covered relation or rejection path, or
a case a reviewer should be able to reproduce by name. Everything else stays in the corpus
directory, and previous phases' corpora are kept by renaming so a campaign can always be compared
against the one before it.

**Counters after an abort are diagnostic only.** When either side stops at a structured resource
limit, its counters are the prefix recorded at the abort point, and two equivalent forms may
legitimately have done different preparatory work before reaching the same limit. Such a pair is
still compared on its whole semantic observation — outcome, resource verdict, error kind, and
structured payload — but not on work. The gate is `MetamorphicComparator.WorkIsComparable`, which
also refuses the comparison when a surface hands back no budget at all rather than comparing two
structural zeroes.

**Is a mismatch semantic or operational?** Read the mismatch CLASS, which the report and the
fingerprint both name:

| Class | Means | First question |
| --- | --- | --- |
| `Semantic` | The two members disagree about what the program MEANS. | Is the equivalence argument actually true? Check the family's template, then compare each minimized member against Lean. |
| `ResourceBoundary` | Host budget policy: one side stopped for a limit the other cleared, or a boundary law's below/at/above shape broke. | Did exactly one dimension vary? Was the boundary derived under the same policy the sweep ran? |
| `Operational` | Same meaning, different amount of work. | Is the declared relation stronger than the runtime's contract — and is the direction right? |
| `Rendering` | A display surface returned different text, or more units than its limit allows. | Did both sides render the same PROJECTION? A surface that renders nothing is never held to another's text. |
| `StateIsolation` | Two independent executions were distinguishable. | Something outlived a run: a counter, a cache, an optimizer decision, a diagnostic. |

Semantic findings are language findings and belong in Lean's world; the other four are host-policy,
optimizer-accounting, rendering, or state findings, and Lean models none of them.

**Triage classification.** Every crash, timeout, mismatch, or non-deterministic replay is minimized
to a payload, replayed, and classified as exactly one of: decoder, normalization, template,
invalid-equivalence-assumption, precondition, relation-direction, comparator, observation, replay,
fingerprint-only, instrumentation-artifact, optimizer-evidence, cache-evidence, entry-point-adapter,
boundary-search, or state-isolation defect on the harness side; production semantic, optimizer,
cache, entry-point, or resource-policy defect on the runtime side; or an unexpected CLR exception or
genuine unbounded work. A timeout is not automatically a defect and a rejection is never a finding —
but broadening a rejection rule to silence a mismatch is only legitimate after the relation has been
shown invalid independently.

### Current limitations

*Phase 2:*

* Chains are bounded to three links, drawn from twelve fixed link lists — the fuzzer selects a
  chain, it never assembles one.
* Group C claims the exact materialization relation at every policy point: a fused dotted chain
  reserves exactly what its ordinary spelling materializes (Q-09b). Cumulative-item modes are
  accepted because both spellings charge that budget identically.
* Operational counters are not compared when either side aborts on a resource limit (see the
  qualification under *Declared relations*); those cases still compare their full semantic
  observation, including the structured resource-limit payload.
* Group B's exact-work claim covers steps and peak depth only for the shapes in its body table.
* Collecting-parameter and multi-parameter callback wrappers are represented as rejections, not as
  trusted equivalences; establishing a trusted collecting-wrapper form is future work.

*Phase 3:*

* Group A generates the three modes listed under [optimized versus generic](#group-a--optimized-versus-generic).
  Optimizer eligibility is independent of budget configuration. An early resource error can still
  prevent the source from reaching its declared path. Group B rejects cumulative budgets because a limit
  derived from the cheaper cached side can legitimately stop the rebuilt side. Varying budgets is
  the budget-law family's job.
* Group A's optimizer sources are a fixed reviewed table of programs with **declared** paths; the
  fuzzer selects a source, it never assembles one. A source whose optimizer shape changes makes the
  case rejected (and the committed sweep fail), never silently compared.
* Group C compares the intersection of two surfaces' facets. Where that intersection excludes
  operational counters — every pair but observed-versus-observed — the case makes no operational
  claim at all. The engine adapters contribute no error kind, resource verdict or code, and the
  comparator does not compare the failure stage, although the public `KatLangError` carries `Code`,
  `IsResourceLimit` and `Source`. The two resource seeds therefore compare only the failed outcome,
  and the malformed-source seed the outcome and rendered text (§ Seeds, Group C error fields).
* Rendered text is compared exactly only where two surfaces render the same **projection**; the
  engine's `ToDisplayString()` and the `exact` formatter always do, while the strict length bound and
  per-surface determinism are claimed for every rendering surface.
* Group D never claims an exact **stack-sufficiency** boundary: that backstop is machine-dependent, so
  a run that hits it is rejected and classified rather than compared.
* The two per-object ceilings (`per-collection-items`, `per-string-length`) use a bounded search that
  *assumes* success is monotone in the limit. The search still never asserts it, but the assumption is no
  longer only spot-checked: `SearchedBoundaries_AreMonotoneAcrossTheirCompleteInterval` executes **every
  limit value of the complete bounded interval** — all 4096/4097 of them — for every registered boundary
  template and **each optimizer policy separately**, using the search's own predicate
  (`MetamorphicBoundaryPolicy.SucceedsAt`), and requires that once a program fits, every larger limit in
  the interval still fits with the same neutral value and emitted count. Roughly 377k executions; it is
  the reason the test suite now takes about a minute and a half rather than half a minute.
* Threaded isolation uses a fixed, small thread count and asserts only observational equality against a
  sequential control. Nothing here asserts timing, throughput, or scheduling.

### Why the threaded isolation plan does not overlap

The fuzzing engine's feedback is edge instrumentation woven into `KatLang.dll`, and that instrumentation
keeps its "previous location" in **one process-wide slot** with no synchronisation and no thread affinity
(`SharpFuzz.Common.Trace.PrevLocation` is a plain `static int`; `SharedMem` is a shared table). Two
evaluations running at the same instant therefore interleave their read-modify-writes of that slot and
stamp edge indices no sequential execution can produce — so **a concurrent run's coverage is a function of
the thread schedule, not of the input**, which is precisely the thing a coverage-guided fuzzer cannot cope
with.

Measured on this repository, replaying the same forty corpus files three times:

| corpus | features, three identical passes | covered edges |
| --- | --- | --- |
| overlapping evaluations | 69237 / 70798 / 68518 | 8 (stable) |
| after the hand-off change | 10147 / 10147 / 10146 | 8 (stable) |
| non-parallel control (unchanged) | 22317 / 22324 / 22329 | 8 (stable) |

Every phantom feature reads as new coverage, so the engine saved the input and mutated around it forever.
That is how a law with only **40 distinct cases** came to hold **2137 of 2820** corpus units — and, worse,
how schedule noise came to occupy the shared feature map that every *other* family's genuine coverage has
to compete for. It is not a decoder-weighting problem: every non-parallel shape stored 683 units for 633
distinct cases (1.08x), while the parallel plan stored 53x.

So the plan now starts that many real, coexisting threads sharing one immutable configuration instance and
hands the **evaluator** over in index order. That still exercises everything the law is about — run state
that is thread-affine, static mutable state, a configuration object that accumulates, a cache or budget
that outlives its run — because each observation happens on a different thread from the one before it.
What it deliberately no longer does *inside the fuzzing loop* is overlap two evaluations in time.
Simultaneous execution did not go away; it moved to `MetamorphicPhase3FamilyTests`, which runs
uninstrumented and can afford it, and which now rendezvouses its workers on a `Barrier` so they overlap on
purpose rather than by luck, across both entry-point classes, both execution orders, repeated A/B/A
rounds, mixed succeeding/failing runs, and cache/budget/diagnostic contamination.
* Still out of scope, as before: Unicode/UTF-16 fuzzing, parser edit-sequence fuzzing, source-size and
  module-download policy, and any exact Lean/C# operational-counter comparison.

### Adding a trusted template later

1. Add a `MetamorphicFamily` value and **append** a `MetamorphicFamilyDefinition` to
   `MetamorphicFamilyRegistry`. Never reorder or remove an entry: index 0 must stay the Phase 1
   family because version-zero payloads resolve there, and a family's index is its byte-0 value.
2. Add a template type next to the others that **constructs** both members and states the
   equivalence argument in its doc comment. Declare its appended dimensions in the registry
   entry; extend the byte layout rather than overloading an existing byte.
3. If a dimension's legal range depends on another (a builtin's suffix-variant count, a
   consumer's callback arity), reduce it in the family's `Normalize` — and make that reduction
   **idempotent**, or `Decode(Encode(p)) == p` breaks.
4. Declare the relations the construction actually justifies. Use an inequality whenever the
   implementation is *permitted* to do less (caching); exact equality is for pairs that are two
   spellings or two execution strategies of the same work (every strategy charges every budget
   identically — Q-09b); `ExactObservedWorkEqual` only where the repository already establishes
   that contract.
5. State the family's real preconditions in its validator. A rejected case is counted and
   reported by reason, never silently skipped and never a mismatch.
6. Add curated seeds and extend `MetamorphicPhase2FamilyTests` — its stratified sweep crosses
   each family's own dimensions exhaustively, so a new dimension is covered once the tables list
   it.

## UTF-16 fuzzing

`KATLANG_FUZZ_MODE=utf16` fuzzes **source text**, not programs: the lexer, the parser, parser
recovery, the front end, diagnostics, source spans, and line/column reporting, over UTF-16 that is
hard on purpose — isolated surrogates, combining marks, mixed line endings, zero-width format
characters, NUL, and Unicode separators that look like newlines and are not.

The goal is **not** to make difficult UTF-16 parse. Structured, deterministic rejection is a
perfectly good outcome — most of the space produces diagnostics, and that is the point. What must
never happen is an unexpected exception, an out-of-range or self-inconsistent span, a token that
disagrees with the source it came from, unbounded or position-stuck diagnostics, a non-deterministic
result, or a silently normalized code unit.

### Why the payload is not source bytes

The other three source-text targets decode fuzzer bytes as UTF-8. That cannot work here: **an
isolated surrogate has no UTF-8 form.** Any byte string handed to `Encoding.UTF8.GetString` comes
back as well-formed UTF-16, so the single most interesting input class in this phase would be
unreachable — and a seed stored as a source *file* would be rewritten to U+FFFD by git, an editor,
or `File.ReadAllText`, silently, with the seed still sitting there looking like it tested something.

So the payload selects code units explicitly. It picks a trusted source template, a named run of
code units, a placement, a line-ending encoding and an execution mode; two raw modes build the units
from the payload tail instead — one through a fixed alphabet of difficult units, one from literal
little-endian `ushort` pairs — so an arbitrary or unassigned code unit is still reachable.

```
byte 0  template          25 entries: identifier start/continue, property name, function name,
                          parameter name, number boundary, string literal, backslash in string,
                          unterminated string, line comment, comment at EOF, delimiter adjacency,
                          dotted call, spread, list literal, sequence literal, deconstruction,
                          collecting binding, callback body, conditional clause, multiline body,
                          recovery point, EOF boundary, plus the two raw modes
byte 1  placement         alone, after/before/around an ASCII letter, doubled, tripled, split by a
                          newline, split by punctuation, after a dot, before a spread, at end of source
byte 2  line endings      Lf, Crlf, LoneCr, Mixed, NoNewline, RepeatedBlankLines,
                          TrailingNewline, NoTrailingNewline
byte 3  execution         ParseSyntax, FrontEnd, EngineParse, StringBridge
byte 4  code-unit group   Basic, Latvian, BmpSymbols, Combining, Surrogates, Whitespace
byte 5  member            which entry of that group
byte 6  repeat            1..4 copies
byte 7  filler            which ASCII letter the adjacency placements use
byte 8+ raw tail          48 bytes, read ONLY by the two raw templates
```

Every field is taken modulo its table size, so **every** byte string decodes, including the empty
one. The bounded prefix is **56 bytes** — which is why campaigns run with `-MaxLen 56` rather than a
large round number: nothing past byte 55 can change a case, so a bigger limit only spends the
engine's effort on tails that cannot matter.

### The code-unit model

Source text is a sequence of UTF-16 **code units**, because that is what `string` indexing exposes
and what the lexer classifies. Nothing is normalized to NFC/NFD/NFKC/NFKD, nothing is converted to
scalar values or runes, and no ill-formed surrogate is replaced before the lexer sees it. The builder
assembles a `List<ushort>` and converts to a `string` exactly once, at the end.

The contract this target rests on — written down in `Utf16LexerContractTests`, and nowhere else:

| Question | Answer |
|---|---|
| What indexes a source position? | UTF-16 code units. Token `Position`/`Length` are code-unit offsets. |
| Line and column base | 1-based; a `SourceSpan` is **half-open** `[Start, End)` — its `End` is the first column after the covered text, so an end-of-input diagnostic is an empty span. |
| What do columns count? | UTF-16 code units — not scalars, not graphemes, not tab-expanded columns. |
| Surrogate pair | **Two** columns. Neither half is ever an identifier character (`char.IsLetter` is per code unit), so an astral letter lexes as two bad tokens. |
| Combining mark | Its own column, and not an identifier character. Precomposed and decomposed forms are different sources and stay different values. |
| Line break | `'\n'` **only**. |
| `'\r'` | Transparent: advances neither line nor column. A lone CR is *not* a line break — though it does end a string literal and a comment. |
| U+2028, U+2029, U+0085, VT, FF, NBSP | `char.IsWhiteSpace` is true, so they separate tokens and cost one column — but none starts a line. |
| U+200B, U+200D, U+FEFF | Category `Cf`, **not** whitespace: they become bad tokens. A BOM mid-file is a diagnostic, not trivia. |
| Non-ASCII letters | Identifier characters (Latvian, Greek, Cyrillic, ideographic, and letter-like symbols). |
| Non-ASCII decimal digits | Start a number token (`char.IsDigit` is true) that `Decimal128.TryParse` then rejects under the invariant culture. |
| String literals | Single quotes only (STR-03): **no escape sequences at all**; ended by `'`, `'\n'` or `'\r'`. A double quote outside a comment or a single-quoted string is NOT syntax: it is `UnsupportedDoubleQuotedString`, recovered as ONE `StringLiteral` token running to the next `\"` on the line, or to `'\n'`, `'\r'` or end of input, with nothing inside interpreted and exactly one diagnostic over the run. |
| Comments | `#` to `'\n'` or `'\r'`. There is no block-comment form. |

### Invariants

Everything the raw-parser and frontend layers already guarantee is checked by **calling** those
layers (`FuzzInvariants`, `FrontEndInvariants`) rather than restating their rules. What this target
adds is all about the code-unit model:

1. **Forward progress.** The token stream covers the source with strictly increasing offsets, every
   non-EOF token consumes at least one code unit, and the EOF token sits at exactly `source.Length`.
   A lexer that stalled on an isolated surrogate fails here rather than hanging.
2. **No token spans a line break.** Every scan terminates at `'\n'`/`'\r'`, which is precisely what
   makes `Column + Length` a sound end column.
3. **Location cross-check.** Each token's recorded `(Line, Column)` must equal the one recomputed
   from its offset by `SourceSpanValidator.LineColumnAt` — the lexer tracks them incrementally while
   scanning, this derives them from the source, and they must agree. One shared helper, one model,
   used by the raw, frontend and UTF-16 layers alike.
4. **Exact source slices.** Identifier, comment and string token text must be the exact source
   slice (minus `#` or the delimiters) — a string token is a single-quoted literal or the recovery
   token of a rejected double-quoted run, neither is ever decoded, and neither holds its own
   delimiter. This is what catches a normalization or a replacement character introduced anywhere
   on the path.
4a. **Rejected double quotes.** Every double-quoted run is one string token beside exactly one
   `UnsupportedDoubleQuotedString` diagnostic over the token's whole extent, in source order, and is
   never also an unterminated string literal (`Utf16Executor.CheckRejectedDoubleQuotedRuns`).
5. **Bounded diagnostics.** Total diagnostics are bounded linearly in source length, and the number
   sharing one `(line, column)` is bounded by `Parser.MaxNestingDepth`.
6. **Determinism and isolation.** A/A and A/B/A on every input, plus a reversed-order sweep in the
   deterministic tests.

Invariant violations and unexpected CLR exceptions both escape to the fuzzing engine with their
original type and stack. Nothing converts one into an ordinary diagnostic.

A note on that fifth bound, because it is the one that is easy to get wrong. Diagnostics stack at
one position when nested constructs are left open: `[[[[` reports "expected `]`" once per bracket,
all at end of file. Every code unit is consumed the whole time, so this is *not* a stalled recovery
loop, and a bound justified as "the parser must make progress" would be measuring the wrong thing.
An early version of this harness did exactly that, with a ceiling of 16 taken from templates that
never nest; a five-minute campaign refuted it in 14,090 executions. The bound is now one diagnostic
per open construct, and open constructs are capped by the parser's own nesting guard. Forward
progress is established separately and structurally, by the token invariants above.

### Relations

Four trusted relations, each with a named precondition. Where the contract deliberately differs
between two encodings, the relation pins the **divergence** — asserting equality there would be a
false relation, not a stronger test.

| Relation | Claim | Precondition |
|---|---|---|
| `cr-transparency` | LF and CRLF give identical tokens (kind, line, column, length, text), identical diagnostics, and an identical syntax tree. Offsets shift and are deliberately not compared. | The LF encoding contains no CR of the case's own. |
| `lone-cr-not-a-line-break` | Re-encoding every break as a lone CR collapses the source to one line: every token and every span stays on line 1. | Same, plus the source has a line break to re-encode. |
| `trailing-newline-neutral` | Appending a newline to a closed, diagnostic-free program leaves the syntax tree — spans included — unchanged. | The template is a closed program and the case parses cleanly. Never applied to unterminated constructs or a comment running to EOF. |
| `exact-string-preservation` | A valid single-quoted string literal reaches the evaluator as exactly the code units between the quotes, with `Length` counting code units. | A closed, diagnostic-free single-literal program whose content cannot end the literal. |

`cr-transparency` is a strong claim rather than a structural one *because* `'\r'` advances neither
line nor column and every token scan already stops at `'\n'`: inserting a CR immediately before each
LF cannot change any token's text, length, line or column. That is exactly why the relation compares
spans directly instead of neutralizing them first.

The string bridge is the only path in this target that evaluates anything, and it runs only for a
closed single-literal program. This is not general evaluator fuzzing.

### Seeds and replay

Seeds live in `dotnet/fuzz/KatLang.ParserFuzz/Utf16Testcases/seeds.txt` — pure ASCII, one reviewable line
per case:

```
template=string-literal bytes=06 00 00 03 04 05 00 00 units=004F ... D83D 0027 desc=isolated HIGH surrogate
```

`template` is redundant on purpose and is checked against the template the payload decodes to.
`units` is optional and, where present, pins the **exact** code-unit sequence in four-digit hex — the
round-trip guard for the seeds whose whole point is one difficult code unit. Malformed metadata is
reported, never silently accepted.

```bash
# replay every tracked seed; each case runs TWICE, so non-determinism is itself a failure
dotnet run --project dotnet/fuzz/KatLang.ParserFuzz -- utf16-replay dotnet/fuzz/KatLang.ParserFuzz/Utf16Testcases

# replay one payload straight from a report
dotnet run --project dotnet/fuzz/KatLang.ParserFuzz -- utf16-replay --payload "06 00 00 03 04 05 00 00"

# replay recorded crash/corpus artifacts, whose CONTENT is the raw payload
dotnet run --project dotnet/fuzz/KatLang.ParserFuzz -- utf16-replay --raw dotnet/fuzz/artifacts/crashes-utf16
```

Replay uses the same decoder, builder, executor and relations as the fuzzing loop, prints every
case's exact code units in hex, and treats "the given paths contain no seeds" as a failure rather
than a clean run.

### Running a campaign

```powershell
# Stage A - smoke. MaxLen is the decoder's bounded prefix, not a round number.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 `
  -Mode utf16 -MaxTotalTime 300 -MaxLen 56 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 50001 -FreshCorpus

# Stage B - focused, with a recorded engine seed so the run is reproducible.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 `
  -Mode utf16 -MaxTotalTime 1800 -MaxLen 56 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 50002 -FreshCorpus

# Stage C - independent confirmation: fresh corpus, same seeds, a DIFFERENT engine seed.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 `
  -Mode utf16 -MaxTotalTime 300 -MaxLen 56 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 50003 -FreshCorpus
```

Then replay the whole corpus **twice** and compare, exactly as for the metamorphic target. Retain a
finished corpus by renaming it (`artifacts/corpus-utf16-stageB`) before the next `-FreshCorpus` run;
`artifacts/` is gitignored and the script has no corpus-directory override.

Report `new_units_added` (new-unit **events**) separately from the final corpus size (**net**
growth): `REDUCE` replaces a unit in place, so the two never match and quoting one as the other
overstates coverage. And `cov:` in the libFuzzer log counts edges in the C++ driver shim, **not** in
`KatLang.dll` — the .NET signal is `ft:`.

### Triage

For every crash, invariant failure or non-deterministic replay: keep the raw payload, replay it
deterministically, record the reconstructed code units as four-digit hex, identify the template and
placement, minimize, and classify. Never substitute a printable character for a malformed code unit
to make a reproducer readable — report the code units.

| Class | First question |
|---|---|
| decoder / replay-encoding / template defect | Does the payload still rebuild the same code units? |
| invalid relation or invariant assumption | Does the precondition actually hold, and does the bound measure what it claims? |
| fingerprint defect | Do two genuinely different outcomes share a fingerprint? |
| parser forward-progress defect | Which token offset repeats, and what should have consumed it? |
| lexer / parser / frontend exception | Which code unit reaches which unguarded path? |
| out-of-range span / invalid line-column | Which coordinate convention was assumed, and which one holds? |
| CRLF accounting / lone-CR policy | Is a `'\r'` being counted as a column or as a line? |
| surrogate handling inconsistency | Is one path per-code-unit and another per-scalar? |
| unintended normalization | Where did the code units stop being the source's? |
| string-literal preservation defect | Do the literal's units survive to the evaluated value? |
| diagnostic non-determinism / state isolation | Does A/B/A reproduce it? |

A production fix must preserve or explicitly document the index base, endpoint convention, code-unit
indexing, line/column convention, CRLF treatment, EOF span behaviour and recovery-node span
behaviour. A coordinate-policy change is a design decision to report, not something to apply in
passing — and normalizing source text is never a blanket fix.

### Current limitations

* Only the templates and code-unit tables above are generated. The raw modes reach arbitrary code
  units but not arbitrary *structure*, so deeply nested or very long shapes arrive only by mutation.
* Evaluation is limited to the string bridge. This is not evaluator fuzzing.
* The UTF-16 frontend modes reuse the offline module checks when the generated source contains a
  load directive. The templates focus on code units. The frontend corpus supplies the module cases.
* Editor-tooling surfaces (`dotnet/src/KatLang/Semantics/`) are covered by their own target — see
  [Editor-tooling fuzzing](#editor-tooling-fuzzing).
* The `Unexpected character` diagnostic embeds the offending code unit verbatim, so for an isolated
  surrogate the message string is itself ill-formed UTF-16. Faithful in memory, and U+FFFD at any
  UTF-8 boundary downstream. Pinned by a contract test; changing it is a diagnostic-surface decision,
  not a fuzzing one.

## Editor-tooling fuzzing

`KATLANG_FUZZ_MODE=editor` (source: `KatLang.ParserFuzz/Editor/`).

### What it is

The editor target fuzzes the **semantic model** editor tooling in `dotnet/src/KatLang/Semantics/`
(`SemanticModelBuilder` / `SemanticModel`) — the layer KatLangWeb builds classification, hover,
symbol lookup, go-to-definition, document-symbol and signature data from. It proves that editor
tooling, over arbitrary and malformed source: never crashes; stays deterministic; returns only valid
UTF-16 source ranges; agrees with the real lexer/parser/front end; never invents a symbol; never
leaks a synthetic helper; keeps comments and strings out of identifier classification; resolves
dotted and ordinary calls to the same callable; and remains isolated across requests and small edits.
A structured "no result", an ordinary diagnostic, or a model over an unavailable module (an unresolved
`load`, whose names the model classifies as indeterminate) is a good outcome; an unexpected exception, an out-of-range or self-inconsistent span, a resolution to a
differently named or non-existent symbol, or a non-deterministic result is a defect.

### Registered surfaces (only what exists)

The whole model is built and every core invariant is checked for every case; the surface dimension
selects which query is driven and which observation the fingerprint records. Only surfaces that
actually exist are registered:

| Surface | Driven query |
|---|---|
| classification | `IdentifierResolutions` — classification + occurrence kind per identifier |
| position resolution (hover) | `FindResolutionAt(line, column)` |
| property/signature at position | `FindPropertyAt(line, column)` + `PropertyInfo.Signatures` |
| symbol lookup | `FindResolutions` / `FindDeclarations` / `FindProperties` |
| navigation (go-to-definition) | `IdentifierResolution.ResolvedDeclaration` |
| document symbols / outline | `Declarations` + `PropertyInfos` |
| signature metadata | `PropertyInfo.Signatures` / `GetParameters` |

**Unsupported and therefore not modelled:** there is no completion provider, no active-parameter
signature-help service, and no incremental parser in the repository. Cases that would exercise those
use the nearest real surface instead; the harness invents no product feature to raise coverage.

### Case model, UTF-16 and cursor/edit coordinates

The payload is **not** source text: a frozen 13-byte payload selects a template, a UTF-16 code-unit
group and member to inject into its hole (reusing the Phase 5 UTF-16 tables so isolated surrogates
stay representable), a placement, a line-ending encoding, an execution mode, a cursor placement, and
a bounded edit. Nothing grows with an encoded integer; bytes past the prefix are ignored.

* **Source** is exact UTF-16 code units (`ImmutableArray<ushort>`), built once to a `string`.
* **Coordinates.** `SourceSpan` is 1-based, half-open (`End` exclusive), columns in UTF-16 code units, `\n`-only
  line breaks with `\r` transparent — the same model the shared `SourceSpanValidator` enforces. The
  cursor is stored as an exact UTF-16 offset for replay and converted to (line, column) for the query
  through that one model; an out-of-range `PastEndOfFile` cursor deliberately queries past the last
  line, whose documented contract is a `null` resolution.
* **Edits** transform the exact code units (insert/delete/replace, add/remove dot/comma/delimiter,
  add/remove one star of the supply marker, LF↔CRLF, complete/break string, token-based rename), and
  the tooling is re-run from a **fresh
  request** on the edited source. There is no incremental editor API in the repository, so the target
  exercises full rebuild after each edit; a fresh request on the *original* source after the edited
  one is processed must reproduce the original result exactly (no stale-source leak).

### Oracles

Layered, and Lean is deliberately not among them:

* **Lexer** — token spans and (line, column), and comment/string token regions the classifier must
  not overlap (the recovery token of a rejected double-quoted run included: nothing inside it is code).
* **Parser / front end** — the AST the model is built from; the model must not invent an occurrence,
  and every occurrence's source slice must equal its reported name.
* **Runtime metadata** — `BuiltinRegistry` supplies the allowed builtin names and fixed-arity plain
  parameter counts; the harness re-declares no arity.
* **Lean** — **not used.** Editor tooling makes no claim about representable KatLang *value*
  semantics; completion, hover, cursors, spans, recovery, and ordering are not modelled in Lean.

### Metamorphic relations and their preconditions

Compared on a span-free **shape signature** (the sorted set of
`(occurrence kind, classification, name, resolved-declaration name)` tuples), so a transform that
legitimately shifts offsets is compared on structure:

* **whitespace-neutral** — duplicating a space that sits strictly between two tokens cannot change
  resolution structure. Skipped when there is no such inter-token space.
* **line-ending-neutral** — LF and CRLF encodings of one assembled source resolve identically.
  Skipped when the source supplies its own `\r` or has no line break.
* **rename** — renaming every occurrence of a uniquely-scoped user symbol to a fresh name reproduces
  the structure with the name mapped, and the old name vanishes. Skipped without a clean model or a
  suitable symbol.
* **unrelated-declaration** — appending a fresh non-shadowing declaration leaves every existing
  symbol's resolution unchanged. Skipped without a clean model.
* **dotted-ordinary** — `F(A, …)` and `A.F(…)` resolve to the same callable declaration (`A.F(B)`
  means `F(A, B)`, receiver as one leading argument boundary). Only on the dotted/ordinary template.

### Synthetic-symbol, list/sequence/collecting-binding and dotted-call policy

Synthetic implementation names (deconstruction `$deconstruct$N` helpers and anything with `$`, all
declaration-span-free) must never surface as an occurrence, declaration, property, hover, or outline
symbol. The list/sequence/collecting-binding and spread distinctions are inherited from the elaborated AST the
model projects and are recorded as a fingerprint dimension; the model reports the receiver of a
dotted call as one leading argument boundary, never a spread.

### Replay and seeds

```powershell
# replay every curated seed; each case runs twice, so non-determinism is itself a failure
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- editor-replay dotnet\fuzz\KatLang.ParserFuzz\EditorTestcases

# replay one payload straight from a mismatch report
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- editor-replay --payload 0E010000000000060000000000

# replay recorded crash/corpus artifacts, whose CONTENT is the raw payload
dotnet run --project dotnet\fuzz\KatLang.ParserFuzz -- editor-replay --raw dotnet\fuzz\artifacts\crashes-editor
```

`EditorTestcases/seeds.txt` is the tracked corpus. Like the metamorphic and UTF-16 seeds it stores a
**template payload**, not source text — `template=<id> bytes=<hex> desc=<note>` — and the declared
template is checked against the one the payload decodes to. `editor-seeds OUTDIR MANIFEST`
materializes the raw payloads as a libFuzzer seed corpus.

### Running a campaign

```powershell
# Stage A - smoke. MaxLen is a small multiple of the 13-byte decoder prefix, not a round number.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 `
  -Mode editor -MaxTotalTime 300 -MaxLen 64 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 70001 -FreshCorpus

# Stage B - focused, with a recorded engine seed so the run is reproducible.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 `
  -Mode editor -MaxTotalTime 1800 -MaxLen 64 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 70002 -FreshCorpus

# Stage C - independent confirmation: fresh corpus, same seeds, a DIFFERENT engine seed.
powershell -ExecutionPolicy Bypass -File scripts\fuzz-parser.ps1 `
  -Mode editor -MaxTotalTime 300 -MaxLen 64 -Timeout 5 -RssLimitMb 2048 -FuzzerSeed 70003 -FreshCorpus
```

Retain a finished corpus by renaming it (`artifacts/corpus-editor-stageB`) before the next
`-FreshCorpus` run; `artifacts/` is gitignored. Replay the whole corpus **twice** and compare, as for
the other targets. As always, `cov:` in the libFuzzer log counts the C++ driver's edges, **not**
`KatLang.dll`; the .NET signal is `ft:`, and new-unit **events** are not the same as **net** corpus
growth.

### Triage

For every crash, invariant failure or non-deterministic replay: keep the raw payload, replay it
deterministically, record the reconstructed code units as hex, identify the template, surface, cursor
and edit, minimize, and classify as exactly one of — decoder / edit-application / replay defect;
invalid relation; semantic-oracle defect; fingerprint defect; span-validation defect; stale-source
leak; scope leak; synthetic-symbol leak; classification / hover / navigation / document-symbol /
diagnostic-conversion defect; dotted-call disagreement; builtin-metadata drift; list/sequence/collecting-binding
documentation drift; UTF-16 coordinate defect; parser-recovery interaction; unexpected CLR exception.
A structured "no result" is never a finding, and broadening a "no result" to silence a mismatch is
never a legitimate fix.

## Grammar-aware semantic testing (SEM-2B)

### What it is

A bounded, deterministic layer that GENERATES meaningful combinations of current KatLang features,
runs each through a small matrix of shared execution profiles, and judges the results against
expectations the generator CONSTRUCTED — never against a preliminary run of the implementation.
It is not a libFuzzer target: there is no byte decoder, and its only search loop is the bounded,
deterministic `semantic-campaign` over seeded recipe ids (§ Campaigns). It reuses SEM-2A's
observer and comparator, the Phase 3 surface adapters and evidence, and the symbol-addressed
structural model.

### Where it lives

| Piece | File |
|---|---|
| Grammar model (symbols, scopes, renderer; SEM-2B adds dot edges, postfix selection, list literals, fixed-name primitives, binary operators, META parameters and list patterns; the tick block adds symbol-addressed member reads, `MExpr.MemberRead`) | `dotnet/tests/KatLang.Tests/StructuralFuzz/StructuralModel.cs` (linked into this project) |
| Productions (8 families), contexts, invalid productions | `Semantic/SemanticGrammar.cs` |
| The named tick block (`sys/tick/<group>/<shape>`): its shapes, rules and rejected readings | `Semantic/SemanticTickShapes.cs` |
| The wide nested-pattern production of `seed-nested-wide` | `Semantic/SemanticNestedWide.cs` |
| The wider nested-pattern production of `seed-nested-wider` and its reference binder | `Semantic/SemanticNestedWider.cs` |
| Case model, kinds, intended paths, expectation | `Semantic/SemanticCase.cs` |
| Fixed corpus: systematic + seeded tiers, composition, transformations, profile selection, durable ids | `Semantic/SemanticCorpus.cs` |
| Profile matrix and declared comparisons | `Semantic/SemanticProfiles.cs` over `Metamorphic/MetamorphicSurfaces.cs` |
| Deterministic host operations, suspension gate, cancellation schedule | `Metamorphic/MetamorphicHostFixture.cs` |
| The ONE judging pipeline (front end, anchors, evidence, parity, relations) | `Semantic/SemanticRunner.cs` |
| Coverage accounting and floors | `Semantic/SemanticCoverage.cs` |
| `kl-sem2b-case` v1 descriptors and result documents | `Semantic/SemanticDescriptor.cs` |
| Replay, export, corpus, worker and batch-worker commands | `Semantic/SemanticReplay.cs` |
| Bounded child-process supervision, single cases and batches | `Semantic/SemanticSupervisor.cs` |
| Choice-tree enumeration of the finite recipes (exhaustive campaigns) | `Semantic/SemanticExhaustive.cs` |
| Per-id case builders, recording/replaying choosers, generation spans, the reducer, `kl-sem2b-reduction` records (SEM-2C) | `Semantic/SemanticReduction.cs` |
| The bounded seeded or exhaustive `semantic-campaign` and its `kl-sem2c-campaign` summary (SEM-2C) | `Semantic/SemanticCampaign.cs` |
| Batch-only classification, persisted batch reproducers, sequence reduction and `semantic-batch-replay` | `Semantic/SemanticBatchReproduction.cs` |
| Tests | `dotnet/tests/KatLang.Tests/SemanticTesting/` |

### Case kinds

1. **Valid success** — must pass the real front end with NO diagnostic (`Parser.Parse` with the host
   operations in scope) before any evaluator assertion, then produce the constructed value, root
   emitted count and exact host-event sequence.
2. **Valid runtime failure** — clean front end, then the constructed innermost error kind (where the
   surface projects structured errors; the engine surfaces must report an EVALUATION-stage failure),
   with exactly the effects that precede it.
3. **Invalid front end** — one named production (`meta-on-collector` → `InvalidMetaParameter`,
   `duplicate-property` → `DuplicateProperty` in the SYNTAX phase; `parameter-property-collision` →
   `ParameterPropertyCollision`, `closed-parameter-list` → `UndeclaredIdentifier` in the ELABORATION
   phase) added to an otherwise valid generated program. The phase is `syntax` when the raw parser
   (`Parser.ParseSyntax`) already reports the code, `elaboration` when only `Parser.Parse` does. The
   evaluator surfaces must refuse the source and no host effect may run.

An unexpected front-end rejection or runtime outcome is never discarded: it is a failing verdict
(`FrontEndUnexpected`, `Mismatch`, …) to classify as a generator, adapter or engine defect.

### Families and interactions

`meta` (META capture through direct, alias and ORDINARY-forwarding routes; `R.Arguments` count,
selection, cell-preserving spread into a picker, `Invoke()`, fresh `R.Algorithm(...)`, rebuilt
`R.Algorithm(R.Arguments*)`; collecting targets with spread supplies; the documented refusals),
`collect` (prefix/suffix collectors; literal, spread, empty-spread and forwarded supplies; the
collected list value; sequence and list patterns; cardinality before demand), `alias` (static alias
chains, nested owners activated repeatedly, shadowing by name, runtime-target aliases, per-activation
property state), `cache` (every CACHE-PUB-1 read/call order, one supplied cell reused or forwarded,
separate activations), `select` (single, multiple, empty selection, list receivers, spread of selected
values, demanded selectors, § (E) precedence), `loop` (planned `repeat`/`while`, zero iterations,
steps the planner declines, a host call inside a planned loop, META loops over a rebuilt projection,
the documented refusals and flag type), `failure` (operand order between two failures, dead failing
arguments and branches, cardinality before demand, the first failing list element), `async` (waited
cells, waited properties, ordered waits, a META view over waited arguments, a failure after a wait).
The bounded nested-pattern production composes exact-list and sequence patterns in both orders,
with a collecting inner binder, successful and wrong-inner-kind outcomes, host effects and nested
consumer contexts. Its additional seeded identities are `sem2b/v2/seed-nested/<hex>/<index>`;
existing `seed/<hex>/<index>` recipes retain their sources and expectations.

The WIDE nested-pattern production (`Semantic/SemanticNestedWide.cs`, recipe `seed-nested-wide`,
ids `sem2b/v2/seed-nested-wide/<hex>/<index>`) writes one definition per program in six shapes:
`pattern` (a pattern group as level 1, `F(((a, b), z))`), `parameters` (the explicit parameter list
as level 1, `F(z, (a, b), *s)`, the structural argument first or last), `clauses` (a family of two
clauses sharing the head name, differing at the deepest level by kind, item count or a literal head,
optionally a catch-all; the data selects the first, the second or neither), `deconstruct-result`
(`p, *q = F(…)` over a sequence-valued body, or `p, q = …`, which cannot bind it) and
`deconstruct-collector` (the body opens `{ p, *q = rest … }` over the inner collector, which may be
empty), plus `refusal`. Every head has two or three levels of list or sequence groups; the outer and
the inner level may collect (no, or two, collected items); every group is written in one of three
extents — tight `(a, b)`, padded `( a , b )` or one item per line — and a family's second clause takes
the next extent. Leaves are `trace`/`wait`, alternating in source order. The expectation follows the
call-by-need laws, computed by a reference evaluation of the written data: cardinality is checked
before any argument runs (NEED-05); a structural pattern demands its argument's value (NEED-04) — a
written sequence evaluates its items in source order, a written list defers its elements, each run
when it is first read (lazy collections, issue #204) — and inspects it level by level (kind, count,
then the items in written order: a nested level and a literal read their position, a name and a
collector bind theirs unread); a plain parameter waits for the body, and a collected slice read only
by `count` never runs, while the first read of `p` in `p, *q = rest` demands the collector's value and
so runs every collected item in order (NEED-07); a family's clauses are tried in order against one
argument cell, so what a refused clause read stays read; the body's list of names is read when the
result is — for a root row, when the run's assembled output is read. Runtime failures
are a scalar or the other kind where a structure is expected (`TypeMismatch`), one item too many at a
level without a collector, one argument too many and a deconstruction that cannot bind
(`ArityMismatch`), and a family no clause of which matches (`NoMatchingBranch`). The four intended
refusals (`InvalidFrontEnd`, base member only) are a clause that collects directly among its
family's call arguments beside another (`InvalidCollectingBinding`; its inner level collects too,
which is valid inside a pattern), two clauses of one structure in different extents
(`DuplicateBranchPattern`), a one-item sequence group around the inner structure
(`SingletonSequencePattern`) and a two-parameter clause beside a one-parameter one
(`BranchArityMismatch`), all reported by the parser (syntax phase). The recipe uses only named picks,
so it is finite: 26,064 distinct programs (7,776 `pattern`, 7,776 `parameters`, 5,184 `clauses`,
4,032 `deconstruct-result`, 1,152 `deconstruct-collector`, 144 refusals), each in one of the eight
consumer contexts (refusals bare). The structural model gains `MPattern.Structure.Layout` and
`MPattern.ParameterList` for it; every earlier production renders byte-identically.

The WIDER nested-pattern production (`Semantic/SemanticNestedWider.cs`, recipe `seed-nested-wider`,
ids `sem2b/v2/seed-nested-wider/<hex>/<index>`) writes what the wide one does not, in five shapes, each
in one of the eight consumer contexts. `placement`: a two- or three-level pattern whose levels collect
by any subset — the third level included — each collector placed first, in the middle or last (one
choice, rotated per level), with two or no collected items, an extra item at the deepest
non-collecting level or the deepest level's last item missing. `repeated`: one name written twice in
nested positions (the deepest head and the outer tail, the deepest tail and its parent's tail, or the
deepest head and tail; NEED-04's repeated names, ALIAS-UNIFY-1) with equal or unequal data,
as a single pattern, a parameter list (the plain repeated parameter demands its own value) and a
clause family with a catch-all (written with fixed levels only). `spread`: one level's data written through a
spread — the whole level `((items)*)`, a leading pair `((i0, i1)*, …)` or an inserted `()*` — optionally
with one item more inside the spread. `meta-head`: `F(meta m, (…), t)` or `F((…), t, meta m)` whose
body counts `m.Arguments`, invokes `m` or ignores it, with a refused (non-call) META argument or a
scalar where the deepest structure is expected. `meta-target`: `r = Cap(T(data))` over a nested head
`T`, then two operations among `r.Arguments.count`, `r.Invoke()`, a fresh `r.Algorithm(…)` and the
rebuilt `r.Algorithm(r.Arguments*)`, optionally followed by a fresh call whose deepest structure is a
scalar. The expectation is computed by a reference binder over the written data: a structural pattern
demands its argument's value (NEED-04) — a written sequence evaluates its items in source order, a
written list defers its ordinary elements (each a cell, run when first read) and evaluates only its
spread operands (lazy collections, issue #204); a name binds its position unread, a collector takes
its positions unread, and a repeated name compares whole values, the first occurrence's and then its
own; spreads are spliced in place and a sequence of exactly one item is that item; a level checks its kind (`TypeMismatch`), then its
count (`ArityMismatch`), then its items left to right, depth first; a repeated name that differs is
`BadArity` (a non-match in a family); a parameter list binds in written order — a structural
parameter whole, a repeated plain parameter its own value, a META parameter by inert capture (a value
is `NotAnAlgorithm`), a plain parameter at the body; a captured call's cells run at most once. Every
program parses cleanly (no intended refusal). The recipe is finite: 8,464 distinct programs, one per
choice sequence (2,432 `placement`, 960 `repeated`, 1,872 `spread`, 1,152 `meta-head`, 2,048
`meta-target`). The structural model gains `MPattern.Repeat` (a later occurrence of a written name)
and `MPattern.Meta` (a META parameter in a parameter-list head); every earlier production renders
byte-identically.

The 34 cases in `sem2b/v2/sys/path/<Path>/<shape>` (`SemanticCorpus.PathVariants`, following
the original systematic cases) widen the thin optimizer loop paths. Each case is the `loop`
production with its kind, fallback shape, count, `wait`/`trace` choice and `repeat` spelling forced
by `SemanticChooser.Forcing` (every other dimension is the ordinary systematic chooser's), placed
bare, in a list, property, cached double read, wrapper call, live `if` or brace scope, or beside one
successful non-loop fragment: `LoopShortCircuit` — zero-count `repeat` in both spellings and over a
clause-family, collecting or traced step that never runs (`ZeroIterationRepeat`; a `while` always
projects its step and consults the optimizer, so no `while` form reaches the short circuit);
`LoopFallback` — both declined step shapes at every count 1–4; `GenericInsideOptimizedLoop` —
traced and waited steps at every count 1–4. `SemanticPathCoverageTests` pins a digest of every
pre-existing case (sources, expectation, paths, profiles), checks that the block adds only
`sys/path/` ids, and requires every claim of a path case to be admitted on evidence.

The named tick block `sem2b/v2/sys/tick/<group>/<shape>` (`Semantic/SemanticTickShapes.cs`,
appended after the path block) adds the productions § 7 of the 2026-11-20 C#/Lean differential bug
hunt found uncovered: 23 fixed programs, each observed through `tick()`. The run's one counter is
genuine language state that Lean models, and its values are part of the RESULT. The identity-prelude
member carries the order of successful tick computations into its Lean guard. The C# host fixture
records `trace:x` or `wait:x` and returns `x`; the identity prelude returns `x` in Lean.
Each successful tick fragment ends its row with a count control. A partner fragment can also log an event. A fault
shape wraps its ticks in `trace(…)`: the C# event log pins what ran before the fault, and Lean sees
the error kind. Each shape also constructs the expectation of one NAMED REJECTED READING over the
same program. `SemanticTickShapeTests` requires that expectation to differ from the intended one, and
`sync-generic`, `sync-optimized` and `async-twin` must each reject it. Fault shapes take no partner
fragment, whose `trace(d)` values would collide with the traced ticks.

| Id (`sys/tick/…`) | Rule (expectation) | Intended result (Lean and C#) | C# host events / paths | Rejected reading |
| --- | --- | --- | --- | --- |
| `callback/map` (property-double) | a mapped position reads its source position, then runs its transform, position by position | `[[12, 34], 5]` | — / CacheHit | the former eager map (collection first, then the transforms): `[[13, 24], 5]` |
| `callback/filter` (if-false) | predicate per element, first to last | `[[2, 5], 4]` | — / DeadComputationUntouched | last to first: `[[5], 4]` |
| `callback/reduce` (wrapper) | collection, then initial once, then each step's result, left to right | `[17, 6]` | — | nested-call unfolding: `[15, 6]` |
| `callback/map-fault` | a failing transform ends the run | `DivByZero` | `trace:1, trace:2` / FirstFailureStops | every transform runs: adds `trace:3` |
| `loop/repeat-rows` | one round: rows left to right, each original cell at its first use | `[(12, 34), 5]` | — / GenericInsideOptimizedLoop | arguments run before the round: `(13, 24)` |
| `loop/repeat-rows-crossed` | the same with the rows reading the cells crossed | `[(12, 34), 5]` (same) | — / GenericInsideOptimizedLoop | `(23, 14)` (differs) |
| `loop/while-flag-first` (list) | flag first, transition after a true flag | `[2, 4]` | — / GenericInsideOptimizedLoop | step-first order: `[1, 5]` |
| `loop/while-dead-transition` (meta partner first) | a false first flag forms no transition row | `[0, 1]` | partner's `trace:1` / OptimizedLoop | transition first: `[0, 2]` |
| `loop/while-fault` | a failing flag ends the loop before its round's transition | `DivByZero` | `trace:1..3` / GenericInsideOptimizedLoop, FirstFailureStops | step-first: success `1`, `trace:1..4` |
| `select/receiver-first` (cache partner first) | selection over a written list reads only the selected positions, each right after its selector | `[(2, 4), 5]` | partner's `wait:1` / AsyncSuspension (the partner's) | the former eager receiver (every element first): `[(2, 3), 6]` |
| `select/spread-formation` (brace) | spread selectors run during formation | `[(13, 12, 13), 4]` | — | written order: `[(11, 13, 14), 4]` |
| `select/retained` | a retained collector demands only the selected cell | `[(1, 1), 2]` | — | whole list: `[(2, 2), 4]` |
| `select/eager-result` | a call result is eager | `[(2, 2), 4]` | — | selected argument only: `[(1, 1), 2]` |
| `select/reject` | an out-of-range selector stops the selection | `BadIndex` | `trace:1` / FirstFailureStops | all selectors first: adds `trace:2` |
| `member/transparent` | `A = Lib`: `A.M` is `Lib.M`, one entry | `[1, 1, 2]` | — / CacheHit | an entry per reference: `[1, 2, 3]` |
| `member/carrier` | `C = { M = … ⏎ Lib }` keeps its own `M` | `[1, 2, 3]` | — | the target's member: `[1, 1, 2]` |
| `member/transparent-chain` (select partner after) | `B = A = Lib`: one entry through the chain | `[1, 1, 1, 2]` | — / CacheHit | an entry per link: `[1, 2, 3, 4]` |
| `member/passed` (if-true) | a passed reference is its target, a passed carrier keeps its members | `[1, 2, 1, 3]` | — / CacheHit, DeadComputationUntouched | carrier transports its target: `[1, 1, 1, 2]` |
| `owners/inner-local` | `Inner`'s local per inner activation | `[[111, 212], [321, 422], 5]` | — | per outer activation |
| `owners/outer-local` | `Outer`'s local per outer activation | `[[111, 112], [221, 222], 3]` | — / CacheHit | per inner activation |
| `owners/inner-local-same-args` | each `Inner(1)` gets fresh state inside the same outer call | `[[111, 211], [311, 411], 5]` | — | sharing within an outer call gives `[[111, 111], [211, 211], 3]` |
| `owners/outer-local-same-args` | each `Outer(1)` gets fresh state, shared by its two inner calls | `[[111, 111], [211, 211], 3]` | — / CacheHit | sharing across outer calls gives `[[111, 111], [111, 111], 2]` |
| `owners/chain` (property) | each owner's local lives for its own activation | `[[13, 15], [47, 50], 7]` | — / CacheHit | inner local shared per outer activation |

The values list the shape's own row; contexts and partner fragments wrap or precede it as
everywhere else. Five variant pairs differ in one construct. For a mirror pair, the rejected reading
of each shape is the other shape's rule: transparent/carrier, retained/eager-result and
inner-/outer-local. The loop pair observes the same state, while the rejected reading tells its
members apart. The equal-argument owner pair contrasts the two owners. The tick shapes draw no
chooser decision. Each base runs sync-generic, sync-optimized, async-twin, the public sync engine
and the optimized rerun; six also run the public async engine under the existing profile rule.
All 23 have `alpha-rename`, and the 11 cases whose root has two or more declarations also run
`declaration-reorder`. The new `RequiredInteractions`
pairs (`tick-order` × callback, loop, select and failure; `member-read` × transparent-reference and
carrier; `nested-owner` × `activation-state`) are coverage floors. `SemanticTickShapeTests` pins the
block's ids and digest, the evidence admission of every claim, the controls, the pairs, the
Lean/C# observation split and the member-read model node.

| Fixed-corpus observation | Before the tick block | With the tick block |
| --- | ---: | ---: |
| Accepted cases (valid / invalid) | 273 (264 / 9) | 296 (287 / 9) |
| Profile runs, including transformations | 1,752 | 1,907 |
| Evidence-backed claims admitted / rejected | 182 / 0 | 195 / 0 |
| GenericInsideOptimizedLoop / OptimizedLoop | 13 / 13 | 17 / 14 |
| CacheHit / AsyncSuspension | 39 / 83 | 46 / 84 |
| FirstFailureStops / DeadComputationUntouched | 20 / 75 | 23 / 77 |
| Alpha-rename / declaration-reorder relations | 264 / 150 | 287 / 161 |

Loop paths, cache hits and the partner's suspension use runner diagnostics. FirstFailureStops
and DeadComputationUntouched use the exact outcome and host-event anchors.

Rejected or unsupported, and not generated. A carrier member MISS (`C = { N = 0 ⏎ Lib }`, `C.M`)
takes the ordinary fallback `M(C)`. With no visible `M`, that name is the program's own implicit
parameter, so the run is refused before any row ("expected 1 argument, got 0") and observes no
member route. A non-integer quotient is a known model difference, not a differential: Lean's core
numbers are integers and its `/` truncates (`lean/KatLang.lean`, the `.div` arm). Every tick-shape
division is therefore exact or by zero. A draft `loop/while-fault` flag `1 / (3 - t)` was `0.5 > 0`
in C# and `0 > 0` in Lean; its Lean guard refused it, and the shape now uses `2 / (3 - t)`. A tick
shape composed beside another tick shape would shift its numbers, so each case holds one tick
fragment. Only the existing cache partner supplies a wait. Cancellation, concurrent demands and
seeded tick shapes are outside this block. Planned loop TEMPS (local properties of a step) are left to the
separately tracked planned-temp generator.

Contexts wrap a row in a list, a live or dead `if` branch, a property, a cached double read, a wrapper
call or a brace scope. `SemanticCorpus.RequiredInteractions` names the feature pairs that must have
an accepted case; `SelectedPairs`/`SelectedTriples` add explicit cross-family compositions.

### Profiles, facets and comparisons

| Profile | Surface | Notes |
|---|---|---|
| `sync-generic` | `evaluator-run-counted-observed` | both optimizers off; counters, optimizer and cache evidence |
| `sync-optimized` | `evaluator-run-counted-observed` | both optimizers on |
| `async-twin` | `evaluator-run-counted-observed-async` | async-capable cache forces the twin; gated host witnesses every suspension |
| `engine-run` | `engine-run` | public `KatLangEngine.Run` (production optimizer default) |
| `engine-run-async` | `engine-run-async` | public `KatLangEngine.RunAsync`, gated host |
| `sync-optimized-rerun` | `evaluator-run-counted-observed` | after an unrelated run through the same immutable limits instance |
| `async-twin-cancel-1`, `engine-run-async-cancel-1` | async surfaces | cancelled at the first witnessed suspension (cancellation fixtures only) |

Every valid case runs the first three; systematic cases and a deterministic subset of seeded cases
add the engine and re-run profiles; every case with a `wait` adds `engine-run-async`. Declared
comparisons (`SemanticProfiles.Pairs`): generic ~ optimized under `SameStructuredOutcome` +
`ExactObservedWorkEqual` (strategy-neutral budgets, Q-09b); optimized ~ async twin, optimized ~
engine and engine ~ engine-async under `SameStructuredOutcome` with no operational claim; optimized ~
re-run under `IndependentRunStable` + `IdenticalWork`. All use the strict same-source error policy and
compare only the facets BOTH surfaces declare; host events must be identical everywhere.

**Unsupported combinations (never reported as covered):** the twin pins both optimizers off, so
there is no asynchronous optimized profile and its optimizer flag is recorded as `twin`; the engine
entry points take no optimizer switch, so they are never "optimizer disabled"; the async-capable
cache keeps no statistics, so asynchronous profiles claim no cache evidence; the engine's public
error keeps no structured `EvalError`, so engine profiles compare outcome, failure STAGE, value,
count, atoms and rendering, never error kinds. A gated host on a synchronous surface is refused.

Each execution gets a fresh parse, budget, property cache and host fixture; only the immutable
limits instance (production defaults) is shared. Descriptors record every effective limit,
including hard ceilings and the loop-nesting limit (`loopNesting:1024`, Q-39), so changing a default
is detected as execution-contract drift. A descriptor recorded before the loop-nesting entry existed
is refused the same way rather than replayed under a limit it does not name; the checked-in ones were
re-exported with `semantic-export … --run`, which changed nothing but that entry and the provenance.
Generated programs draw no random numbers
(`runtimeRandomSeed` is recorded as `null`).

### Relations and anchors

Same-source profile parity is the primary relation. Two transformations are generated for every
valid case and run under `sync-optimized`: `alpha-rename` (every declaration renamed BY NAME, so
deliberate shadow pairs keep sharing a name, with the binding graph re-validated) and
`declaration-reorder` (root declarations reversed; declarations of one scope are order-independent).
Both must satisfy the SAME constructed anchors and equal the base under `SemanticEqual` with the
normalized error policy and no operational claim. No inlining, materialization or alias-expansion
rewrite is assumed to preserve semantics.

Anchors are independent of the implementation: constructed values (`kl-struct-v1` identity plus
`Result.ValueComparer`), the root emitted count, the constructed error kind or diagnostic and phase,
and EXACT host-event sequences — which is what distinguishes lazy transport from eager evaluation, a
fresh invocation from a memoized VALUE, a dead failure from a demanded one, and "no later effect"
after a terminal failure. A uniformly wrong implementation passes every parity and still fails the
anchor on every structure-projecting run (pinned by `UniformlyWrongImplementation_IsCaughtByTheIndependentAnchor`).

### Per-case Lean guards (identity-prelude members)

`dotnet/tests/KatLang.Tests/SemanticTesting/SemanticGeneratedLeanArtifactTests.cs` generates
`lean/CoreTests/SemanticGeneratedCases.lean` (imported by the canonical `CoreTests` target) with one
`#guard` per VALID case of `SemanticCorpus.All()`; the invalid front-end cases are excluded by kind
and the exact-id exclusion map is empty. Lean models no host operations, so for each case the test
builds an IDENTITY-PRELUDE member: the base source with `trace(x) = x` and `wait(x) = x` prepended
(both operations return their argument; the test fails if the host fixture is not exactly
`trace`/`wait` or if a source declares either name). It checks that the member parses cleanly,
that `Evaluator.RunCounted` gives the constructed value and emitted count (or the constructed error
kind) and that the shared neutral observation is the expected one, then encodes its real elaborated
AST with the fail-loud `LeanAstEncoder` and pins that observation (plus the Q-67 `errorObs` payload
where shared). The member is built only in that test: it is not a `SemanticCase.Members` entry, so
descriptors and replay are unchanged.

The case's own transformation members are guarded too: `alpha-rename` for every valid case and
`declaration-reorder` whenever the root has two or more declarations (287 + 161 = 448 members over
287 cases since the tick block; 264 + 150 = 414 over 264 before it). Each gets the same identity prelude and the same checks, plus the SEM-2B runner's
member relation exactly as `SemanticRunner.Run` applies it — SemanticEqual to the base under the
`Normalized` error policy, which on the neutral observation is equality of the `ok raw=… n=…` or
`err <kind>` text — and its `#guard obs` pins the BASE member's neutral text, so Lean checks the
relation as well. A member's `errorObs` guard pins its own C# payload (same-source parity; the
cross-member relation does not compare payloads). A `guardedMemberIds` count guard and the test's
partition check pin the member list.

What the guards check: Lean's plain and counted evaluators on each identity-prelude base and
transformation member agree with C# and with the generator's constructed expectation, and each
transformation member agrees with its base. What they do NOT check: the host-operation programs in
Lean (their relation to the identity-prelude members is C# evidence: the SEM-2B profiles plus the
member checks), host events, async suspension and cancellation, and optimizer paths. Build cost
(measured 2026-11-10): 678 guarded programs, 663,676 bytes, cold module build 22–25 s on the
16-processor development host (9.0–9.5 s before the members). Independent review measured the full
`lake build CoreTests` target with all `.lake/build` outputs absent: 71.4 s before and 83.2 s after
(one run per tree on the same host; OS file cache uncontrolled). The caps in the test class cite
both measurements. The last ten completed four-core CI Lean jobs took 6m56s–10m26s; the expected
additional 20–45 s remains an estimate until the changed artifact runs in CI, well within the
unchanged 30-minute budget. The tick block (2026-11-21) brings the artifact to 735 guarded programs
(287 cases) and 721,247 bytes, inside the unchanged caps of 300 cases, 800 programs and 800,000
bytes. Its tick guards check evaluation order on Lean, because `tick()` values are part of each
result. Regenerate with `$env:KATLANG_REGENERATE_SEMANTIC_GENERATED = "1"` and
`--filter SemanticGeneratedLeanArtifact`; the class is in `KatLang.Tests.SemanticTesting`, so the
`KatLang.Tests.SemanticTesting.*` filter below covers it.

### Path evidence and coverage floors

Evidence-backed paths participate in admission: `OptimizedLoop` (optimized: a plan selected AND
planned expressions executed, no fallback; generic: the generic loop ran), `LoopShortCircuit`
(zero iterations: returned before the optimizer was consulted), `LoopFallback` (consulted and
declined), `GenericInsideOptimizedLoop`, `CacheHit` (actual hits ≥ the constructed minimum — not
equal output), `AsyncSuspension` (every `wait` witnessed suspended, the first one after the run
returned control), `Cancellation`. A claim whose evidence is missing or contradicted is a REJECTED
claim with its reason and a `MissingObservation` case verdict. Direct replay cannot pass without
its required paths. Anchor-backed paths (`LazyTransport`,
`FreshInvocation`, `DeadComputationUntouched`, `FirstFailureStops`, `CardinalityBeforeDemand`) count
when the case's exact anchors hold.

`SemanticCoverage.Floors` fails the fixed corpus when any family has fewer than 8 accepted cases,
any of the four optimizer loop paths (`OptimizedLoop`, `LoopShortCircuit`, `LoopFallback`,
`GenericInsideOptimizedLoop`) has fewer than 8 evidence-admitted cases (`LoopPathFloor`), any other
intended path, required interaction, profile, declared comparison, transformation, invalid
production, case kind or context has zero accepted cases, or more than 10% of evidence-backed path
claims are rejected. Counts: generated, parsed-clean, executed runs, accepted, rejected path claims,
and one count per verdict. Both in-process and supervised full-corpus commands enforce these
floors. Invalid programs and fragments after the first terminal failure do not satisfy semantic
family/interaction floors. A composed expectation has two phases since lists are evaluated on demand
(issue #204): every root row is EVALUATED in order (the first failing row ends the run), then the
assembled output is READ WHOLE in row order — the elements of a written list no row read run here,
and the first failing read ends the run — and only then is the value exported. A fragment therefore
carries its evaluation events and its late (read) events separately (`SemanticFragment.Events`,
`LateEvents`); a row that is a written list of operations is deferred as a whole. Named condition-first while guards additionally use a failing transition
and exact waited transition events to distinguish flag evaluation from transition evaluation.

### Recipe versioning and compatibility

A descriptor records format `kl-sem2b-case` v1, generator `sem2b-grammar`, recipe version 2 and a
durable case id (`sem2b/v2/sys/…` or `sem2b/v2/seed/<hex>/<index>`; each seeded case has its own
SplitMix64 stream). Any generator change that would make an existing id mean a different program or
expectation MUST bump `SemanticRecipe.RecipeVersion`. Unknown formats, versions, generators, kinds,
profiles, paths and diagnostics are refused; empty/duplicate profiles and duplicate member roles are
refused. Recorded profile surfaces, facets, effective settings, host fixture and comparison policy
must match the available execution contract in both replay modes; incompatible settings are
reported explicitly rather than silently replaced. Recorded sources are verified against their SHA-256;
parsing is bounded (1 Mi characters, 64 Ki per source, 8 members, 512 list items, depth 16). Recipe
replay reports DRIFT field by field instead of reinterpreting; `--exact-source` runs the recorded
sources against the recorded expectation and says the recipe was not re-verified. The existing
metamorphic, UTF-16 and editor seed formats are untouched, and the original structural corpus renders
byte-identically (pinned by digest). The SEM-2B fixed corpus itself is pinned by digest as well
(`SemanticReductionTests.FixedCorpus_RendersByteIdentically`, every descriptor minus provenance).
The id prefix `sem2b/v2/reduced/` is RESERVED for reduced cases (§ Reduction): no recipe builds it,
recipe mode refuses it with an explicit message, and `--exact-source` replays it like any descriptor.
An ENUMERATED program of a finite recipe (§ Campaigns) is `sem2b/v2/<recipe>/all/<v0>.<v1>…`, its
canonical choice sequence (a pick's value; a chance as `0` when it holds and as its percentage when
it does not); recipe mode rebuilds it from the id alone and refuses any sequence that is not
canonical (a value outside its dimension, a truncated or extended sequence). Its tier is
`exhaustive`, it has no seed or index, and it runs every non-cancellation profile. The descriptor
format is unchanged.

### Commands

Build the consumer once (it is outside `dotnet/KatLang.slnx`), then:

```powershell
dotnet build dotnet/fuzz/KatLang.ParserFuzz/KatLang.ParserFuzz.csproj
$fuzz = "dotnet/fuzz/KatLang.ParserFuzz/bin/Debug/net11.0/KatLang.ParserFuzz.exe"

# the small fixed corpus, in process, with coverage floors (exit 0 = every case passed, floors met)
& $fuzz semantic-corpus --out artifacts/sem2b
# the same corpus with one bounded child process per case (descriptor written before dispatch)
& $fuzz semantic-corpus --supervised --out artifacts/sem2b-supervised --deadline-seconds 60

# one newly generated case: export its descriptor, then replay it directly
& $fuzz semantic-export sem2b/v2/seed/5EED2B000003/3 artifacts/sem2b/one.json --run
& $fuzz semantic-replay artifacts/sem2b/one.json                 # recipe mode (drift-checked)
& $fuzz semantic-replay --exact-source artifacts/sem2b/one.json  # the recorded sources
& $fuzz semantic-replay --supervised artifacts/sem2b/one.json    # in a supervised child

# the checked-in v1 descriptors
& $fuzz semantic-replay dotnet/fuzz/KatLang.ParserFuzz/SemanticTestcases

# reduce a failing case (a recipe id or a descriptor), optionally one supervised child per candidate
& $fuzz semantic-reduce sem2b/v2/seed/5EED2B000003/3 artifacts/sem2c-reduced --max-attempts 200
& $fuzz semantic-reduce artifacts/sem2b/one.json artifacts/sem2c-reduced --supervised
& $fuzz semantic-replay --exact-source artifacts/sem2c-reduced   # the reduced descriptor(s)

# a bounded supervised search over seeded ids; every failure persisted and reduced (§ Campaigns)
& $fuzz semantic-campaign --seeds 5EED2C000001..5EED2C000010 --cases-per-seed 16 --max-cases 256 --max-seconds 600
# the same search over the nested-pattern recipe (seed-nested/<hex>/<index> ids)
& $fuzz semantic-campaign --recipe seed-nested --seeds 5EED2C000001..5EED2C000010 --cases-per-seed 16 --max-cases 256 --max-seconds 600
# ... and over the wide nested-pattern recipe (seed-nested-wide/<hex>/<index> ids)
& $fuzz semantic-campaign --recipe seed-nested-wide --seeds 5EED2C000001..5EED2C000400 --cases-per-seed 24 --max-cases 1000000 --max-seconds 1800
# EVERY program of a finite recipe, in supervised batches (3,472, 26,064 and 8,464 programs; complete=yes when covered)
& $fuzz semantic-campaign --exhaustive --recipe seed-nested
& $fuzz semantic-campaign --exhaustive --recipe seed-nested-wide --batch-size 128
& $fuzz semantic-campaign --exhaustive --recipe seed-nested-wider --batch-size 128
# replay a persisted batch reproducer (complete or reduced) in one supervised batch child
& $fuzz semantic-batch-replay artifacts/semantic-campaign/<run>/failures/<case>.batch/manifest.txt
# the nightly job's sweeps of every finite recipe (.github/workflows/semantic-nightly.yml)
pwsh -NoProfile -File ./scripts/run-semantic-sweeps.ps1
```

Exit codes: 0 — every selected case passed; 1 — a failure (mismatch, drift, front end, harness,
timeout, crash, malformed output, missing observation, floor violation); 2 — usage, an unreadable
descriptor, or NOTHING selected (zero cases is never a successful replay or campaign). In the test
suite the same pipeline runs as `KatLang.Tests.SemanticTesting.*`. `semantic-reduce` uses 0 — reduced
artifacts written (reduced, or already minimal within the bounds); 1 — stopped at the first
generator precondition failure (a throw, missing expectation, or front-end-rejected valid member),
with the failing choice sequence printed and the best prior artifacts retained; 2 —
usage, an unreadable or drifted descriptor, an unknown or reduced id; 3 — the case PASSES, nothing to
reduce (no artifact is written). `semantic-campaign` uses 0 — every executed case passed (whether
the plan was covered or a budget stopped it; an exhaustive run reports `complete`); 1 — at least one
failure, or a reduction stopped at a generator precondition failure; 2 — usage (including
`--exhaustive` for a recipe that is not finite), a refused output directory, or no case executed.
`semantic-batch-replay` uses 0 — every member passed; 1 — a member failed (the reproducer reproduces
when its last member fails); 2 — usage or an unreadable manifest.

### Supervision

`SemanticSupervisor` runs one worker at a time (no fan-out): a repository-built executable with an
argument LIST (`semantic-worker DESCRIPTOR RESULT`), redirected output capped at 16 Ki characters per
stream, and an external wall-clock deadline (default 60 s) on top of the engine's own limits. A
command, single-case or batch, may name a readiness file the worker writes just before its workload;
the deadline then counts from readiness and a separate startup bound (default 5 min) limits the time
before it, so a slow start under load cannot consume the workload deadline. The fuzz consumer's own
workers keep their deadlines from launch. Only its exhaustive campaign batches signal readiness
with `--ready FILE`, for timing alone (`DeadlineFromReady` is false). Every worker of the test suite names a readiness file.
`SemanticProbeWorker` launches them all: each is a fresh `SubprocessProbe` process that runs one named method of the test assembly, without
a test runner or test discovery. On either expiry it kills the whole process tree and awaits its exit.
The supervisor also accepts an external cancellation token and
terminates a running worker on cancellation, reporting `SupervisorCancellation` separately from
language cancellation. Output is drained in fixed-size chunks, including unbroken lines.
Classifications: `Timeout`, `Crash` (abnormal exit), `MalformedOutput` (including another case's
result), `MissingObservation` (missing result, profile, transformation or required path), and
otherwise the worker's own semantic verdict. A timeout or crash is never a semantic
comparison and never a language-level cancellation. The in-process asynchronous driver has its own
watchdog (30 s), a harness bound reported as `HarnessFailure`, never as a semantic outcome. The tests
use deterministic worker fixtures (normal, exit, malformed, missing, unbroken output, cancellation,
hang). A hanging fixture starts a process of its own, and its test requires both to be gone after the
timeout or cancellation. Every dispatched worker retains a `.supervision.txt` JSON
sidecar with descriptor/profile identity, exit status, elapsed time and bounded stdout/stderr.
Supervised replay prints its retained temporary evidence directory.

### Reduction

`SemanticReducer` shrinks a failing generated case to a SMALLER GENERATED case with the same
failure. It never edits a source: an edited program would have no constructed expectation (which is
also why the structural shrinker, driven by metamorphic rules over a model, does not apply).

* **Builders.** `SemanticCorpus.TryBuilder(id)` returns the production sequence of one durable id —
  seeded (`seed/…`), nested-seeded (`seed-nested/…`, `seed-nested-wide/…`), enumerated
  (`<finite recipe>/all/…`) and every systematic id — separated from its
  decision source. `SeededCase`, `NestedSeededCase`, `Systematic()` and `All()` are these builders run
  with their original choosers, so every id, source, expectation and descriptor is unchanged (pinned
  by the corpus digest and by recorded-versus-plain generation equality).
* **Choice sequences.** `RecordingChooser` records `(dimension, count, value)` for every `Pick`
  (`Chance` is a pick of 100) without changing a decision. `ReplayingChooser` returns recorded values
  in order, clamped to `count - 1`, and `0` once exhausted. Productions are valid for every choice, so
  each replay is a generated case whose expectation `Assemble` constructs; a replay that throws is a
  generator precondition defect. A throw, missing expectation or front-end-rejected valid member
  stops the search immediately and is reported with its sequence (never skipped silently).
* **Spans.** `SemanticGrammar.Gen.Span(kind, governor)` brackets the decisions of one structural
  unit and reports it to a `RecordingChooser`, which records `SemanticSpan(Ordinal, Kind, Start, End,
  Governor)` over its sequence: `fragment` (one composed root fragment of a seeded case, from its
  family pick through its contexts, governed by `compose.count`), `production` (a family's own
  decisions, `SemanticGrammar.Build`, and the nested-seeded pattern) and `context` (one applied
  context, governed by `compose.depth` or `nested.depth`). The governor is an EARLIER decision whose
  value counts the span's repetitions, so one less removes one repetition. Spans are derived
  metadata, never replay input: the generator counts its own decisions and only reports them, so
  every existing choice sequence replays to the same case (the fixed-corpus digest is unchanged) and
  neither the `kl-sem2b-case` descriptor nor the `kl-sem2b-reduction` record carries them.
* **Loop.** Starting from the recorded sequence, repeated to a fixpoint: first the SPAN moves, span
  by span in opening order — delete the whole span and decrement its governor, delete the whole
  span, and replace it with its minimal alternative (`SpanReplacingChooser`: the prefix replays
  unchanged, every decision inside the span is 0 and consumes nothing, and the replay resumes after
  the span's recorded decisions); then delete blocks of 8, 4, 2 and 1 choices at every offset; lower
  single values to 0; decrement them. After an adoption the spans are re-read from the adopted
  generation. `SemanticReductionOptions.SpanMoves = false` is the block-only reducer (tests only). A candidate is regenerated
  through the SAME builder, then accepted when it is strictly smaller and fails with the same
  signature. Case size is lexicographic: rendered base source length, root fragments, declarations
  (the scope graph's count). Simpler choices for the IDENTICAL case may be adopted without running
  (runs are deterministic), using choice-sequence length then value sum to ensure normalization
  terminates. Those free moves do not make an unchanged case `Reduced`. A different case must be
  strictly smaller by case size, and a case already run is never run twice.
* **Signature.** The verdict plus the FIRST finding's location (member role and profile, declared
  pair, relation, or path) and facet (which anchor template failed: value, emitted count, host
  events, error kind, failure stage, outcome, front-end code, `path:<Path>`, or the compared field
  of a parity/relation). A rejected path keeps its failing profile too. The signature is
  classified from the finding's STRUCTURED record (below), never from its wording or its variable
  values; a candidate with another verdict (a crash instead of a mismatch) or another facet is
  rejected.
* **Structured findings.** Every finding site in `SemanticRunner` records, beside its text, a
  `SemanticFinding(Verdict, Member, Profile, Facet, Location)` (`SemanticCaseResult.FindingRecords`,
  aligned one-to-one with `Findings`). `Member` is the member role or `-`; `Profile` is the profile
  id, the declared pair id (`parity:L~R`), `cancellation parity`, `front-end`, or `-`; `Facet` is the
  stable `SemanticFindingFacet` enumeration (case contract; front-end rejected, accepted, phase,
  diagnostic; the anchor checks harness, observation-missing, facet-contract, front-end-reached,
  front-end-failure, front-end-effects, cancellation, cancellation-events, unscheduled-cancellation,
  surface-refused, resource-limit, outcome, structure-missing, value, emitted-count-missing,
  emitted-count, error-missing, error-kind, failure-stage, host-events; path; parity,
  parity-host-events, cancellation-parity; relation); `Location` is the facet's value-free qualifier
  (the path name, the comparator's `<class> relation violated on <field>`, `observation-missing`, or
  the first diagnostic code), empty otherwise. `SemanticFindingFacets` owns the serialized names and
  maps each record to the signature facet string the former text classifier produced, so a
  structured signature equals the text-derived one for every current template (pinned for every
  facet by `SemanticFindingSignatureTests`) and existing `kl-sem2b-reduction` v1 records keep their
  meaning. The text classifier (`SemanticFailureSignature.ClassifyText`) is only the FALLBACK for a
  result without aligned records. The worker result document (`kl-sem2b-result` v1) carries the
  records as an optional, additive `findingRecords` array: a document without it (an older worker)
  still parses and falls back; a present but misaligned, unknown-facet or passing record is a
  `MalformedOutput`. The `kl-sem2b-case` v1 descriptor, including its recorded `result`, and the
  `kl-sem2b-reduction` v1 record are written exactly as before, so no version changed.
* **Bounds.** `--max-attempts N` (default 200) bounds candidate EXECUTIONS; the original run is not
  counted and generation alone is cheap. The record says whether the limit was reached. Same input,
  same output for standalone reduction: no clock, randomness or unordered iteration takes part.
  A campaign also supplies its remaining time budget, checked before candidate generation and
  execution, and its original failure signature, which must reproduce before any candidates run.
* **Supervision.** `--supervised` runs the original and every candidate one at a time in a bounded
  `semantic-worker` child (`--exact-source`, since a candidate is not a recipe case); a timeout or
  crash is a verdict like any other and must be preserved exactly. Candidate descriptors and worker
  sidecars are retained in a printed temporary directory. The child's structured finding records
  travel in its result document, so a supervised signature is classified exactly as an in-process
  one. `SemanticReduction.RunReduce(args, workerCommand, evidenceDirectory)` is an internal,
  test-only seam over the child launch (default `SemanticSupervisor.SelfWorker`); supervisor
  deadlines, crash detection and output bounds are unchanged.
  `SemanticSupervisedReductionTests` drives a complete supervised reduction through it: the child
  (a readiness-gated `SemanticProbeWorker`) injects a wrong value on
  `base@sync-optimized` whenever a candidate contains `repeat`, and `sem2b/v2/sys/loop/4` reduces
  from 81 to 35 source characters through two children (original `Mismatch`, then the span move that
  minimizes the loop production, an accepted `Mismatch`; the block-only reducer needed a third, a
  rejected candidate that lost its `repeat` and `Passed`). The test requires the written record
  to equal the in-process reduction's under the same fault byte for byte (apart from `supervised`),
  the signature `Mismatch base@sync-optimized value` to survive regeneration and exact-source
  replay, and no reducer move from the reduced sequence to give a smaller case with that signature.

**Artifacts.** `semantic-reduce` writes two files to OUT. `<id>.json` is an ordinary `kl-sem2b-case`
v1 descriptor (exact sources, constructed expectation, the reduced run's result) under the reserved
id `sem2b/v2/reduced/<original local id>/<16 hex of the reduced sequence>` with tier `reduced`
(seed and index stay the original's, so profile selection is unchanged). The v1 reader's acceptance
is unchanged — no recipe ever built that prefix — and recipe replay refuses it explicitly rather than
treating it as a recipe case or as drift. `<id>.reduction.json` is a separately versioned
`kl-sem2b-reduction` v1 record: generator and recipe version, original and reduced ids, the reduced
base fingerprint, status, signature, both sizes, attempts and bound, and the ORIGINAL and REDUCED
choice sequences. `SemanticReduction.TryRebuild` regenerates the reduced case from the record (the
original and reduced sequences must be the generator's own traces and their sizes must match),
then checks the reduced source fingerprint. The reader rejects contradictory status, sizes,
attempt bounds and passing signatures; unknown formats, versions and generators are refused.
Directory replay skips `*.reduction.json`, `*.result.json` and campaign `*.signature.json` sidecars
beside descriptors.

Example (`SemanticReductionTests`, an injected wrong value on `base@sync-optimized` whenever the
source contains `.Arguments`; `SemanticCampaignTests`): `sem2b/v2/seed/5EED2B000001/1` reduces from 306
to 74 source characters, 3 to 1 fragments and 18 to 5 declarations in 8 candidate executions, keeping
signature `Mismatch base@sync-optimized value`. The block moves alone stop at 169 characters with
all 3 fragments and 8 declarations after 22 candidate executions: deleting at most 8 choices cannot remove a
whole fragment whose decisions span more, while the span moves delete it together with its count.
`sem2b/v2/sys/loop/4` (the supervised test) still reduces from 81 to 35 characters, now in one
execution instead of two.

### Campaigns

`semantic-campaign` searches for failures instead of replaying known ones. It is a manual, opt-in
tool: pull-request CI runs only its in-process test-suite smoke (§ Exhaustive mode below), and the
scheduled `semantic nightly` workflow sweeps the finite recipes exhaustively (§ Nightly sweeps).

```text
semantic-campaign --seeds FIRST[..LAST] [--recipe seed|seed-nested|seed-nested-wide|seed-nested-wider] [--cases-per-seed N]
                  [--max-cases N] [--max-seconds N] [--deadline-seconds N] [--max-attempts N] [--no-reduce] [--out DIR]
semantic-campaign --exhaustive --recipe seed-nested|seed-nested-wide|seed-nested-wider [--batch-size N] [--max-reruns N]
                  [--max-cases N] [--max-seconds N] [--deadline-seconds N] [--max-attempts N] [--no-reduce] [--out DIR]
```

* **Plan.** The ids `sem2b/v2/<recipe>/<seed>/<index>` of ONE seeded recipe for every seed of the
  inclusive hexadecimal range (at most 65,536 seeds) and every index below `--cases-per-seed`
  (default 16), in seed-then-index order. These are ordinary recipe ids: any of them replays, exports
  and reduces by id. The fixed corpus's seeds are `5EED2B000001`–`5EED2B000006`; choose others to
  search new cases.
* **Recipe.** `--recipe seed` (the default, so an invocation without the option is unchanged) searches
  the compositional recipe: 1–3 fragments from any family in nested contexts. `--recipe seed-nested`
  searches the nested-pattern production, `--recipe seed-nested-wide` the wide nested-pattern
  production and `--recipe seed-nested-wider` the wider one (§ Families and interactions). The names are `SemanticCorpus.SeededRecipes`, the id
  segments `SemanticCorpus.TryBuilder` rebuilds, so a planned id is always a replayable one; any
  other name is a usage error (exit 2). One campaign searches one recipe; the (seed, index) plan is
  the same for every recipe. The nested recipe is FINITE: it has 3,472 distinct programs (2 pattern
  orders × (28 success shapes of 2–4 traced or waited values + 3 failing widths) × 56 stacks of one or
  two contexts; digits are not chosen). The seed and index sample that space with replacement and
  unevenly, so a random campaign approaches it slowly: 8,400 cases reach about 2,400 of the programs
  and 96,000 reach all of them (counted by generation alone over seeds from `5EED2C110001`, 24
  indices each, 2026-11-11). The wide and wider recipes are finite too (26,064 and 8,464 programs). Saturation is visible
  in every summary: `distinctSources` below `executed` means the search revisited programs.
  `distinctSourceProfiles` counts distinct (base source, profile) observations, so an unanswered
  worker does not claim its requested profiles as coverage.
* **Exhaustive mode.** `--exhaustive` replaces the seed plan by EVERY program of a finite recipe
  (`SemanticCorpus.FiniteRecipes`: `seed-nested`, `seed-nested-wide`, `seed-nested-wider`; any other recipe is refused
  with exit 2, as are `--seeds` and `--cases-per-seed` beside it). `SemanticExhaustive.Enumerate` walks
  the recipe's choice tree depth first — a pick over its values, a chance two ways (it holds or not) —
  generating each choice sequence once, deduplicating by base source (two sequences of one source must
  carry one expectation) and refusing a tree beyond 2^20 sequences. Programs run in that order under
  ids `<recipe>/all/<choices>` (§ Recipe versioning), each valid program with all six non-cancellation
  profiles (intended front-end refusals use the three front-end-capable profiles), so
  one pass covers every program × profile: 3,472 × 6 = 20,832 (source, profile) pairs for
  `seed-nested`. Execution is SUPERVISED IN BATCHES (`--batch-size`, default 64): every member's
  descriptor is written under `work/` before a `semantic-batch-worker` child replays the batch's
  manifest in recipe mode, writing each member's result atomically before the next starts; each
  result is judged exactly as a single worker's (`SemanticSupervisor.JudgeResult`), and
  `--deadline-seconds` is a progress deadline that restarts with every result (for a batch command
  whose deadline counts from its readiness file, it starts at readiness, under the startup bound of
  § Supervision). Every failing member,
  and a member without a result — in flight when the child crashed or timed out, or one it could not
  replay — also runs alone under the single-case supervisor; the members after one without a result
  go to the next batch. The original batch failure remains a failure whatever that standalone rerun
  gives, and the rerun CLASSIFIES it (§ Batch-only failures). The reruns are BUDGETED: `--max-reruns`
  (default 64, 0 for none) bounds the standalone reruns of one campaign, so a generator regression that
  fails hundreds of members cannot spend a child (up to its deadline each) per member; a failing member
  past the budget is recorded with its batch failure, `unclassified`, with no rerun, no batch reproducer
  and no reduction (its failing batch keeps its manifest under `work/`). A child that crashes after writing every
  result is also a failure, attributed to the last member. A failing batch retains its whole
  manifest, descriptors, results and supervision record; reruns have separate evidence. Each failure
  links its `batchManifest` in the summary. Failures are persisted and reduced as below.
  Defaults: no case budget, `--max-seconds 7200`; both budgets are checked before every batch (a
  batch runs to completion). The summary's `planned` is the program count, `sequences` the choice
  sequences, and `complete` is true only when every program executed. A cheap CI smoke runs in the
  test suite instead (`SemanticExhaustiveCampaignTests`: exact enumeration counts, completeness
  against seeded cases, id canonicality, an in-process prefix campaign, a strided in-process slice
  of both recipes, and one supervised batch with a planted crash; `SemanticNestedWiderTests` the
  same for `seed-nested-wider`); the full sweeps run nightly (§ Nightly sweeps) or by hand —
  `seed-nested` took 98 s (batches of 64) and `seed-nested-wide` 661 s (batches of 128; Debug,
  this machine, 2026-11-16); through `scripts/run-semantic-sweeps.ps1` (Debug, batches of 128,
  2026-11-17) `seed-nested` took 83 s, `seed-nested-wide` 620 s and `seed-nested-wider` 210 s.
* **Execution.** Each case runs in a bounded `semantic-worker` child in RECIPE mode, one at a time,
  under the unchanged `SemanticSupervisor` (per-execution `--deadline-seconds`, default 60; crash
  isolation; bounded output). The descriptor is written before dispatch.
* **Budgets.** `--max-cases` (default 64) bounds the cases EXECUTED; reduction candidates are not
  counted. `--max-seconds` (default 600) is checked before every case, reduction, candidate generation
  and candidate execution. An active child finishes under its usual deadline; no further child
  starts after the time budget expires. This permits at most one active child's deadline of
  overshoot, plus bounded generation and artifact-writing work. `--max-attempts` (default 100)
  bounds each reduction's candidate executions; its original recheck is additional. A time-stopped
  reduction writes its best result so far and records `reduction.stopped` in the campaign summary.
  The campaign stops at the first exhausted budget and
  reports `stop` (`completed`, `case-budget` or `time-budget`), the last covered id and the first
  uncovered one.
* **Failures.** Every failure is persisted with its signature; unless `--no-reduce` it is then
  reduced exactly as `semantic-reduce --supervised` would (exact-source candidate children) and the
  reduced descriptor and `kl-sem2b-reduction` v1 record are written. A failure whose reducer run
  passes or produces a different signature is reported as not reproduced; no reduction is written
  for a different failure. A batch-only failure is reduced as a SEQUENCE first (§ Batch-only failures).
* **Determinism.** No randomness or unordered iteration takes part. For a fixed recipe, range and
  bounds, a campaign that completes or stops at its case budget writes the same files. Seeded summaries
  are byte-identical. An exhaustive summary is byte-identical up to `timings`, its last field and its
  only clock readings. A time-budget stop depends on the machine.
* **Output.** `--out` must be a new or empty directory. In a checkout, Git's index is checked too:
  tracked paths are refused even when absent from disk (Git must be available for that check).
  Refused or unwritable output returns exit 2. The default is
  `<checkout>/artifacts/semantic-campaign/<FIRST>-<LAST>x<N>-<UTC stamp>` (git-ignored), or a
  temporary directory outside a checkout; a recipe other than `seed` prefixes the name
  (`seed-nested-<FIRST>-…`), and an exhaustive campaign's is `<recipe>-exhaustive-<UTC stamp>`. Layout:

  ```text
  campaign.json                         kl-sem2c-campaign v1 summary (no absolute path; a clock only in `timings`)
  failures/<id>.json                    the failing kl-sem2b-case v1 descriptor with its result
  failures/<id>.signature.json          its recipe, signature, first finding and classification
  failures/<id>.batch/manifest.txt      a batch-only failure's COMPLETE batch reproducer: every member
  failures/<id>.batch/<nnnnn>-<m>.json  before it and itself, in batch order (relative paths), and
  failures/<id>.batch/batch.json        its kl-sem2c-batch-reproducer v1 record
  reduced/<id>.sequence/manifest.txt    the REDUCED sequence (shortest reproducing prefix, then the case)
  reduced/<id>.sequence/sequence.json   its kl-sem2c-sequence-reduction v1 record
  reduced/<id>.sequence/program/        the reduced prefix, then the program reduced in it (exact-source)
  reduced/<id>/<reduced id>.json        the reduced descriptor (unless --no-reduce)
  reduced/<id>/<reduced id>.reduction.json
  reduced/<id>/evidence/                the reduction's candidate children
  work/<id>.json(.result.json, ...)     a FAILING case's worker evidence (passing evidence is removed)
  work/batch-<n>/<id>.json(...)         all descriptors/results of a failing exhaustive batch
  work/batch-<n>/rerun/                 its standalone rerun evidence (passing reruns are removed)
  work/batch-<n>.txt(.supervision.txt)  an exhaustive batch's manifest and child record, kept when a
                                        member failed or the child did not exit cleanly (with the
                                        worker's empty readiness file, .ready)
  ```

  `campaign.json` names the plan (`recipe`, `mode`, `firstSeed`, `lastSeed`, `casesPerSeed`) and
  bounds, `planned`, `executed`, `passed`, `failed`, `distinctSources`, `distinctSourceProfiles`,
  `stop`, `lastCovered`, `firstUncovered`, verdict counts, and each failure with its `recipe`,
  signature and artifact paths (relative to the output directory), reduction status, sizes and
  attempts. A batch failure also names its retained `batchManifest`. `recipe` — on the summary,
  on each failure and in the signature sidecar — is an additive
  v1 field: a document without it was written before the option existed and describes a `seed`
  campaign. `mode` (`seeded` or `exhaustive`; absent means seeded), `distinctSources` and
  `distinctSourceProfiles` are additive v1 fields too. An exhaustive summary writes `null` seeds and
  cases per seed, adds `batchSize`, `maxReruns`, `sequences` and `complete`, and writes an unbounded `maxCases` as
  `null`. `classifications` (failures per class: `standalone`, `batch-only`, `batch-dependent`,
  `unclassified`) and,
  on each failure, `classification` are additive v1 fields as well (absent: every failure is
  standalone; a document without `unclassified` reran every batch failure); a failure observed in a batch
  adds its `standalone` rerun (verdict and signature) when it had one, and
  a batch-only or batch-dependent one its `batchReproducer` manifest, its `sequenceReduction` (status,
  `originalPrefix`, `reducedPrefix`, attempts, the reduced sequence's `manifest` and `record`) and
  `reduction.context`, the reduced program's context manifest. The console summary line carries the
  same counts (`distinct-sources=… distinct-source-profiles=…`, `batch-only=N` and `unclassified=N` when any, and
  `complete=yes|no` for an exhaustive run). The failing `kl-sem2b-case` descriptor is unchanged;
  its `caseId` already carries the recipe segment.
* **Phase times.** An exhaustive campaign reports where its time went, so that a `time-budget` stop can be
  explained. `timings` is an additive v1 field, the last one of an exhaustive summary (a seeded summary has
  none). Its values are seconds on the campaign clock, exact to 100 ns, so the parts add up to their totals:

  | Field of `timings` | Time |
  | --- | --- |
  | `checksSeconds` | the output-directory checks (in a checkout, one `git` process). They run before the campaign clock starts, so they are not part of `elapsedSeconds` and spend none of `--max-seconds` |
  | `elapsedSeconds` | the whole campaign, `elapsed=` of the console line: `enumerationSeconds` + `otherSeconds` + the `elapsedSeconds` of every batch |
  | `enumerationSeconds` | enumerating every program of the recipe, before the first budget check |
  | `otherSeconds` | setup and the steps between phases (and every case of an in-process campaign, which has no batches) |
  | `batches[]` | one entry per batch: its number `batch`, how many `members` it was given and how many it `recorded` (the rest go to the next batch), and the times below |

  | Field of a batch | Time |
  | --- | --- |
  | `elapsedSeconds` | the whole batch: `prepareSeconds` + `workerSeconds` + every rerun + `recordingSeconds` |
  | `prepareSeconds` | building the members and writing their descriptors and the manifest |
  | `workerSeconds` | the batch child, from its launch to its judged results |
  | `workerReadySeconds` | the part of `workerSeconds` before the supervisor saw the readiness file. The supervisor checks on its usual polls (50 ms while waiting for readiness, 100 ms while monitoring progress) and at exit. The value is `null` when it never saw the file |
  | `reruns[]` | each standalone rerun: `caseId` and `elapsedSeconds` |
  | `recordingSeconds` | recording the results, reducing the failures and removing passing evidence |

  The log prints the checks, enumeration, each completed batch (including its reruns) and the campaign
  total on lines that start with `  time:`. Each time rounds independently to two decimal places.
  `SemanticCampaignResult.Timings` holds the full values in process. No budget or deadline reads them.
* **Seams.** `SemanticCampaignOptions.InProcessRunner`, `WorkerCommand`, `BatchWorkerCommand` and
  `Clock` are internal test seams; the command never sets them. `SemanticCampaignTests` covers
  determinism and both budgets on a two-seed range, a planted failure found, persisted and reduced
  through the command, `--no-reduce`, usage refusals, changed rerun signatures, and supervised
  campaigns whose `SemanticProbeWorker` children find and reduce the planted shape. For
  `--recipe seed-nested` it covers the option and its default, a deterministic nested campaign that
  executes exactly the nested recipe's cases and whose summary differs from the default recipe's
  only by the recipe name (and the (source, profile) count, which follows each recipe's profile
  selection), nested ids exported and replayed through `semantic-replay`, and a planted failure on
  the outer-list pattern (`[(`) found twice in seed `5EED2B000001` (a wrong value and a wrong
  outcome), persisted with its recipe and reduced to a single-context nested case (97 → 82 and
  95 → 66 characters).
  `SemanticExhaustiveCampaignTests` covers `--exhaustive` and `seed-nested-wide` (§ Exhaustive mode)
  and, with a controlled clock, the phase times of a campaign with two batches and two reruns
  and of a campaign that spends its budget on enumeration,
  `SemanticNestedWiderTests` the wider recipe, and `SemanticBatchOnlyCampaignTests` batch-only
  failures end to end with the planted-fault seam (§ Batch-only failures).

### Batch-only failures

A batch child replays many programs in ONE process, so a defect can depend on what an earlier member
left behind (a static cache, a pool, a lazily initialized table) and fail a program that passes alone.
The single-program reducer reruns one program at a time, so it cannot even reproduce such a failure.
An exhaustive campaign therefore reruns every failing batch member alone (the single-case supervisor,
`semantic-worker` in recipe mode), within its `--max-reruns` budget, and classifies the failure
(`SemanticFailureClass`):

* `standalone` — the rerun fails with the same signature (every seeded or in-process failure is
  standalone too); it is reduced as a program, as before;
* `batch-only` — the rerun PASSES;
* `batch-dependent` — the rerun fails with another signature;
* `unclassified` — not rerun: the campaign had spent its `--max-reruns` reruns. It is not reduced either
  (a reduction would rerun it alone); replay its batch from `work/` to classify it.

A batch-only or batch-dependent failure keeps its COMPLETE batch reproducer under
`failures/<id>.batch/`: the descriptors of every member that ran before it and its own, numbered in
batch order, a `manifest.txt` of paths relative to it (replayable from anywhere) and a
`kl-sem2c-batch-reproducer` v1 `batch.json` (class, in-batch signature, standalone verdict and
signature, the original `work/` manifest, every member id). Unless `--no-reduce`, it is reduced in two
steps, each candidate one fresh `semantic-batch-worker` child that runs a prefix and then the failing
case, accepted when the child reaches the case and it fails with the original signature:

1. **Sequence reduction** (`SemanticSequenceReducer`, delta debugging). The complete prefix must first
   reproduce in a fresh child (else `NotReproduced`: nothing is reduced), then the case alone in a
   batch child is tried, then chunks of the prefix and their complements, order preserved, to a
   one-minimal prefix (`Reduced` or `Minimal`). The reduced sequence is persisted under
   `reduced/<id>.sequence/` with a `kl-sem2c-sequence-reduction` v1 `sequence.json`.
2. **Program reduction in context.** The failing case is reduced by its own builder exactly as a
   standalone failure, but each candidate runs after the reduced prefix (exact-source children: a
   manifest's `#mode exact-source` line replays every member in exact-source mode). The reduced case's
   artifacts go to `reduced/<id>/`, and its context reproducer — the reduced prefix, then the reduced
   case — to `reduced/<id>.sequence/program/`.

Each step is bounded by `--max-attempts` executions and the time budget; the scratch directory of a
judged candidate is removed. `semantic-batch-replay MANIFEST` replays any of these reproducers in one
supervised batch child, copying it to a temporary directory first, and prints every member's verdict.

The test-only PLANTED-FAULT seam (`dotnet/tests/KatLang.Tests/SemanticTesting/SemanticPlantedFault.cs`) adds
one host event the program never performed (`trace:4242`) to `base@sync-optimized`: a wrong
observation that is well-formed for a success, an expected runtime failure and an intended refusal
alike, so a supervised worker writes it and the result reader judges an ordinary `Mismatch`
(`host-events`, or `front-end-effects` on a refusal). Forging a wrong VALUE instead is malformed
output on an expected failure (its observation has no emitted count). A `Defect` installs the fault in
one worker process through the runner's inert observation filter, optionally armed only after a
trigger case ran in that process — a failure that exists only in a batch. `SemanticBatchOnlyCampaignTests`
uses it through `SemanticProbeWorker` children to test detection (a success and an expected failure in
one supervised batch: well-formed mismatches, classified standalone), classification (armed by
program 2 of a batch of eight, program 6 fails in the batch and passes alone: batch-only, its
seven-member reproducer replays) and sequence reduction (that prefix of six shrinks to the trigger
alone, then program 6 is reduced in that context).

### Nightly sweeps

`.github/workflows/semantic-nightly.yml` runs `scripts/run-semantic-sweeps.ps1` every night (02:23
UTC) and on manual dispatch. The GitHub-hosted `ubuntu-24.04` job needs no secret and builds this project once in Debug
so the evaluator's invariant checks run. It runs `semantic-campaign --exhaustive` over every finite
recipe in batches of 128. Pull requests and pushes to `main` use the separate build-only standalone-tool job.

The following scheduled jobs all completed every recipe with zero failures. Recipe times come from
the final `semantic-sweeps.log` rows printed in the linked job logs. The sweep step also includes the
Debug build. All durations are in seconds.

| Run | Date | Commit | Job (s) | Sweep step (s) | `seed-nested` (s) | `seed-nested-wide` (s) | `seed-nested-wider` (s) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [44284579331](https://github.com/katlangorg/katlangnet/actions/runs/44284579331/job/134733811268) | 2026-11-18 | `15a16307` | 1,106 | 1,078 | 94 | 706 | 243 |
| [44506161617](https://github.com/katlangorg/katlangnet/actions/runs/44506161617/job/135498246938) | 2026-11-19 | `a29edacb` | 1,190 | 1,173 | 103 | 766 | 260 |
| [44716956509](https://github.com/katlangorg/katlangnet/actions/runs/44716956509/job/136222680893) | 2026-11-20 | `c9723a33` | 1,681 | 1,669 | 151 | 1,092 | 371 |

`seed-nested-wide` was the longest recipe in all three jobs. Its 1,092-s maximum leaves 1,308 s
in the script's 40-minute default (`-MaxSecondsPerRecipe 2400`, passed to `--max-seconds`).
That allows about 2.2 times the longest observed recipe for slower execution, standalone reruns
and reductions. For comparison, local Debug sweeps took 83 / 620 / 210 s on 2026-11-17 and
84 / 663 / 220 s at `cba4accf` on 2026-11-21.

The 90-minute job timeout allows 50% over the longest whole job plus a full slow recipe
(1.5 × 1,681 + 2,400 = 4,921.5 s). Counting the whole job includes build and setup as well as
each recipe's ordinary runtime. This leaves 478.5 s of the 5,400 s for work already in progress
at the recipe deadline, writing diagnostics and uploading reproducers. `ContinuousIntegrationPolicyTests`
checks the workflow timeout against the script default and reserves at least five minutes for that work.

The campaign checks the time budget before each batch. A recipe that runs out of time with cases
left reports `time-budget` and is incomplete. Any failure or incomplete recipe fails the script.
The script records each finished recipe in `artifacts/validation/semantic-sweeps-*/semantic-sweeps.log`.
After the last recipe it writes the exit code, completeness, planned and failed counts, batch-only,
batch-dependent and unclassified counts, and elapsed seconds to the job summary. An unclassified
failure is a batch failure recorded after the standalone reruns were spent. The end of each recipe's
log that it prints leaves out the per-batch time lines (§ Campaigns, Phase times); the saved log has
them. On failure or cancellation,
the upload step attempts to preserve the output directory as `semantic-sweep-reproducers`. If the
hard job timeout interrupts the script or the upload, the summary or artifact can be missing.

### Extending it

* **A production** — add a variant to a family in `SemanticGrammar.cs` (or a new family to
  `Families` and `Build`), computing value, events and failure kind from the construction and citing
  the rule it relies on; give every new dimension a name so both choosers cover it. Add model nodes
  only with their renderer, `ScopeGraph` walk and `ModelRewriter` cases together. Bump the recipe
  version if existing ids change meaning.
* **A relation** — add a member role in `SemanticCorpus.Assemble` only with its preconditions proved
  at generation time (binding re-validated), and judge it in `SemanticRunner`.
* **A profile** — reuse a registered `MetamorphicSurface` (add one there with honest facets if the
  entry point is new), add it to `SemanticProfiles.All`, decide its comparisons in `Pairs`, and
  document what it cannot observe.
* **A fixture** — `semantic-export CASE_ID dotnet/fuzz/KatLang.ParserFuzz/SemanticTestcases/NAME.json --run`.
  The checked-in set includes one named path descriptor per thin optimizer loop path
  (`sys_path_LoopShortCircuit_dot-bare`, `sys_path_LoopFallback_clause-family-2-plain-bare`,
  `sys_path_GenericInsideOptimizedLoop_wait-1-dot-bare`); `SemanticReplayTests` replays every
  fixture in both modes and requires each of the three paths to be admitted by one of them.

### Remaining work (SEM-2C)

Campaigns over systematic ids and more families per case, spans inside productions (operation
lists, patterns) so the reducer can drop one operation rather than a whole production, fault
injection beyond the apparatus checks and the planted-fault seam here, and Lean evidence beyond the
identity-prelude members. Automatic reduction of generated failures, its structure-aware span moves
(§ Reduction), the bounded `semantic-campaign` over the seeded recipes, exhaustive sweeps of the
finite ones with batch-only classification and sequence reduction, and their nightly job
(§ Campaigns, § Batch-only failures, § Nightly sweeps) are implemented. Every valid generated case now has a per-case Lean guard on
its identity-prelude base and transformation members (§ Per-case Lean guards). C# profile parity
and the constructed anchors cover the host-operation programs, host events and execution paths.
The thin optimizer loop paths now have named cases and an
8-case floor each (§ Path evidence and coverage floors). The named tick block (§ Families and
interactions) makes evaluation order inside callbacks, loop rows and selectors, member reads through
transparent references and carriers, and nested owners' property lifetimes Lean-observable through
`tick()` values. Its traced fault events stay C# evidence. Still unsupported and never reported as
covered: asynchronous optimizer selection (the twin pins both optimizers off and the engine takes
no optimizer switch) and asynchronous cache statistics (the async-capable cache keeps none), so no
asynchronous profile claims optimizer or cache evidence (§ Profiles, facets and comparisons).
