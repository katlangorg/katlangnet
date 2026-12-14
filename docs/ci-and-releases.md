# CI, releases and the public API baseline

How the GitHub workflows validate and release the repository, and the rules for the public API baseline and the release version. `AGENTS.md` (§ CI and releases, § Public API and release version) states the rules every agent applies and points here for the full statements. `ContinuousIntegrationPolicyTests`, `PublicApiBaselineTests`, `HostApiContractTests` and `ReleaseVersionSourceTests` pin what is checkable.

## Continuous integration and releases

- `.github/workflows/validate.yml` is automatic for pull requests and pushes to
  `main`, and can also be dispatched manually. Its stable required-check names
  are `.NET validation` and `Lean validation`; both invoke the `validate-all.ps1` phase boundary
  ([testing-and-validation.md](testing-and-validation.md) § Commands) rather than duplicating commands in YAML. It runs BOTH phases on every
  such event regardless of which files changed — the .NET + Lean backstop
  behind the risk-based local levels ([testing-and-validation.md](testing-and-validation.md) § Validation), its .NET phase at the
  fast tier (`-Tier Fast`, § Test tiers there) — and local execution is opt-in as described in `AGENTS.md` § Validation.
- The `Lean validation` job also checks the Lean-model mutation catalog after
  the Lean phase, also when that phase failed:
  `scripts/run-lean-model-mutants.ps1 -CheckCatalog` over every catalog group.
  An anchor that no longer matches `lean/KatLang.lean` exactly once, or a
  `Witnesses` or `RequiredKillers` id that is not a case, fails the job. The
  check builds nothing and takes seconds; no mutant runs on a pull request or a
  push (the weekly campaign below). `ContinuousIntegrationPolicyTests` requires
  this step and the weekly workflow to name exactly the catalog's groups. In
  the .NET phase, `LeanMutationRunnerCaseLabelTests` checks HostParent guard
  labels and the label of every guard of a fixture in source order, verifies
  that the runner rejects an invalid `RequiredKillers` id before creating a
  campaign workspace and that a required killer is met only by a case whose
  guards failed, and checks the selector precedence (named mutants over
  groups).
- `.github/workflows/slow-tier-nightly.yml` (job `slow-tier`, 60 minutes) runs
  the slow tier (`validate-all.ps1 -Phase DotNet -Tier Slow`) on `main` every
  night and on manual dispatch, never on pull requests or pushes, and uploads
  its diagnostics with `if: ${{ always() }}`; a failure fails that run visibly.
  `release.yml` validates the release commit with the full tier
  (`-Tier Full`). `ContinuousIntegrationPolicyTests` pins all three tiers.
- `validate-all.ps1` writes a command/exit-code/environment record, one TRX per
  test project, a failure summary and the GC-isolated allocation logs to a fresh
  git-ignored `artifacts/validation/validate-all-*` directory (a temporary
  directory if that path is not ignored). `validate.yml` uploads it with
  `if: always()`; the job result remains the validation result. The phase reports each test project
  missing its TRX file and fails even when `dotnet test` exited with 0.
  The test hosts inherit the caller's `KATLANG_PWSH` override or receive the
  script's own PowerShell 7. On Windows a
  detached run survives losing its console: when PowerShell's console host fails
  to restore the console title or mode around a native command with Win32 error
  0xE9 ("No process is on the other end of the pipe."), the script records
  `console host lost`, keeps the completed command's real exit code (or starts a
  command that never ran), and runs every later native command in a hidden
  console of its own; any other failure is rethrown unchanged.
- Both phases build and test in the default Debug configuration, but stack
  frame sizes are configuration-sensitive: the S3 `AstWalker` overflow and the
  Batch 1 F1 deferred-compile overflow appeared only (or far earlier) in
  Release. The third `validate.yml` job, `Release stack suites (x64)`
  (`release-stack-suites`, 30 minutes), is the Release backstop the Debug jobs
  cannot be: `scripts/validate-stack-suites.ps1` builds
  `dotnet/tests/KatLang.Tests` with `-c Release` and runs only the listed
  `SubprocessProbe` process-death stack suites plus the in-process
  `AsyncStackDepthTests` and `PlannedLoopFrameNestingTests` in Release. A test
  class that launches a `SubprocessProbe` child is either
  listed there or excluded with a reason in `ContinuousIntegrationPolicyTests`
  (`EveryProcessProbeClass_IsInTheReleaseStackSuite_OrExcludedWithAReason`). It fails on a build or test failure, a missing TRX file, a zero-test filter, or a listed
  class that executed nothing, and writes its logs and TRX to a fresh ignored
  `artifacts/validation/stack-suites-release-*` directory (uploaded with
  `if: always()`). It is a CI backstop, not a validation level, and does not
  change the `validate-all.ps1` phase contract. `release.yml` runs the same job
  and gates every build on it. `[Conditional("DEBUG")]` / `#if DEBUG`
  invariant checks are compiled out of Release, so the Debug jobs remain their
  only coverage. ARM64 is not covered per pull request: no ARM64-specific frame
  gap has been measured, so it waits on measuring frame sizes on
  `ubuntu-24.04-arm` and would be a second `arch` matrix leg, not a new job;
  until then ARM64 has only the release build-and-smoke check. The job runs on
  Linux x64 only, while the S3 and F1 frame measurements were taken on Windows
  x64 (whose Release frames and stack-probe behaviour differ), so it cannot
  guarantee detection of a Windows x64-only Release stack regression; a
  Windows x64 matrix leg is the open follow-up.
- On 2026-12-13 a scratch Release build of `1d290ba4` (Windows x64, .NET
  11.0.1) ran all 70,191 fast tests across the three test projects. Four
  failed in Release and passed in Debug on the same commit. All 70,191
  passed in Release after the test fixes. The investigation found no product
  defect, so the Release lane still covers the stack suites and all four
  tests remain enabled in both configurations.
  - `AsyncHostTerminationTests.ANestedRunsFailure_ThatItsHostOperationLetsThrough_EndsTheOuterRunWithTheSameObject(nestedOnTwinRoute: False)`
    started a synchronous run inside an async host operation. At depth 30
    on a 1.5 MiB stack, Debug reached `fail` once and propagated the host's
    exception. In Release the nested run returned `EvaluationStackExhausted`
    before `fail`. The operation ignored that result, so the outer run called
    `mark` once and succeeded. Debug hit the same backstop at other depths.
    [Q-09a](design/language-rules/evaluator-and-hosting.md#limits-observe-a-run-host-stack-headroom-is-not-semantic)
    allows the cutoff to vary by build. On a 64 MiB stack, now used by the test, both
    builds propagated the original exception on every route tested, with
    one call to `fail` and no outer `mark`.
  - `EvaluatorLoopTests.RepeatLoopGenericCounter_IsLongAtBothMirrorSites("EvalMetaLoop")`
    looked for a field on the state machine. Release kept the `long` counter
    in a `MoveNext` local. The test checks both hoisted fields and locals
    named in the portable PDB.
  - `DeferredBodyEvaluatorAdmissionTests.T3_ABodySafeInIsolation_IsRejectedWhereTheEnclosingTreeTakesItOverTheLimit`
    intermittently started the next iteration deep on the previous run's
    stack. The front end then refused the module (`ModuleNestingTooDeep`).
    The test helper now yields before and after each direct evaluation.
  - `GcIsolatedAllocationTests.StrictAllocationMeasurements_PassInAHostWithoutBackgroundGc`
    stopped at `DemandAndMathWorkloads_StayBelowTheirMeasuredBounds_GcIsolatedChild`.
    Three changes had raised the async RuntimeProjection cost by 120.1 bytes
    per element since the November measurements. An earlier table-dispatch
    probe also left an `AsyncLocal` entry that added 16 to 48 bytes per unit
    in both builds. The test uses updated Release bounds and the probe host
    restores its execution context before each probe. All 51 other measurements
    passed individually, including `NumericReducers_AllocateNothingPerItem_GcIsolatedChild`.
- The SharpFuzz harness (`dotnet/fuzz/KatLang.ParserFuzz`) and the receiver-head
  replay (`docs/design/experiments/receiver-head/Replay.csproj`) live outside
  `dotnet/KatLang.slnx`. The fourth `validate.yml` job, `Standalone tool build`
  (`standalone-tool-build`, 15 minutes), runs
  `scripts/build-standalone-tools.ps1`, which compiles each of them in Debug and
  Release and fails on a build failure or when its project list differs from the
  tracked projects outside the solution. It is build-only (no tool or test runs),
  not a validation level, does not change the `validate-all.ps1` phase contract,
  and writes its logs to a fresh ignored
  `artifacts/validation/standalone-tools-build-*` directory (uploaded with
  `if: always()`). `release.yml` does not run it.
- `.github/workflows/semantic-nightly.yml` (job `semantic-sweeps`, 90 minutes)
  runs nightly and on manual dispatch only, never on pull requests or pushes:
  `scripts/run-semantic-sweeps.ps1` builds `dotnet/fuzz/KatLang.ParserFuzz` (Debug)
  and runs `semantic-campaign --exhaustive` over every finite recipe
  (`SemanticCorpus.FiniteRecipes`, 40-minute budget per recipe). A failure or
  an incomplete sweep fails the job. On failure or cancellation the upload step
  attempts to preserve `artifacts/validation/semantic-sweeps-*`. This CI backstop
  runs separately from the validation levels and the build-only standalone-tool
  job. `ContinuousIntegrationPolicyTests` covers its workflow policies
  (dotnet/fuzz/README.md § Nightly sweeps).
- `.github/workflows/lean-mutation-weekly.yml` (job `mutation-campaign`, 240
  minutes) runs the Lean-model mutation campaign (owner decision of
  2026-12-05; [the campaign report](design/lean-model-mutation-campaign-2026-12.md)
  § 14) on `main` every Sunday at 03:37 UTC. A manual dispatch runs on the
  selected ref. It installs the repository-pinned Lean toolchain as
  the Lean validation job does and runs `scripts/run-lean-model-mutants.ps1`
  once with `-OverlapCorpora`. Scheduled runs and the default dispatch measure
  every mutant of every group. A dispatch can also select one group or name
  mutants (comma-separated). After the model and corpus imports build,
  HostParent runs alongside the other three corpora, which run in sequence.
  All four finish before controls run or the next candidate starts. Local
  invocations stay sequential by default. A failed baseline or a verdict
  that misses the catalog's `Expect`, `RequiredKillers` or `Witnesses` fails
  the job. The runner lists these problems in the job summary.
  After a failure, a timeout or a
  cancellation the upload step attempts to preserve `artifacts/validation/`
  (the run record, every candidate's logs, and `results.json` and `summary.md`
  when the run got that far) for 30 days. The budget is one runner and a
  240-minute job. The campaign step allows 230 minutes, leaving setup and the
  upload to share the remaining time. The report's § 14 derives that budget,
  [§ 18 records the first scheduled run](design/lean-model-mutation-campaign-2026-12.md#18-the-first-weekly-run-on-github-2026-12-06)
  and [§ 25 covers the timeout and scheduling change](design/lean-model-mutation-campaign-2026-12.md#25-weekly-timeout-and-corpus-scheduling-2026-12-14).
- `.github/workflows/release.yml` is manual-only. Dispatch it from `main` with
  the version already present in `KatLangVersion.props`. A push, merge, or tag
  never publishes a release automatically.
- The release workflow validates the exact dispatched commit, builds and runs
  the NativeAOT CLI on native Windows/Linux/macOS x64 and ARM64 runners,
  packages the tested executable with the root `LICENSE`, `NOTICE`, and
  `PATENTS` files plus the exact restored RID-specific .NET runtime pack's MIT
  license and third-party notices, collects all six archives, produces
  `SHA256SUMS`, and only then creates the tag and publishes the GitHub Release.
  Runtime/ILCompiler pack identities and versions come from the publish output's
  `project.assets.json`, never from the machine-wide SDK root. The shipped
  projects currently have no external `PackageReference`; adding one requires
  explicit release-notice review and an update to the pinned CI policy. Unix
  archives store the CLI as mode `0755` and every text document as mode `0644`.
- `KatLangVersion.props` remains authoritative. Workflow code must never pass
  an MSBuild version override, create/move an existing version tag, or replace
  an existing release.
- Normal jobs have `contents: read`. Only the final publication job has
  `contents: write`; workflows use no user-managed secrets. External actions
  are pinned to immutable commit SHAs and `.github/dependabot.yml` proposes
  reviewable GitHub Actions pin updates.
- Every .NET job installs its SDK through the local action
  `.github/actions/setup-baseline-dotnet`, which passes the exact `global.json`
  `sdk.version` to `setup-dotnet`; that action's own `global-json-file` input
  maps `rollForward: latestMajor` to the LTS channel, which can be older than
  the baseline. A local action's directory must be listed in
  `.github/dependabot.yml`, whose `/` covers only the workflows.


## Public API baseline and release version

- `dotnet/tests/KatLang.Formatting.PublicApi.Tests/PublicApiBaseline.txt` is the checked-in, deterministic rendering of the COMPILED public surface of the `KatLang` assembly — the one assembly the NuGet package ships — reflected by `PublicApiSurfaceRenderer` in that deliberately non-friend test project: every exported type plus consumer-reachable protected nested types, with base/interfaces, generics and constraints; every consumer-visible member with parameter names, modifiers, defaults, nullable annotations and nullable-flow attributes; and every public enum member with its exact numeric value. `PublicApiBaselineTests` compares exactly and never rewrites; a difference is a NuGet surface change. Record an intentional change by regenerating it ([testing-and-validation.md](testing-and-validation.md) § Regenerating generated artifacts) and review the diff as the compatibility review. Regenerating the baseline never changes the release version; the focused hand-written contracts in that project (`PublicElaborationSurfaceTests`, `PublicFormatterExtensionTests`, `HostApiContractTests`) stay beside it.
- The public surface is LAYERED and deliberate (September 2026 public API audit): the primary host API (`KatLangEngine`, `RunOptions`, `RunResult`, `Result`, `KatLangError`/`KatLangErrorCode`), host extensibility (`HostOperation`/`HostOperations`, `OutputFormatter`/`BoundedOutputWriter`), analysis (`Parser`, `Lexer`/`Token`, `Semantics`), host tooling (`KatLang.CodeLink` with its library-produced `CodeLinkEncoding`/`CodeLinkDecoding` results: KatLang's own katlang.org code-link format, `docs/design/code-link-format.md` — C#-only, no language semantics, its coder and model internal; the format, its primer and its fixtures are FROZEN, and a new format version is the owner's decision, never part of a language change), and the low-level `Evaluator` over the Lean-shaped AST — which evaluates a host-built `Expr` as-is and is never a source runner. Implementation machinery stays internal and is pinned so by name in `HostApiContractTests` (a baseline regeneration cannot bless re-exposing it): the signature and binding planners (`Signatures/`), the evaluator's value views on `Result` (spread/structure/selection/value-count views, `Normalize`, the UNBOUNDED atom projections — hosts use the bounded `RunResult.Success.TryGetHostAtoms` / `Evaluator.RunFlat`), `SemanticModel` construction, message builders, and compatibility shims. Source, evaluator, and configuration entry points validate their direct CLR arguments (host-built AST payloads remain an advanced caller contract) (`ArgumentNullException`, never a `NullReferenceException`); async entry points deliver every exception through the returned task; each `Evaluator` entry family has exactly one overload per arity (no positional-`null` ambiguity). `RunResult` variants and `ParseResult` are library-produced records with internal constructors and get-only payloads; hosts read/deconstruct them and construct `Result` values for host callbacks. `RunFlat`/`RunFlatAsync` accept host operations through the same bounded projection as their ordinary forms. The package ships its XML documentation — any documentation diagnostic that means a comment is wrong (unresolvable or ambiguous cref, bad param/paramref) is a build error, so docs cannot name a removed API — and is `IsAotCompatible` (trim/AOT analyzers on every build).
- `KatLangVersion.props` is the ONE place the release version is written. `dotnet/src/KatLang/KatLang.csproj` (package and assembly version), `dotnet/src/KatLang.CLI/KatLang.CLI.csproj` (which builds against the KatLang PROJECT, so it cannot lag onto a previously published package) and `dotnet/tests/KatLang.CLI.Tests` (which bakes the value in as `IntendedKatLangVersion` assembly metadata — build intent, never read from the KatLang assembly under test) derive from it. `ReleaseVersionSourceTests` rejects any other version literal in an MSBuild file and any in-repository `PackageReference` to KatLang; the CLI version tests compare the loaded runtime, the CLI assembly and `--version` against the intended metadata, so a stale or mismatched artifact fails rather than passing against itself.
