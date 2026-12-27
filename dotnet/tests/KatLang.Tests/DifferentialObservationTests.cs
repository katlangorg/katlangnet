using KatLang.Evaluation.Caching;
using KatLang.Tests.LanguageSpec;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

public class DifferentialObservationTests
{
    [Fact]
    public void PayloadChangesCannotHideBehindTheSameCategory()
    {
        EvalError expected = new EvalError.ArityMismatch(2, 1);
        foreach (var mutant in new EvalError[] { new EvalError.ArityMismatch(1, 1), new EvalError.ArityMismatch(2, 2), new EvalError.BadArity() })
        {
            Assert.Equal(SemanticExplorerHarness.ErrorCategory(expected), SemanticExplorerHarness.ErrorCategory(mutant));
            Assert.Throws<InvalidOperationException>(() => DifferentialErrors.RequireAgreement("mutant", expected, mutant));
        }
        DifferentialErrors.RequireAgreement("variadic", expected, new EvalError.VariadicArityMismatch("F", 2, 1));
        Assert.Throws<InvalidOperationException>(() => DifferentialErrors.RequireAgreement("branch",
            new EvalError.BranchArityMismatch("F", 2, 1), new EvalError.BranchOutputArityMismatch("F", 2, 1)));
    }

    [Fact]
    public void EveryErrorConstructorHasAnExplicitReviewedPolicy()
    {
        // Independent inventory, including both TypeMismatch policies (COLL-05).
        var contracts = DifferentialErrorContracts.All;
        Assert.Equal(31, contracts.Count);
        var hostNames = new[] { "EvaluationDepthExceeded", "EvaluationLoopNestingExceeded", "EvaluationStepLimitExceeded", "EvaluationStackExhausted",
            "CollectionSizeLimitExceeded", "MaterializationLimitExceeded", "StringSizeLimitExceeded", "StringMaterializationLimitExceeded",
            "DisplayLengthLimitExceeded", "AstDepthLimitExceeded", "AstCycleDetected", "ModuleRegionMaterializationFailed" };
        // Internal markers that are never a run outcome (META-S3-0b's non-initiating observation; the
        // marker an asynchronous twin run carries in place of a host exception or cancellation).
        var internalNames = new[] { "ObservationPending", "HostTermination" };
        var variants = typeof(EvalError).GetNestedTypes(System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.NonPublic)
            .Where(t => t.BaseType == typeof(EvalError)).ToArray();
        var expectedNames = contracts.Select(c => c.Error.GetType().Name).Distinct().Concat(hostNames).Concat(internalNames).Order().ToArray();
        Assert.Equal(expectedNames, variants.Select(t => t.Name).Order());
        foreach (var contract in contracts)
        {
            var observation = DifferentialErrors.Observe(contract.Error);
            Assert.Equal(contract.Policy, observation.Comparison);
            Assert.Equal(contract.Expected, observation.Payload);
            Assert.Equal(observation, DifferentialErrors.Observe(new EvalError.WithContext("ignored", contract.Error)));
        }
        foreach (var name in hostNames)
        {
            var error = (EvalError)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(variants.Single(t => t.Name == name));
            Assert.Equal(ErrorComparison.HostOnly, DifferentialErrors.Observe(error).Comparison);
            Assert.Null(DifferentialErrors.Observe(error).Payload);
        }
        Assert.Throws<System.Diagnostics.UnreachableException>(() => DifferentialErrors.Observe(EvalError.ObservationPending.Instance));
        Assert.Throws<System.Diagnostics.UnreachableException>(() => EvalError.ObservationPending.Instance.Code);
        Assert.Throws<System.Diagnostics.UnreachableException>(() => DifferentialErrors.Observe(EvalError.HostTermination.Marker));
        Assert.Throws<System.Diagnostics.UnreachableException>(() => EvalError.HostTermination.Marker.Code);
        // The Lean switches are exhaustive (no wildcard); every new Lean constructor must be classified too.
        var constructors = LeanConstructors("Error");
        // The 25 language error kinds. (26 until 2026-12-17, when Q-82 option B took the incomplete outcome of the
        // fuel-indexed evaluator core out of `Error`: the test below.)
        Assert.Equal(25, constructors.Length);
        foreach (var name in constructors)
            Assert.Contains("| ." + name, LeanObsTemplate.SharedDefinitions, StringComparison.Ordinal);
    }

    /// <summary>
    /// INCOMPLETION IS NO ERROR (RUN-03, Q-82 option B). Lean's live <c>Error</c> has no constructor for an evaluation that
    /// ran out of its fuel index; <c>EvalOutcome</c>, the outcome of one attempt, has exactly a value, an ordinary error and
    /// <c>incomplete</c>. The shared observations classify that third outcome themselves, and no <c>Error</c> observation
    /// names it. The retired constructor is named here only, as the sentinel that must not return.
    /// </summary>
    [Fact]
    public void LeanErrorHoldsNoIncompletenessSentinel()
    {
        Assert.DoesNotContain(LeanConstructors("Error"), name =>
            name.Contains("fuel", StringComparison.OrdinalIgnoreCase) || name.Contains("incomplete", StringComparison.OrdinalIgnoreCase)
            || name.Contains("exhausted", StringComparison.OrdinalIgnoreCase));
        Assert.Equal(["error", "ok", "incomplete"], LeanConstructors("EvalOutcome"));

        var root = RepoRoot.Find();
        var sentinel = new System.Text.RegularExpressions.Regex(@"\bfuelExhausted\b");
        Assert.DoesNotMatch(sentinel, File.ReadAllText(Path.Combine(root, "lean/KatLang.lean")));
        foreach (var path in Directory.GetFiles(Path.Combine(root, "lean"), "*.lean", SearchOption.AllDirectories))
        {
            if (!path.Contains($"{Path.DirectorySeparatorChar}.lake{Path.DirectorySeparatorChar}", StringComparison.Ordinal))
                Assert.False(sentinel.IsMatch(File.ReadAllText(path)), $"{Path.GetRelativePath(root, path)} names the retired constructor.");
        }

        // An incomplete route is classified as an outcome, before any error is read, and satisfies no completed expectation.
        var errorCategory = Between(LeanObsTemplate.SharedDefinitions, "partial def errCategory", "structure SharedErrorPayload");
        Assert.DoesNotContain("incomplete", errorCategory, StringComparison.Ordinal);
        foreach (var observer in new[] { "def obsOf", "def errorObsOf" })
            Assert.Contains($"{observer} (counted : EvalOutcome CountedResult) (plain : EvalOutcome Result)", LeanObsTemplate.SharedDefinitions, StringComparison.Ordinal);
        Assert.Contains("def publicationsOf (outcome : EvalOutcome Result)", LeanObsTemplate.CacheObservationDefinitions, StringComparison.Ordinal);
        var contracts = new System.Text.StringBuilder();
        LeanObsTemplate.AppendRunOutcomeContracts(contracts);
        Assert.Equal(LeanObsTemplate.RunOutcomeContractGuards,
            contracts.ToString().Split('\n').Count(line => line.StartsWith("#guard ", StringComparison.Ordinal)));
    }

    /// <summary>The constructor names of one <c>inductive</c> of <c>lean/KatLang.lean</c>, in declaration order.</summary>
    private static string[] LeanConstructors(string type)
    {
        var lean = File.ReadAllText(Path.Combine(RepoRoot.Find(), "lean/KatLang.lean"));
        var start = System.Text.RegularExpressions.Regex.Match(lean, $@"(?m)^inductive {type}\b.*where");
        Assert.True(start.Success, $"lean/KatLang.lean declares no inductive {type}.");
        var declaration = lean[start.Index..];
        declaration = declaration[..declaration.IndexOf("deriving Repr", StringComparison.Ordinal)];
        return System.Text.RegularExpressions.Regex.Matches(declaration, @"(?m)^  \| (\w+)").Select(m => m.Groups[1].Value).ToArray();
    }

    private static string Between(string text, string from, string to)
    {
        var start = text.IndexOf(from, StringComparison.Ordinal);
        var end = text.IndexOf(to, StringComparison.Ordinal);
        Assert.True(start >= 0 && end > start, $"The text holds no '{from}' before '{to}'.");
        return text[start..end];
    }

    [Theory]
    [InlineData("F(x, y) = x + y\nF(1)", "err", 2, 1)]
    [InlineData("1 / 0", "err", -1, -1)]
    [InlineData("A = 1", "err", -1, -1)]
    [InlineData("F(x) = x\nF(", "parseError", -1, -1)]
    public void FailureObservationAlwaysExecutesThePublicEngine(string source, string outcome, int expected, int actual)
    {
        var calls = 0;
        var observation = SemanticExplorerHarness.Observe("public-coverage", source, text => { calls++; return KatLangEngine.Run(text); });
        Assert.Equal(1, calls);
        Assert.Equal(outcome, observation.Outcome);
        if (expected >= 0) Assert.Equal(new SharedErrorPayload("arity", [], [expected, actual]), observation.ErrorPayload);
    }

    [Fact]
    public void WrongPublicPhaseCategoryOrPayloadIsRejected()
    {
        var source = "F(x, y) = x + y\nF(1)";
        var root = SourceProvenance.ParseValid(source).Root;
        var diagnostic = KatLangError.FromEvalError(new EvalError.ArityMismatch(2, 1));
        var success = KatLangEngine.Run("1");
        var mutants = new RunResult[] {
            new RunResult.ParseFailure([diagnostic]), new RunResult.NoProgramOutput(root, diagnostic), success,
            new RunResult.EvalFailure(root, [KatLangError.FromEvalError(new EvalError.DivByZero())]),
            new RunResult.EvalFailure(root, [KatLangError.FromEvalError(new EvalError.ArityMismatch(1, 1))]) };
        foreach (var mutant in mutants)
            Assert.Throws<InvalidOperationException>(() => SemanticExplorerHarness.Observe("public-mutant", source, _ => mutant));
        var invalidSource = "F(x) = x\nF(";
        foreach (var mutant in mutants.Where(r => r is not RunResult.ParseFailure))
            Assert.Throws<InvalidOperationException>(() => SemanticExplorerHarness.Observe("parse-mutant", invalidSource, _ => mutant));
        Assert.Throws<InvalidOperationException>(() => SemanticExplorerHarness.Observe("parse-diagnostic-mutant", invalidSource,
            _ => new RunResult.ParseFailure([diagnostic])));
        // A source-less front-end failure must also report exactly the parser's error codes, in order.
        var rejected = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(invalidSource));
        Assert.Equal("parseError", SemanticExplorerHarness.Observe("parse-control", invalidSource, _ => rejected).Outcome);
        var wrongCode = KatLangError.FromDiagnostic(new Diagnostic("wrong", DiagnosticSeverity.Error, null) { Code = DiagnosticCode.UnsupportedSemicolon });
        Assert.DoesNotContain(rejected.Errors, e => e.Code == wrongCode.Code);
        foreach (var errors in new KatLangError[][] { [wrongCode], [.. rejected.Errors, wrongCode], [] })
            Assert.Throws<InvalidOperationException>(() => SemanticExplorerHarness.Observe("parse-code-mutant", invalidSource,
                _ => new RunResult.ParseFailure(errors)));
        // Dynamic output absence inside a property is different from root output absence.
        Assert.IsType<RunResult.NoProgramOutput>(KatLangEngine.Run("A = 1"));
        Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("A = { X = 1 }\nA"));
        Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run("F(x) = missing\nF(1)"));
    }

    [Fact]
    public async Task CanonicalPayloadsAgreeOnAllEvaluatorAndPublicRoutes()
    {
        var cases = LanguageSpecCorpus.AllCases().Where(c => c.ExpectedErrorPayload is not null).ToArray();
        Assert.Equal(new[] {
            "argument-view-collected-middle-completes-for-take-zero", "argument-view-spread-count-precedes-position-demand",
            // HP-32a's controls HP-32f and HP-32g, promoted to portable conformance beside it (2026-12-07), were refused
            // with [A, exported] until the owner decision of 2026-12-12 (option B) and now return values, as does the
            // Option K case (recorded 2026-12-06); none of the three has an error payload.
            "binding-failure-outranks-repeated-name-conflict", "decon-argument-view-wrong-count-precedes-arguments",
            // Issue #207 / Q-84 (2026-11-28): the line above, a deconstructed argument view's wrong target count.
            "decon-arity-over", "decon-arity-under",
            // Q-46 (2026-11-28): an argument to a declaration with an empty parameter list, and the run-time demand a
            // closed empty list keeps for a reference it cannot supply.
            "empty-parameter-list-accepts-no-argument", "empty-parameter-list-never-gains-a-lifted-parameter",
            "fixed-call-preserves-boundaries", "fixed-empty-spread-zero-items", "grouped-runtime-member-value-arity", "need-closed-core-demand-is-runtime",
            "need-container-call-checks-cardinality-first", "need-selected-signature-payload", "need-variadic-minimum-payload",
            "need-wrong-arity-precedes-cell-demand",
            // COLL-05. Handwritten first-item expectations in the shared specification.
            "numeric-item-avg-first", "numeric-item-max-first", "numeric-item-min-empty-list", "numeric-item-min-first",
            "numeric-item-order-desc-first", "numeric-item-order-first", "numeric-item-sum-empty-sequence",
            "numeric-item-sum-example", "numeric-item-sum-first", "numeric-item-sum-inner", "numeric-item-sum-reference",
            "numeric-item-sum-scalar", "numeric-item-sum-sequence", "numeric-item-sum-spread",
            "numeric-item-sum-transformed", "numeric-item-sum-view-item",
            // Opening a reference to a missing root input asks for nothing, so the row that reads it reports it (2026-12-27).
            "open-reference-to-a-root-input-demands-nothing",
            "order-rejects-non-numeric",
            "output-spread-builtin-argument-is-spread-too", "output-spread-marked-call-as-loop-receiver",
            // The root's inferred names in reading order, `[M, item]`, in a program that admits a marker (2026-12-27).
            "output-spread-marker-in-a-member-cycle",
            "reduce-completes-input-and-initial-before-projection",
            // Q-42 (owner decision of 2026-11-28): a missing inferred root input stops the run at the first output row
            // that requires it. R-A covers the whole-root report when no output row requires a missing input.
            "root-input-bare-callable-row-keeps-its-arity-error", "root-input-captured-by-a-declaration-is-required-by-its-reader",
            "root-input-deconstruction-target-requires-its-source-inputs", "root-input-earlier-failing-row-wins",
            "root-input-lifted-rows-report-their-own-inputs", "root-input-nested-parameter-is-not-a-root-input",
            "root-input-no-output-row-requires-is-reported-first", "root-input-row-is-refused-on-entry",
            "root-input-row-names-every-input-it-requires", "root-input-rows-report-their-own-inputs",
            "root-input-spread-rows-are-ordered-like-other-rows", "root-input-stops-at-the-requiring-row",
            "root-input-unselected-reference-lets-earlier-list-fail", "root-input-unselected-reference-stops-on-row-entry",
            "root-input-unused-target-preempts-list-failure",
            "root-row-block-head-is-elaborated", "tick-argument-is-an-arity-error" }, cases.Select(c => c.Id).Order());
        foreach (var c in cases)
        {
            var ast = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(c.Source).Root);
            var counted = Evaluator.RunCounted(ast);
            Assert.True(counted.IsError);
            Assert.Equal(c.ExpectedErrorPayload, DifferentialErrors.Observe(counted.Error).Payload);
            var plain = Evaluator.Run(ast);
            Assert.True(plain.IsError);
            DifferentialErrors.RequireAgreement(c.Id, counted.Error, plain.Error);
            foreach (var optimized in new[] { false, true })
            {
                var route = Evaluator.RunCountedObserved(ast, enableOptimizations: optimized).Result;
                Assert.True(route.IsError);
                DifferentialErrors.RequireAgreement(c.Id, counted.Error, route.Error);
            }
            var twin = await Evaluator.RunCountedObservedAsync(ast, zeroArgPropertyResultCache: new SuspendingAsyncZeroArgPropertyResultCache());
            Assert.True(twin.Result.IsError);
            DifferentialErrors.RequireAgreement(c.Id, counted.Error, twin.Result.Error);
            SemanticExplorerHarness.RequireEngineFailure(c.Id, counted.Error, KatLangEngine.Run(c.Source));
            SemanticExplorerHarness.RequireEngineFailure(c.Id, counted.Error, await KatLangEngine.RunAsync(c.Source));
        }
    }

    [Fact]
    public void SupplementaryGuardCoverageCannotDisappear()
    {
        var artifact = SemanticExplorerLeanArtifactTests.GenerateArtifact();
        var kinds = System.Text.RegularExpressions.Regex.Matches(artifact,
            "(?m)^#guard errorObs .*kind := \"([^\"]+)\"")
            .GroupBy(m => m.Groups[1].Value).ToDictionary(g => g.Key, g => g.Count());
        var minimums = new Dictionary<string, int> {
            // X-29 / Q-36: the own/nested spread specials pin both categories at a spread operand.
            // STR-03 (2026-11-11): missingOutput 17 -> 16. The one guard that left is the special
            // `interpolationHoleWithoutOutput`, whose consumer (an interpolation hole) no longer exists;
            // the other sixteen are unchanged. No other kind lost a guard below its minimum.
            // The never-passing read of a member declared only inside clause branches (owner decision of 2026-12-11,
            // question 1 (a)): localOnlyProperty 1 -> 0, so the kind has no minimum. Its one guard was the special
            // `huntA7Dot1D04BranchMember`, which the front end now refuses before it runs, so it has no Lean program
            // (CorpusPartition_LeanExclusionsAreExactlyTheParseLevelCases); the evaluator's refusal of such a read is
            // pinned in NeverPassingReads.lean (`branchMemberRuntimeReceiver` and the witnesses' run guards).
            ["arity"] = 180, ["index"] = 90, ["div0"] = 12, ["spreadMissingOutput"] = 8,
            ["ambiguousOpen"] = 3, ["badArity"] = 3, ["missingOutput"] = 16,
            ["unresolvedImplicitParams"] = 1 };
        foreach (var (kind, minimum) in minimums)
            Assert.True(kinds.GetValueOrDefault(kind) >= minimum, $"Supplementary {kind} guards shrank below {minimum}.");
        var canonical = LanguageSpecArtifactsTests.GenerateArtifact();
        // Declaration-level output spreading (2026-11-14): 13 -> 15, the two output-spread-* error-payload cases.
        // The explicitly empty parameter list (Q-46, 2026-11-28): 15 -> 17, its two error-payload cases.
        // A deconstructed argument view's wrong target count (issue #207, Q-84, 2026-11-28): 17 -> 18.
        // Missing root inputs in output-row order (Q-42, 2026-11-28): 18 -> 30, its twelve error-payload cases.
        // Static exposure and returned callables (Option K, owner decision recorded 2026-12-06): 30 -> 31, its error-payload case.
        // The portable `.Algorithm` route controls HP-32f and HP-32g (2026-12-07): 31 -> 33.
        // Evaluation without detachment (owner decision of 2026-12-12, option B): 33 -> 30. Option K's case and the
        // two controls return values, so their error-payload guards left; their value and cache guards replace them.
        // COLL-05 adds 17 payloads. Every other canonical type mismatch explicitly guards absence.
        // Option E adds three div0, one arity and two unresolvedImplicitParams payloads.
        // The swapped reduce control is an ordinary type mismatch with no payload.
        // A marked declaration in a member cycle (2026-12-27): 53 -> 54, its unresolvedImplicitParams payload.
        // An opened reference to a missing root input (2026-12-27): 54 -> 55, its unresolvedImplicitParams payload.
        var guards = canonical.Split('\n').Where(l => l.StartsWith("#guard errorObs ", StringComparison.Ordinal)).ToArray();
        Assert.Equal(55, guards.Count(l => l.Contains(".matched (some ", StringComparison.Ordinal)));
        Assert.Equal(LanguageSpecCorpus.AllCases().Count(c => c.IsLeanRepresentable
            && c.ExpectedErrorCategory == "type" && c.ExpectedErrorPayload is null),
            guards.Count(l => l.EndsWith(".matched none", StringComparison.Ordinal)));
    }
}
