using KatLang.Evaluation.Caching;
using static KatLang.Tests.SixRouteAgreement;

namespace KatLang.Tests;

/// <summary>
/// A MISSING INFERRED ROOT INPUT STOPS THE RUN AT THE FIRST OUTPUT ROW THAT REQUIRES IT
/// (Constitution Q-42, owner decision of 2026-11-28; PAR-03, PAR-07, CALL-05, RUN-07). The program
/// root is never called, so an input that inference gave it has no value. Until this decision the
/// root was rejected before any row ran. Now its rows run in written order: a row that requires no
/// root input is evaluated, with its failures and effects, and evaluation stops on ENTRY to the first
/// row that requires one, with <see cref="EvalError.UnresolvedImplicitParams"/> naming exactly that
/// row's inputs at that row. Whole-program inference and formula lifting are unchanged, both error
/// categories stay (a bare root row naming a parameterized callable keeps that callable's own
/// <see cref="EvalError.ArityMismatch"/>), and every front-end error still blocks the run.
///
/// <para>The requirement is the FRONT END's, settled with the exposure classification
/// (<see cref="RootRowInputs"/>): the input a row reads, the argument of a call formula lifting
/// synthesized into it, a block written in it that captures the input, and a declaration it names
/// whose value captures the input. It is static, so a row requires its inputs whatever part of it
/// a run would demand, and it follows binding identity, so a nested owner's own parameter is never
/// a root input.</para>
///
/// <para>Each source program runs on the six routes of <see cref="SixRouteAgreement"/> — the sync
/// and async engines, the genuinely suspending twin, the generic and the optimized evaluator and
/// the forced twin — which must agree on the outcome, the error's code, message and position, and
/// the exact host-call log. <c>trace(x)</c> is a host operation that logs its call and returns
/// <c>x</c>, so an effect that ran is observed and one that did not is absent. Lean:
/// <c>missingRootInputs</c> / <c>rootRowGate?</c> in <c>runResultM</c>; the canonical cases are
/// <c>conformance/features/root-input-row-order.json</c>.</para>
/// </summary>
public class RootInputRowOrderTests
{
    private static async Task<Observation> FailsAsync(string source, KatLangErrorCode code, string span, params string[] hostCalls)
    {
        var observation = await OnEveryRouteAsync(source);
        Assert.True(observation.Kind == "err", $"expected {code}, got {observation}\nsource:\n{source}");
        Assert.Null(observation.Value);
        var error = Assert.Single(observation.Errors);
        Assert.StartsWith(code + ":", error, StringComparison.Ordinal);
        Assert.EndsWith("@ " + span, error, StringComparison.Ordinal);
        Assert.Equal(hostCalls, observation.HostCalls);
        return observation;
    }

    private static async Task SucceedsAsync(string source, string value, params string[] hostCalls)
    {
        var observation = await OnEveryRouteAsync(source);
        Assert.True(observation.Kind == "ok", $"expected ok {value}, got {observation}\nsource:\n{source}");
        Assert.Equal(value, observation.Value);
        Assert.Equal(hostCalls, observation.HostCalls);
    }

    /// <summary>
    /// The structured failure of <paramref name="source"/> on the synchronous evaluator and on the forced
    /// async twin, which must be the same report: names, context, position and inference notes.
    /// </summary>
    private static EvalError.UnresolvedImplicitParams Unresolved(string source, out EvalError outer)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var sync = Evaluator.RunCounted(program);
        var twin = Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache())
            .AsTask().GetAwaiter().GetResult().Result;
        Assert.True(sync.IsError && twin.IsError, $"expected a failure of:\n{source}");
        outer = sync.Error;
        var context = Assert.IsType<EvalError.WithContext>(outer);
        var contextOfTwin = Assert.IsType<EvalError.WithContext>(twin.Error);
        var parameters = Assert.IsType<ImplicitParameterContext>(context.ErrorContext);
        var unresolved = Assert.IsType<EvalError.UnresolvedImplicitParams>(context.Inner);
        var unresolvedOfTwin = Assert.IsType<EvalError.UnresolvedImplicitParams>(contextOfTwin.Inner);
        Assert.Equal(unresolved.ParamNames, unresolvedOfTwin.ParamNames);
        Assert.Equal(context.Span, contextOfTwin.Span);
        Assert.Equal(unresolved.ParamNames, parameters.ParamNames);
        Assert.Equal(0, parameters.ProvidedArgumentCount);
        Assert.Equal(context.Span, unresolved.Span);
        return unresolved;
    }

    private static string[] Names(string source) => [.. Unresolved(source, out _).ParamNames];

    // ── The owner's acceptance cases ────────────────────────────────────────

    [Fact]
    public async Task AnEarlierRowThatFails_IsTheRunsFailure()
        => await FailsAsync("A = x + 1\n1 / 0\nA + 0", KatLangErrorCode.DivisionByZero, "[2:1, 2:6)");

    [Fact]
    public async Task TheRequiringRowFirst_IsTheMissingInput_AndTheLaterDivisionIsNeverReached()
    {
        await FailsAsync("A = x + 1\nA + 0\n1 / 0", KatLangErrorCode.UnresolvedImplicitParams, "[2:1, 2:6)");
        // The same order with an observable later row: nothing after the requiring row runs.
        await FailsAsync("A = x + 1\nA + 0\ntrace(1) / 0", KatLangErrorCode.UnresolvedImplicitParams, "[2:1, 2:6)");
        Assert.Equal(["x"], Names("A = x + 1\nA + 0\n1 / 0"));
    }

    [Fact]
    public async Task AnEarlierRowsEffectHappensExactlyOnce_ThenTheRunFailsWithNoOutput()
    {
        var observation = await FailsAsync(
            "A = x + 1\ntrace(1)\nA + 0", KatLangErrorCode.UnresolvedImplicitParams, "[3:1, 3:6)", "trace(1)");
        Assert.Contains("Identifier 'x'", Assert.Single(observation.Errors), StringComparison.Ordinal);

        // The engine returns the failure alone: no partial successful output, no row counts.
        var log = new List<string>();
        var run = KatLangEngine.Run("A = x + 1\ntrace(1)\nA + 0", new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("trace", (args, _) => { log.Add("trace"); return args[0]; }, "x")),
        });
        var failure = Assert.IsType<RunResult.EvalFailure>(run);
        Assert.Equal(KatLangErrorCode.UnresolvedImplicitParams, Assert.Single(failure.Errors).Code);
        Assert.Equal(["trace"], log);
    }

    [Fact]
    public async Task RequiringRowBeforeTheEffect_NoTrace()
        => await FailsAsync("A = x + 1\nA + 0\ntrace(1)", KatLangErrorCode.UnresolvedImplicitParams, "[2:1, 2:6)");

    [Fact]
    public async Task ABareRootRow_KeepsTheCallablesOwnArityMismatch_AfterTheEarlierEffect()
    {
        // THE ROOT CLAUSE: the bare row is A's ordinary zero-argument value demand; x stays A's own parameter.
        var observation = await FailsAsync(
            "A = x + 1\ntrace(1)\nA", KatLangErrorCode.ArityMismatch, "[3:1, 3:2)", "trace(1)");
        Assert.Contains("Property 'A' expects 1 parameter", Assert.Single(observation.Errors), StringComparison.Ordinal);
        // An explicit call with an empty supply stays a call.
        await FailsAsync("A = x + 1\ntrace(1)\nA()", KatLangErrorCode.ArityMismatch, "[3:1, 3:4)", "trace(1)");
    }

    [Fact]
    public async Task ARowRequiresItsInputsOnEntry_FailuresInsideTheRowAreNotReordered()
        // The division is written before the input in the row; the row is refused on entry all the same.
        => await FailsAsync(
            "A = x + 1\ntrace(1)\n(1 / 0) + x", KatLangErrorCode.UnresolvedImplicitParams, "[3:1, 3:12)", "trace(1)");

    [Fact]
    public async Task OrdinaryFormulaLifting_StillSuppliesTheInput()
        => await SucceedsAsync("A = x + 1\nB = A + 0\nB(4)", "5");

    [Theory]
    [InlineData("trace(1)\nA = 1\nA = 2", "DuplicateProperty")]
    [InlineData("trace(1)\nF(a) = a\nF(b) = b", "DuplicateBranchPattern")]
    [InlineData("trace(1)\nF(*a, *b) = 1", "InvalidCollectingBinding")]
    [InlineData("trace(1)\nB = (1 +", "UnexpectedToken")]
    [InlineData("trace(1)\nopen Lib", "InvalidOpenDeclaration")]
    // A front-end error beside a missing root input: still no row runs.
    [InlineData("trace(1)\nx + 1\nA = 1\nA = 2", "DuplicateProperty")]
    public async Task AFrontEndError_StillPreventsEveryEffect(string source, string code)
    {
        var observation = await OnEveryRouteAsync(source);
        Assert.Equal("parse", observation.Kind);
        Assert.StartsWith(code + ":", observation.Errors[0], StringComparison.Ordinal);
        Assert.Empty(observation.HostCalls);
    }

    // ── Which row, which inputs ─────────────────────────────────────────────

    [Theory]
    // A direct root input.
    [InlineData("trace(1)\nx + 1", "[2:1, 2:6)", "x", "trace(1)")]
    // Rows on one line are rows all the same.
    [InlineData("trace(1), x + 1", "[1:11, 1:16)", "x", "trace(1)")]
    // A lifted input: the argument of the call formula lifting synthesized into the row.
    [InlineData("A = x + 1\ntrace(1)\nA + 0", "[3:1, 3:6)", "x", "trace(1)")]
    // Several rows with different inputs: the first requiring row reports its own, and only its own.
    [InlineData("trace(1)\nx + 1\ntrace(2)\ny + 2", "[2:1, 2:6)", "x", "trace(1)")]
    [InlineData("A = x + 1\nB = y + 2\ntrace(1)\nB + 0\nA + 0", "[4:1, 4:6)", "y", "trace(1)")]
    [InlineData("T = y + x\ntrace(1)\ny\nT\nx", "[3:1, 3:2)", "y", "trace(1)")]
    // A row that requires several inputs names them in signature order.
    [InlineData("trace(1)\ny + x\nx", "[2:1, 2:6)", "y,x", "trace(1)")]
    [InlineData("K = a - b\ntrace(1)\nK + 0", "[3:1, 3:6)", "a,b", "trace(1)")]
    public async Task TheFirstRequiringRow_ReportsItsOwnInputs_AtItsOwnPosition(string source, string span, string names, string hostCalls)
    {
        await FailsAsync(source, KatLangErrorCode.UnresolvedImplicitParams, span, hostCalls.Split(" | "));
        Assert.Equal(names.Split(','), Names(source.Replace("trace(1)", "1").Replace("trace(2)", "2")));
    }

    [Theory]
    // A spread row that emits no value, and one that emits several, are rows like any other.
    [InlineData("E = ()\ntrace(1)\nE*\ntrace(2)\nx", "[5:1, 5:2)", "trace(1) | trace(2)")]
    [InlineData("P = 1, 2\ntrace(1)\nP*\ntrace(P)\nx", "[5:1, 5:2)", "trace(1) | trace(S[1, 2])")]
    // A spread row that requires an input is refused on entry.
    [InlineData("trace(1)\n[x, 2]*\ntrace(2)", "[2:1, 2:8)", "trace(1)")]
    [InlineData("trace(1)\nx*", "[2:1, 2:3)", "trace(1)")]
    public async Task SpreadRows_AreOrderedLikeEveryOtherRow(string source, string span, string hostCalls)
        => await FailsAsync(source, KatLangErrorCode.UnresolvedImplicitParams, span, hostCalls.Split(" | "));

    // ── Capture by declaring scope: a declaration the row names requires the input ──

    [Theory]
    // `x` is written in a later row, so it is the ROOT's input and `A` reads it instead of owning it.
    [InlineData("A = x + 1\ntrace(1)\ntrace(2) + A\nx", "[3:1, 3:13)")]
    // A hoisted deconstruction right-hand side is a row of the root; its targets capture what it reads.
    [InlineData("a, b = x\ntrace(1)\ntrace(2) + a", "[3:1, 3:13)")]
    [InlineData("a, b = A + 0\nA = x + 1\ntrace(1)\nb", "[4:1, 4:2)")]
    // Through a member path, at any depth.
    [InlineData("Lib = { M = x + 1 }\ntrace(1)\nLib.M\nx", "[3:1, 3:6)")]
    [InlineData("P = { Q = { R = x + 1 } }\ntrace(1)\nP.Q.R\nx", "[3:1, 3:6)")]
    // Through an opened name.
    [InlineData("open Lib\nLib = { public M = x + 1 }\ntrace(1)\nM\nx", "[4:1, 4:2)")]
    // Through a chain of aliases.
    [InlineData("A = x + 1\nB = A\nC = { B }\ntrace(1)\nC\nx", "[5:1, 5:2)")]
    // A callable the row only passes on: the requirement is static, not demand-sensitive.
    [InlineData("F(k) = k + x\nIgnore(f) = 7\ntrace(1)\nIgnore(F)\nx", "[4:1, 4:10)")]
    // A block written in the row, and a declaration inside that block.
    [InlineData("trace(1)\n{ x * 2 }\nx", "[2:1, 2:10)")]
    [InlineData("trace(1)\n{ P = x + 1\n  P }\nx", "[2:1, 3:6)")]
    public async Task ARowThatNamesACapturingDeclaration_RequiresTheInput_OnEntry(string source, string span)
    {
        // Exactly the first effect: nothing inside the refused row runs, `trace(2)` included.
        await FailsAsync(source, KatLangErrorCode.UnresolvedImplicitParams, span, "trace(1)");
        Assert.Equal(["x"], Names(source.Replace("trace(1)", "1").Replace("trace(2)", "2")));
    }

    // ── Binding identity, never spelling ────────────────────────────────────

    [Fact]
    public async Task ANestedOwnersParameter_IsNeverARootInput()
    {
        // F's written `x` and the root's inferred `x` are two bindings: the rows that call F run.
        await FailsAsync("F(x) = x + 1\ntrace(1)\nF(2)\ntrace(F(3))\nx",
            KatLangErrorCode.UnresolvedImplicitParams, "[5:1, 5:2)", "trace(1)", "trace(4)");
        // G owns its inferred `y`; the row requires only the root's `x`.
        await FailsAsync("G = { y + 1 }\ntrace(1)\ntrace(G(2))\nG(2) + x",
            KatLangErrorCode.UnresolvedImplicitParams, "[4:1, 4:9)", "trace(1)", "trace(3)");
        Assert.Equal(["x"], Names("G = { y + 1 }\nG(2) + x"));
        // A callback's parameter is its own.
        await FailsAsync("Inc(n) = n + 1\ntrace(1)\ntrace([1, 2].map(Inc))\nx",
            KatLangErrorCode.UnresolvedImplicitParams, "[4:1, 4:2)", "trace(1)", "trace(L[2, 3])");
    }

    [Fact]
    public async Task AParameterizedBlockInARow_KeepsItsOwnZeroArgumentDemand()
    {
        // The root has no input here: `x` is the block's own inferred parameter, and the block fails at
        // its own value demand, after the earlier row, as it always did (CALL-05).
        await FailsAsync("trace(1)\n{ x + 1 }", KatLangErrorCode.UnresolvedImplicitParams, "[2:1, 2:10)", "trace(1)");
        Assert.Null(SourceProvenance.ParseValid("1\n{ x + 1 }").Root.RootRowInputs);
        Assert.Empty(SourceProvenance.ParseValid("1\n{ x + 1 }").Root.ParameterPatterns);
    }

    // ── The requirement is static inside a row ──────────────────────────────

    [Theory]
    [InlineData("A = x + 1\ntrace(1)\nif(false, A + 0, trace(2))", "[3:1, 3:27)")]
    [InlineData("trace(1)\nif(true, trace(2), x)", "[2:1, 2:22)")]
    [InlineData("trace(1)\ntrace(false) and x", "[2:1, 2:19)")]
    [InlineData("Ignore(v) = 7\ntrace(1)\nIgnore(x) + trace(2)", "[3:1, 3:21)")]
    public async Task AnUnselectedBranch_AShortCircuitedOperand_AndAnUndemandedArgument_StillRequireTheInput(string source, string span)
        => await FailsAsync(source, KatLangErrorCode.UnresolvedImplicitParams, span, "trace(1)");

    // ── One root activation, one ordered evaluation ─────────────────────────

    [Fact]
    public async Task EarlierRows_ShareTheRootsOneActivation_AndItsCache()
    {
        // Count is evaluated once for the two earlier rows; the third row is refused on entry.
        await FailsAsync("Count = trace(7)\nCount\nCount + 1\nCount + x",
            KatLangErrorCode.UnresolvedImplicitParams, "[4:1, 4:10)", "trace(7)");
        // tick() advances through the earlier rows of the one run.
        await FailsAsync("trace(tick())\ntrace(tick())\nx",
            KatLangErrorCode.UnresolvedImplicitParams, "[3:1, 3:2)", "trace(1)", "trace(2)");
    }

    [Fact]
    public async Task TheGate_LeavesNoRowSourceBehind_OnTheEvaluatorRoutes()
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid("1\n2\nx").Root);
        var (result, budget) = Evaluator.RunCountedObserved(program);
        Assert.True(result.IsError);
        Assert.Null(budget.RootOutputRows);

        var (twin, twinBudget) = await Evaluator.RunCountedObservedAsync(
            program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(twin.IsError);
        Assert.Null(twinBudget.RootOutputRows);
    }

    [Fact]
    public async Task Cancellation_DuringAnEarlierRow_StaysCancellation()
    {
        foreach (var asynchronous in new[] { false, true })
        {
            using var cancellation = new CancellationTokenSource();
            var options = new RunOptions
            {
                HostOperations = HostOperations.Create(HostOperation.Create("stop", (_, _) =>
                {
                    cancellation.Cancel();
                    return new Result.Atom(1);
                })),
                EvaluationCancellationToken = cancellation.Token,
            };
            var thrown = asynchronous
                ? await Assert.ThrowsAnyAsync<OperationCanceledException>(() => KatLangEngine.RunAsync("stop()\nx + 1", options))
                : Assert.ThrowsAny<OperationCanceledException>(() => KatLangEngine.Run("stop()\nx + 1", options));
            Assert.Equal(cancellation.Token, thrown.CancellationToken);
        }
    }

    // ── Blame and inference provenance ──────────────────────────────────────

    [Fact]
    public void TheReport_NamesTheRowsInputs_WithTheirInferenceNotes()
    {
        // The lifted input was inferred in A's body; the report is at the requiring row and keeps that origin.
        var lifted = Unresolved("A = x + 1\n1\nA + 0", out var outer);
        Assert.Equal(["x"], lifted.ParamNames);
        Assert.Equal("[3:1, 3:6)", outer.Span.ToString());
        var note = Assert.Single(lifted.InferredImplicitParameters!);
        Assert.Equal("x", note.Name);
        Assert.Equal("[1:5, 1:6)", note.Span.ToString());

        // The row's inputs only, in signature order, each with its own note; `z` belongs to a later row.
        var several = Unresolved("K = a - b\n1\nK + 0\nz", out _);
        Assert.Equal(["a", "b"], several.ParamNames);
        Assert.Equal(["a", "b"], several.InferredImplicitParameters!.Select(static n => n.Name));
    }

    [Fact]
    public async Task TheMessage_CountsTheRowsInputs_NotTheRootsWholeSignature()
    {
        var observation = await FailsAsync("trace(1)\nx + 1\ny + 2", KatLangErrorCode.UnresolvedImplicitParams, "[2:1, 2:6)", "trace(1)");
        var error = Assert.Single(observation.Errors);
        Assert.Contains("Identifier 'x' does not resolve", error, StringComparison.Ordinal);
        Assert.Contains("(expected 1 argument, got 0)", error, StringComparison.Ordinal);
        Assert.DoesNotContain("'y'", error, StringComparison.Ordinal);
    }

    [Fact]
    public async Task AMisspelledMemberOfAKnownReceiver_KeepsItsPreciseLocationAndSuggestion()
    {
        var observation = await FailsAsync(
            "trace(1)\nMath.Ceiling(2.1)", KatLangErrorCode.UnresolvedImplicitParams, "[2:6, 2:13)", "trace(1)");
        var error = Assert.Single(observation.Errors);
        Assert.Contains("Property 'Ceiling' was not found on `Math`", error, StringComparison.Ordinal);
        Assert.Contains("Did you mean 'Math.Ceil'?", error, StringComparison.Ordinal);
    }

    [Fact]
    public async Task ALiftedMemberTypo_ReportsTheRequiringRow_AndRetainsItsDeclarationOrigin()
    {
        const string source = "P = Math.Ceiling(2.1)\ntrace(1)\nP + 1";
        var observation = await FailsAsync(source, KatLangErrorCode.UnresolvedImplicitParams, "[3:1, 3:6)", "trace(1)");
        Assert.Contains("Did you mean 'Math.Ceil'?", Assert.Single(observation.Errors), StringComparison.Ordinal);
        var note = Assert.Single(Unresolved(source.Replace("trace(1)", "1"), out _).InferredImplicitParameters!);
        Assert.Equal(new SourceSpan(1, 10, 1, 17), note.Span);
    }

    // ── What the decision leaves as it was ──────────────────────────────────

    [Fact]
    public async Task AnInputNoOutputRowRequires_IsStillReportedBeforeAnyRow_AtTheRowThatRequiresIt()
    {
        // No output row needs a missing input. The report points to the unused assignment's source.
        var observation = await FailsAsync("a, b = x\ntrace(1)", KatLangErrorCode.UnresolvedImplicitParams, "[1:8, 1:9)");
        Assert.Contains("Identifier 'x'", Assert.Single(observation.Errors), StringComparison.Ordinal);
        await FailsAsync("a, b = A + 0\nA = x + 1\ntrace(1)", KatLangErrorCode.UnresolvedImplicitParams, "[1:8, 1:13)");
        const string independent = "a, b = x\n5";
        Assert.Null(SourceProvenance.ParseValid(independent).Root.RootRowInputs);
        Assert.Equal(["x"], Names(independent));
    }

    private static Expr Trace(int value)
        => new Expr.Call(new Expr.Resolve("trace"), OutputBundle.Create([new Expr.Num(value)]));

    private static (string Outcome, string[] Log) RunHostBuilt(Algorithm.User root, bool asynchronous)
    {
        var log = new List<string>();
        var operations = HostOperations.Create(HostOperation.Create("trace", (args, _) => { log.Add("trace"); return args[0]; }, "x"));
        var program = new Expr.AlgorithmExpr(root);
        var result = asynchronous
            ? Evaluator.RunAsync(program, operations, limits: null, randomSeed: null, CancellationToken.None).GetAwaiter().GetResult()
            : Evaluator.Run(program, operations, limits: null, randomSeed: null, CancellationToken.None);
        var outcome = result.IsOk
            ? "ok " + Neutral(result.Value)
            : EvaluatorTestSupport.Innermost(result.Error) switch
            {
                EvalError.UnresolvedImplicitParams unresolved => $"unresolved [{string.Join(", ", unresolved.ParamNames)}]",
                var other => other.GetType().Name,
            };
        return (outcome, [.. log]);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AHostBuiltSignature_KeepsTheWholeRootReport_BeforeAnyRow(bool asynchronous)
    {
        // A host-built root states no row inputs, whatever its rows read: explicit or not, it is
        // reported whole, with every parameter, before any row — the earlier effect and the earlier
        // failure are never reached.
        foreach (var explicitList in new[] { true, false })
        {
            var root = new Algorithm.User(
                Parent: null,
                ParameterPatterns: Algorithm.NormalParameters(["x", "y"]),
                Opens: [],
                Properties: [],
                Output: OutputBundle.Create(
                [
                    Trace(1),
                    new Expr.Binary(BinaryOp.Div, new Expr.Num(1), new Expr.Num(0)),
                    new Expr.Binary(BinaryOp.Add, new Expr.Param("x"), new Expr.Num(1)),
                ]))
            {
                HasExplicitParameterList = explicitList,
            };
            Assert.Null(root.RootRowInputs);
            var (outcome, log) = RunHostBuilt(root, asynchronous);
            Assert.Equal("unresolved [x, y]", outcome);
            Assert.Empty(log);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void ACollectingOnlyHostBuiltRoot_StillBindsItsEmptySupplyAndRuns(bool asynchronous)
    {
        var root = new Algorithm.User(
            Parent: null,
            ParameterPatterns: [new CaptureParameterPattern("xs", Kind: ParameterKind.Collecting)],
            Opens: [],
            Properties: [],
            Output: OutputBundle.Create([Trace(1), new Expr.Call(new Expr.Resolve("count"), OutputBundle.Create([new Expr.Param("xs")]))]));
        var (outcome, log) = RunHostBuilt(root, asynchronous);
        Assert.Equal("ok S[1, 0]", outcome);
        Assert.Equal(["trace"], log);
    }

    [Fact]
    public void AnElaboratedRootWhoseFactsAreNotItsRows_KeepsTheWholeRootReport()
    {
        // A host that replaces the rows of an elaborated root keeps facts that no longer describe them:
        // they are ignored, never applied to other rows.
        var parsed = SourceProvenance.ParseValid("1\nx + 1").Root;
        Assert.NotNull(parsed.RootRowInputs);
        var edited = parsed with { Output = OutputBundle.Create([new Expr.Binary(BinaryOp.Div, new Expr.Num(1), new Expr.Num(0))]) };
        foreach (var asynchronous in new[] { false, true })
        {
            var (outcome, log) = RunHostBuilt(edited, asynchronous);
            Assert.Equal("unresolved [x]", outcome);
            Assert.Empty(log);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AHostEditToARootBodyOrSignature_DiscardsItsElaboratedRowRequirements(bool asynchronous)
    {
        var parsed = SourceProvenance.ParseValid("1 / 0\nx + 1").Root;
        var edits = new (Algorithm.User Root, string Names)[]
        {
            (parsed with { Output = [Trace(1), new Expr.Num(2)] }, "x"),
            (parsed with { ParameterPatterns = Algorithm.NormalParameters(["y"]) }, "y"),
            (parsed with { HasExplicitParameterList = true }, "x"),
            (parsed with { Properties = SourceProvenance.ParseValid("A = 1\nA").Root.Properties }, "x"),
            (parsed with { Opens = SourceProvenance.ParseValid("open Math\n1").Root.Opens }, "x"),
        };
        foreach (var (root, names) in edits)
        {
            Assert.Null(LeanAstEncoder.EncodeRootRowInputs(root));
            var (outcome, log) = RunHostBuilt(root, asynchronous);
            Assert.Equal($"unresolved [{names}]", outcome);
            Assert.Empty(log);
        }
    }

    // ── The examples the Constitution states (PAR-03, VAL-10, RUN-07) ───────

    [Theory]
    [InlineData("x + 1", "err UnresolvedImplicitParams", "")]
    [InlineData("trace(1), x + 1", "err UnresolvedImplicitParams", "trace(1)")]
    [InlineData("x + 1, trace(1)", "err UnresolvedImplicitParams", "")]
    [InlineData("trace(1), {z}", "err UnresolvedImplicitParams", "trace(1)")]
    [InlineData("A = x + 1\n1 / 0\nA + 0", "err DivisionByZero", "")]
    [InlineData("A = x + 1\nA + 0\n1 / 0", "err UnresolvedImplicitParams", "")]
    [InlineData("A = x + 1\ntrace(1)\nA + 0", "err UnresolvedImplicitParams", "trace(1)")]
    [InlineData("A = x + 1\ntrace(1)\nA", "err ArityMismatch", "trace(1)")]
    [InlineData("A = x + 1\ntrace(1)\n(1 / 0) + x", "err UnresolvedImplicitParams", "trace(1)")]
    [InlineData("A = x + 1\nB = A + 0\nB(4)", "ok 5", "")]
    [InlineData("x + 1\ny + 2", "err UnresolvedImplicitParams", "")]
    [InlineData("A = x + 1\nA\n1 / 0\nx", "err UnresolvedImplicitParams", "")]
    [InlineData("F(x) = x + 1\nF(2)\n1 / 0\nx", "err DivisionByZero", "")]
    [InlineData("a, b = x\ntrace(1)", "err UnresolvedImplicitParams", "")]
    [InlineData("a, b = x\ntrace(1)\na", "err UnresolvedImplicitParams", "trace(1)")]
    public async Task ConstitutionExamples_HoldAsWritten(string source, string outcome, string hostCalls)
    {
        var observation = await OnEveryRouteAsync(source);
        var observed = observation.Kind == "ok"
            ? "ok " + observation.Value
            : "err " + Assert.Single(observation.Errors).Split(':')[0];
        Assert.Equal(outcome, observed);
        Assert.Equal(hostCalls.Length == 0 ? [] : hostCalls.Split(" | "), observation.HostCalls);
    }

    [Fact]
    public void ConstitutionExamples_NameTheInputsTheyState()
    {
        // PAR-03: `x + 1` / `y + 2` reports `x` alone, and `A` / `1 / 0` / `x` reports `x` at the row `A`.
        Assert.Equal(["x"], Names("x + 1\ny + 2"));
        var captured = Unresolved("A = x + 1\nA\n1 / 0\nx", out var outer);
        Assert.Equal(["x"], captured.ParamNames);
        Assert.Equal("[2:1, 2:2)", outer.Span.ToString());
    }

    // ── The front-end fact ──────────────────────────────────────────────────

    private static string Facts(string source)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        return root.RootRowInputs is { } inputs
            ? string.Join(";", Enumerable.Range(0, root.Output.Count).Select(row => string.Join(",", inputs.NamesOf(row))))
            : "none";
    }

    [Theory]
    // No inferred root input: nothing is stored.
    [InlineData("1\n2", "none")]
    [InlineData("A = x + 1\nA(2)", "none")]
    [InlineData("A = x + 1\n1\nA", "none")]
    // Direct and lifted inputs, row by row, in signature order.
    [InlineData("1\nx + 1\ny + x\n2", ";x;x,y;")]
    // The root's signature follows first occurrence: `y` was lifted by an earlier row than `x`.
    [InlineData("A = x + 1\nB = y + 2\n1\nB + 0\nA + B", ";y;y,x")]
    // Captured by a declaration the row names, by a member path, an alias chain and a passed callable.
    [InlineData("A = x + 1\nA\nx", "x;x")]
    [InlineData("Lib = { M = x + 1\n  N = 2 }\nLib.N\nLib.M\nx", ";x;x")]
    [InlineData("A = x + 1\nB = A\nC = { B }\nC\nx", "x;x")]
    [InlineData("F(k) = k + x\nIgnore(f) = 7\nIgnore(F)\nF(1)\nx", "x;x;x")]
    // A hoisted deconstruction right-hand side: its targets require what it reads.
    [InlineData("a, b = x\n1\nb", ";x")]
    // A nested owner's own parameter is not the root's.
    [InlineData("F(x) = x + 1\nG = { y + 1 }\nF(2)\nG(3)\nx", ";;x")]
    // Static inside a row.
    [InlineData("if(false, x, 5)\n1", "x;")]
    // An input no output row requires: no row gate.
    [InlineData("a, b = x\n1", "none")]
    public void RootRowInputs_AreSettledByIdentity_PerWrittenRow(string source, string expected)
        => Assert.Equal(expected, Facts(source));

    [Fact]
    public void TheLeanEncoding_CarriesTheSameFacts()
    {
        // `b` is the root's own name (the last row writes it) and `a` is lifted, so the signature is (b, a);
        // the row `K + 0` requires `a` through the synthesized call and `b` through K, which reads the root's.
        var root = SourceProvenance.ParseValid("K = a - b\n1\nK + 0\nb").Root;
        Assert.Equal(["b", "a"], root.Params);
        Assert.Equal("[[], [\"b\", \"a\"], [\"b\"]]", LeanAstEncoder.EncodeRootRowInputs(root));
        Assert.Equal("(withRootRows case_x [[], [\"b\", \"a\"], [\"b\"]])", LeanAstEncoder.RunReference("case_x", LeanAstEncoder.EncodeRootRowInputs(root)));

        var plain = SourceProvenance.ParseValid("1\n2").Root;
        Assert.Null(LeanAstEncoder.EncodeRootRowInputs(plain));
        Assert.Equal("case_x", LeanAstEncoder.RunReference("case_x", LeanAstEncoder.EncodeRootRowInputs(plain)));
    }

    [Fact]
    public void RecordCopies_KeepTheFacts_AndRecordEqualityIgnoresThem()
    {
        var root = SourceProvenance.ParseValid("1\nx + 1").Root;
        var copy = root with { };
        Assert.NotNull(root.RootRowInputs);
        Assert.Same(root.RootRowInputs, copy.RootRowInputs);
        Assert.Equal(root, copy);

        // The facts ride on the publication the root already carries, never in a field of their own:
        // a copy without them is the same record, and the publication keeps every other part.
        var without = root with { };
        without.CompletedStructure = root.CompletedStructure! with { RootRowInputs = null };
        Assert.Null(without.RootRowInputs);
        Assert.Equal(root, without);
        Assert.Equal(root.GetHashCode(), without.GetHashCode());
        Assert.Same(root.CompletedStructure!.Facts, without.CompletedStructure!.Facts);
        Assert.Same(root.CompletedStructure.Entry, without.CompletedStructure.Entry);
        Assert.DoesNotContain(typeof(Algorithm.User).GetFields(
                System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Public),
            static field => field.FieldType.ToString().Contains(nameof(RootRowInputs), StringComparison.Ordinal));
    }
}
