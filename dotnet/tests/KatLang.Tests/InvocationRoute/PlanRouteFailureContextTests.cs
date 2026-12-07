using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;
using static KatLang.Tests.LoopDiagnosticParityAssertions;

namespace KatLang.Tests.InvocationRoute;

/// <summary>
/// ONLY A SUCCESSFUL PLAN ROUTE IS RETAINED (owner decision of 2026-12-04; Lean <c>NeedPlan.routeOf</c>,
/// <c>routeOf_fresh</c>; C# <c>Evaluator.PlanRouteOf</c> / <c>PlanRouteOfAsync</c>). A route-dependent operation
/// classifies a plan whose route is unset; a success is published (first writer wins), a failure is returned to
/// that operation with the context its own attempt gained and publishes nothing.
///
/// <para><b>Ordinary-source evidence.</b> Source observes the policy in the CONTEXT of a classification that
/// re-enters the same plan: resolving the receiver <c>T</c> of the captured <c>T.count()</c> projects the link
/// <c>N.Algorithm</c>, whose receiver <c>N</c> counts <c>R.Arguments</c> again while that projection is in flight.
/// The inner attempt meets the bare cycle (NEED-09). C# used to publish it, so the outer attempt returned it with
/// ONE <c>.count of R.Arguments</c> frame; Lean records nothing, so the outer attempt reports its own failure with
/// TWO. Kind, payload and span already agreed, so the shared-payload differential corpora could not see it.</para>
///
/// <para><b>The cross-engine table</b> (<see cref="Cases"/>): the reviewed witness, its <c>Invoke()</c> variant and
/// the earlier research witnesses RF-M0, RF-M2, RF-N1 and RF-N2 (each now carries Lean's frames), with the
/// two-plan and direct-call controls RF-N3 and RF-N0 (which always agreed) and the inert and successful controls of
/// the witness. <c>lean/CoreTests/PlanRouteFailureContext.lean</c> holds, for every case, the
/// <see cref="LeanAstEncoder"/> encoding of the source's elaborated AST and a guard on the same neutral tree;
/// <see cref="LeanTable_HoldsTheSameProgramAndExpectation"/> checks that it does. The neutral tree lists EVERY
/// frame, outermost first, then the leaf with its payload: unlike the shared-payload contract (FORMAL-06), it
/// omits nothing. Beyond it, each failing case pins the complete C# error — every frame's span — as one tree on
/// every route, and the public diagnostic on the synchronous and asynchronous engines.</para>
///
/// <para>The synthetic retry — a receiver that fails while in flight, completes, and is classified again — is
/// <c>InvocationPlanTests.Route_TemporarilyFailingReceiver_IsClassifiedAgainAfterItCompletes</c>. The seam lets
/// evaluation continue after a failed attempt. None of the source cases exercises that retry. Its Lean counterpart
/// (December 2026) is the table's FINAL-HEAP section: the witness's plan ends with route <c>none</c>, production
/// classification from that heap fails again and records nothing, and a synthetic stand-in classifier on the same heap
/// records nothing on failure and its route on a later success; <see cref="NestedWitness_EndsWithNoRoute"/> observes the
/// same unset route and failing re-classification in C#, and <see cref="LeanTable_GuardsTheFinalHeapOfTheNestedWitness"/>
/// keeps those guards in the Lean file.</para>
/// </summary>
public class PlanRouteFailureContextTests
{
    private const string LeanTablePath = "lean/CoreTests/PlanRouteFailureContext.lean";

    /// <summary>The reviewed witness's declarations: <c>N</c>'s receiver projection re-enters <c>R</c>'s plan.</summary>
    private const string Nested = "Cap(meta op) = op\nR = Cap(T.count())\nN = R.Arguments.count\nT = N.Algorithm\n";

    /// <summary>RF-M: the earlier research witness, an extension fallback <c>G</c> instead of the builtin.</summary>
    private const string NestedExtension = "Cap(meta op) = op\nG(t, x) = x\nR = Cap(T.G(1))\nN = R.Arguments.count\nT = N.Algorithm\n";

    /// <summary>RF-N: the re-entry passes through a call (<c>Use</c>) and the builtin <c>if</c>.</summary>
    private const string Through = "Cap(meta op) = op\nG(t, x) = x\nUse(r) = if(r.Arguments.count == 1, r, r)\nR1 = Cap(T.G(1))\nR2 = Use(R1)\nT = R2.Algorithm\n";

    internal sealed record FailureContextCase(string Id, string Source, string Expected, string? Public, SourceSpan? CycleSpan = null)
    {
        /// <summary>The Lean fixture's name: <c>prf</c> plus the id in PascalCase.</summary>
        public string LeanName
            => "prf" + string.Concat(Id.Split('-').Select(static word => char.ToUpperInvariant(word[0]) + word[1..]));
    }

    private const string Cycle = "Demand cycle: the argument depends on its own value while it is being evaluated.";

    // Each frame inherits the span of the projection that met the cycle: N.Algorithm or R2.Algorithm.
    private static readonly SourceSpan NestedSpan = new(4, 5, 4, 16);
    private static readonly SourceSpan ExtensionSpan = new(5, 5, 5, 16);
    private static readonly SourceSpan ThroughSpan = new(6, 5, 6, 17);

    internal static readonly FailureContextCase[] Cases =
    [
        // The reviewed witness: the outer attempt's own failure (two frames), not the inner attempt's (one).
        new("nested-count", Nested + "N",
            "dotCall .count of R.Arguments > dotCall .count of R.Arguments > demandCycle",
            "[4:5] while evaluating dotCall .count of R.Arguments: while evaluating dotCall .count of R.Arguments: " + Cycle, NestedSpan),
        new("nested-count-invoke", Nested + "R.Invoke()",
            "dotCall .Invoke of R > dotCall .count of T > dotCall .count of R.Arguments > demandCycle",
            "[4:5] while evaluating dotCall .Invoke of R: while evaluating dotCall .count of T: while evaluating dotCall .count of R.Arguments: " + Cycle, NestedSpan),
        // Inert control: obtaining and comparing the view needs no route.
        new("nested-count-inert", Nested + "R.Arguments == R.Arguments", "ok true", null),
        // Successful control: the same declarations with a receiver that does not re-enter the plan.
        new("nested-count-success", "Cap(meta op) = op\nR = Cap(T.count())\nN = R.Arguments.count\nT = [1, 2]\nN, R.Invoke()",
            "ok S[1, 2]", null),
        // RF-M0 / RF-M2.
        new("nested-extension", NestedExtension + "N",
            "dotCall .count of R.Arguments > dotCall .count of R.Arguments > demandCycle",
            "[5:5] while evaluating dotCall .count of R.Arguments: while evaluating dotCall .count of R.Arguments: " + Cycle, ExtensionSpan),
        new("nested-extension-invoke", NestedExtension + "R.Invoke()",
            "dotCall .Invoke of R > dotCall .G of T > dotCall .count of R.Arguments > demandCycle",
            "[5:5] while evaluating dotCall .Invoke of R: while evaluating dotCall .G of T: while evaluating dotCall .count of R.Arguments: " + Cycle, ExtensionSpan),
        // RF-N1 / RF-N2.
        new("through-call", Through + "R1.Arguments.count",
            "dotCall .count of R1.Arguments > call Use > call if > dotCall .count of r.Arguments > demandCycle",
            "[6:5] while evaluating dotCall .count of R1.Arguments: while evaluating call to Use: while evaluating call to if: while evaluating dotCall .count of r.Arguments: " + Cycle, ThroughSpan),
        new("through-call-invoke", Through + "R1.Invoke()",
            "dotCall .Invoke of R1 > dotCall .G of T > call Use > call if > dotCall .count of r.Arguments > demandCycle",
            "[6:5] while evaluating dotCall .Invoke of R1: while evaluating dotCall .G of T: while evaluating call to Use: while evaluating call to if: while evaluating dotCall .count of r.Arguments: " + Cycle, ThroughSpan),
        // RF-N3: a second, distinct plan of the same written form (agreed before the change).
        new("through-call-second-plan", Through + "Id(x) = x\nId(T.G(1))",
            "call Id > dotCall .G of T > call Use > call if > dotCall .count of r.Arguments > demandCycle",
            "[6:5] while evaluating call to Id: while evaluating dotCall .G of T: while evaluating call to Use: while evaluating call to if: while evaluating dotCall .count of r.Arguments: " + Cycle, ThroughSpan),
        // RF-N0: a direct call through the runtime alias, no route at all (agreed before the change).
        new("through-call-direct", Through + "T(5)",
            "call T > call Use > call if > dotCall .count of r.Arguments > demandCycle",
            "[6:5] while evaluating call to T: while evaluating call to Use: while evaluating call to if: while evaluating dotCall .count of r.Arguments: " + Cycle, ThroughSpan),
    ];

    public static TheoryData<string> CaseIds()
    {
        var data = new TheoryData<string>();
        foreach (var failureCase in Cases)
            data.Add(failureCase.Id);
        return data;
    }

    private static FailureContextCase CaseById(string id) => Cases.Single(failureCase => failureCase.Id == id);

    [Theory]
    [MemberData(nameof(CaseIds))]
    public async Task EveryRoute_ReportsTheTableTree(string id)
    {
        var failureCase = CaseById(id);
        var ast = Program(failureCase.Source);

        var plain = Evaluator.Run(ast);
        var (generic, _) = Evaluator.RunCountedObserved(ast, enableOptimizations: false);
        var (optimized, _) = Evaluator.RunCountedObserved(ast, enableOptimizations: true);
        var passThrough = new PassThroughAsyncZeroArgPropertyResultCache();
        var (twin, _) = await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(ast, zeroArgPropertyResultCache: passThrough));
        var suspending = new SuspendingAsyncZeroArgPropertyResultCache();
        var (suspended, _) = await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(ast, zeroArgPropertyResultCache: suspending));

        Assert.Equal(failureCase.Expected, Observe(plain));
        Assert.Equal(failureCase.Expected, Observe(generic));
        Assert.Equal(failureCase.Expected, Observe(optimized));
        Assert.Equal(failureCase.Expected, Observe(twin));
        Assert.Equal(failureCase.Expected, Observe(suspended));
        Assert.Equal(0, passThrough.SyncAccesses);
        Assert.Equal(0, suspending.SyncAccesses);

        // Beyond the neutral tree, the complete C# error — every context, payload and span — is one tree on
        // every route.
        if (plain.IsError)
        {
            var node = plain.Error;
            while (node is EvalError.WithContext frame)
            {
                Assert.Equal(failureCase.CycleSpan, frame.Span);
                node = frame.Inner;
            }
            Assert.Equal(failureCase.CycleSpan, Assert.IsType<EvalError.DemandCycle>(node).Span);
            var tree = DescribeErrorTree(plain.Error);
            Assert.Equal(tree, DescribeErrorTree(generic.Error));
            Assert.Equal(tree, DescribeErrorTree(optimized.Error));
            Assert.Equal(tree, DescribeErrorTree(twin.Error));
            Assert.Equal(tree, DescribeErrorTree(suspended.Error));
        }
    }

    [Theory]
    [MemberData(nameof(CaseIds))]
    public async Task PublicEngines_ReportTheSameDiagnostic(string id)
    {
        var failureCase = CaseById(id);
        var synchronous = KatLangEngine.Run(failureCase.Source);
        var asynchronous = await KatLangEngine.RunAsync(failureCase.Source);
        Assert.Equal(PublicText(synchronous), PublicText(asynchronous));
        if (failureCase.Public is { } expected)
            Assert.Equal(expected, PublicText(synchronous));
        else
            Assert.Equal(failureCase.Expected, PublicText(synchronous));
    }

    [Theory]
    [MemberData(nameof(CaseIds))]
    public void LeanTable_HoldsTheSameProgramAndExpectation(string id)
    {
        var failureCase = CaseById(id);
        var leanText = File.ReadAllText(Path.Combine(RepoRoot.Find(), LeanTablePath)).ReplaceLineEndings("\n");
        var fixture = LeanFixture(failureCase);
        Assert.True(
            leanText.Contains(fixture, StringComparison.Ordinal),
            $"{LeanTablePath} must hold the case '{id}' exactly as:\n{fixture}");
    }

    [Fact]
    public void LeanTable_HoldsNoCaseTheCSharpTableLacks()
    {
        var leanText = File.ReadAllText(Path.Combine(RepoRoot.Find(), LeanTablePath)).ReplaceLineEndings("\n");
        var leanNames = leanText.Split('\n')
            .Where(static line => line.StartsWith("#guard prfObserve ", StringComparison.Ordinal))
            .Select(static line => line["#guard prfObserve ".Length..].Split(' ')[0])
            .ToArray();

        Assert.Equal(Cases.Select(static failureCase => failureCase.LeanName), leanNames);
    }

    /// <summary>
    /// The reviewed witness with <c>Cap</c> handing its reference to a seam receiver as well (a test-only body that
    /// keeps <c>Cap</c>'s value): both classifications of the plan fail, the row reports the outer attempt's two
    /// frames, and the plan ends with no route — Lean's final heap for the witness (route <c>none</c>, VALUE
    /// suspended). Classified again after the run, it fails with its receiver's stored failure and still publishes
    /// nothing, twice — Lean's re-classification from the final heap (<see cref="LeanTable_GuardsTheFinalHeapOfTheNestedWitness"/>).
    /// An observation, not ordinary-source evidence: the seam only reads the plan.
    /// </summary>
    [Fact]
    public void NestedWitness_EndsWithNoRoute()
    {
        var plans = new List<Evaluator.InvocationPlan>();
        var operations = HostOperations.Create(HostOperation.Create(
            "Spy", (_, _) => throw new InvalidOperationException("Spy reached as an ordinary host operation"), "operation"));
        var seam = new InvocationPlanTestSeam(new Dictionary<string, Func<IReadOnlyList<NeedCell?>, Result>>
        {
            ["Spy"] = cells =>
            {
                var value = cells[0]!.Demand();
                Assert.True(value.IsOk);
                plans.Add(Assert.IsType<Result.CallReference>(value.Value.Value).Plan);
                return new Result.Atom(0);
            },
        });
        const string source = "Cap(meta op) = if(Spy(op) == 0, op, op)\nR = Cap(T.count())\nN = R.Arguments.count\nT = N.Algorithm\nN";
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        using (InvocationPlanTestSeam.Activate(seam))
        {
            var (result, _) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(parsed.Root), enableOptimizations: false,
                observations: new EvaluationObservations(), hostOperations: operations);
            Assert.True(result.IsError);
            Assert.Equal("dotCall .count of R.Arguments > dotCall .count of R.Arguments > demandCycle", NeutralTree(result.Error));
        }

        var plan = Assert.Single(plans);
        Assert.True(plan.NeedsRoute);
        Assert.Null(plan.RouteState);

        // Classified again after the run, the plan meets its receiver's stored failure (the projection `N.Algorithm` reads
        // N's completed cell) and publishes nothing, however often it is asked: Lean's final-heap guards
        // (`prfRetry prfNestedCount` applies the production classifier to the same plan twice).
        for (var attempt = 0; attempt < 2; attempt++)
        {
            var again = Evaluator.PlanRouteOf(plan);
            Assert.True(again.IsError);
            Assert.Equal(ReclassifiedFailure, NeutralTree(again.Error));
            Assert.Null(plan.RouteState);
        }
    }

    /// <summary>The reviewed witness's plan classified again after the run: its receiver's stored failure.</summary>
    private const string ReclassifiedFailure = "dotCall .count of R.Arguments > demandCycle";

    /// <summary>
    /// THE LEAN SIDE OF THE PAIRING: <c>PlanRouteFailureContext.lean</c> guards the final heap of the same witness — the plan
    /// cell ends with route <c>none</c> and is never run, the successful control records <c>.extension</c>, production
    /// classification again fails with <see cref="ReclassifiedFailure"/> and records nothing (twice), and on the same heap a
    /// synthetic stand-in classifier's failing attempt records nothing while a later succeeding attempt records its route:
    /// the Lean counterpart of the seam witness
    /// <c>InvocationPlanTests.Route_TemporarilyFailingReceiver_IsClassifiedAgainAfterItCompletes</c>. This test keeps those
    /// guards in the file, spelled with the failure C# reports (<see cref="NestedWitness_EndsWithNoRoute"/>).
    /// </summary>
    [Fact]
    public void LeanTable_GuardsTheFinalHeapOfTheNestedWitness()
    {
        var leanText = File.ReadAllText(Path.Combine(RepoRoot.Find(), LeanTablePath)).ReplaceLineEndings("\n");
        var failure = LeanAstEncoder.QuoteString(ReclassifiedFailure);
        Assert.Contains("#guard prfFinalPlan prfNestedCount == some (none, true)\n", leanText);
        Assert.Contains("#guard (prfFinalPlan prfNestedCountSuccess).map Prod.fst == some (some .extension)\n", leanText);
        Assert.Contains($"def prfStoredFailure : Sum String PlanRoute × Option PlanRoute :=\n  (.inl {failure}, none)\n", leanText);
        Assert.Contains("#guard prfRetry prfNestedCount [productionPlanRoute.classify, productionPlanRoute.classify]\n"
            + "  == some [prfStoredFailure, prfStoredFailure]\n", leanText);
        Assert.Contains("#guard prfRetry prfNestedCount [prfStandInFailure, prfStandInMember, prfStandInFailure]\n"
            + "  == some [(.inl \"demandCycle\", none), (.inr .call, some .call), (.inr .call, some .call)]\n", leanText);
    }

    /// <summary>The Lean table's text for one case: the encoded program, then its guard.</summary>
    internal static string LeanFixture(FailureContextCase failureCase)
    {
        var encoded = LeanAstEncoder.EncodeProgram(SourceProvenance.ParseValid(failureCase.Source).Root);
        return
            $"def {failureCase.LeanName} : Expr :=\n" +
            $"  {encoded}\n" +
            $"#guard prfObserve {failureCase.LeanName} == {LeanAstEncoder.QuoteString(failureCase.Expected)}\n";
    }

    private static string Observe(EvalResult<Result> result)
        => result.IsError ? NeutralTree(result.Error) : "ok " + SemanticExplorerHarness.Neutral(result.Value);

    private static string Observe(EvalResult<Evaluator.CountedResult> result)
        => result.IsError ? NeutralTree(result.Error) : "ok " + SemanticExplorerHarness.Neutral(result.Value.Value);

    private static string PublicText(RunResult run) => run switch
    {
        RunResult.Success success => "ok " + SemanticExplorerHarness.Neutral(success.Value),
        RunResult.EvalFailure failure => Assert.Single(failure.Errors).ToString(),
        _ => run.GetType().Name,
    };

    /// <summary>
    /// The neutral tree shared with the Lean table: EVERY frame, outermost first — a call frame with its callee, a
    /// dot-call frame with its member and receiver, a property frame with its name, any other frame verbatim — then
    /// the leaf with its payload. Nothing is omitted.
    /// </summary>
    private static string NeutralTree(EvalError error)
    {
        var parts = new List<string>();
        while (error is EvalError.WithContext context)
        {
            parts.Add(context.ErrorContext switch
            {
                CallContext call => $"call {call.CalleeDescription}",
                DotCallContext dotCall => $"dotCall .{dotCall.PropertyName} of {dotCall.ReceiverDescription}",
                PropertyEvaluationContext property => $"property {property.PropertyName}",
                var other => other.ToString(),
            });
            error = context.Inner;
        }

        parts.Add(error switch
        {
            EvalError.DemandCycle => "demandCycle",
            EvalError.ArityMismatch arity => $"arityMismatch {arity.Expected} {arity.Actual}",
            EvalError.TypeMismatch type => $"typeMismatch {type.Message}",
            EvalError.NotAnAlgorithm notAnAlgorithm => $"notAnAlgorithm {notAnAlgorithm.Description}",
            _ => $"other {error.GetType().Name}",
        });
        return string.Join(" > ", parts);
    }
}
