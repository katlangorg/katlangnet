using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;
using KatLang.Tests.LanguageSpec;

namespace KatLang.Tests;

/// <summary>
/// VAL-03 (Q-50, owner decision recorded 2026-11-30): A SEQUENCE WITH ONE ITEM IS THAT ITEM WHEREVER
/// A KATLANG VALUE IS OBSERVED; A LIST RETAINS ITS BOUNDARY AT EVERY LENGTH.
///
/// <para>The Lean evaluator has the theorem (<c>runResult_canonical</c>,
/// <c>lean/KatLangArityLaws/CanonicalValuesProduction.lean</c>). Nothing proves it of the C#
/// evaluator: this class is C# EVIDENCE, on stated programs and on the executable-specification
/// corpus. It pins the guarantee where a program can observe it — in the result, and INSIDE the
/// program through equality, selection, <c>count</c> and structural patterns — on the synchronous
/// evaluator and on the asynchronous twin, and it pins that nothing is read to establish it.</para>
///
/// <para>Parentheses around one ordinary expression are erased by the parser, so <c>(7) == 7</c>
/// alone exercises no evaluator rule. The capture examples spread a computed supply.</para>
///
/// <para>The canonical cases are <c>captured-supply-of-one-item-is-that-item</c>,
/// <c>collecting-parameter-receives-a-list-at-every-length</c> and
/// <c>one-row-capture-is-the-row-and-a-list-keeps-it</c> of
/// <c>conformance/features/sequence-construction.json</c>, which Lean checks too; host returns are
/// <c>Hosting/HostOperationNormalizationTests</c>.</para>
/// </summary>
public class CanonicalSequenceGuaranteeTests
{
    private const string CaptureItems = "CaptureItems(items) = (items*)\n";
    private const string Gather = "Gather(*items) = items\n";
    private const string Table = "Row = ('Ada', 10)\nCaptured = ([Row]*)\nRows = [Row]\n";

    private static string Neutral(string source)
        => SemanticExplorerHarness.Observe("canonical-sequence", source).Neutral;

    /// <summary>
    /// The asynchronous TWIN family's own counted result (an async-capable cache forces the twin: a
    /// public <c>RunAsync</c> without asynchronous work takes the synchronous evaluator and would
    /// say nothing about the twin), awaited with the harness's bounded await.
    /// </summary>
    private static async Task<EvalResult<Evaluator.CountedResult>> RunOnTheAsyncTwin(string source)
        => await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedAsync(
                AsyncEvaluationHarness.Ast(source),
                new PassThroughAsyncZeroArgPropertyResultCache()));

    /// <summary>The neutral observation of the asynchronous twin, read from its own result tree.</summary>
    private static async Task<string> NeutralOnTheAsyncTwin(string source)
        => AsyncEvaluationHarness.NeutralOf(await RunOnTheAsyncTwin(source));

    /// <summary>
    /// The value is its own normal form (<see cref="Result.Normalize"/> returns a canonical value AS
    /// ITSELF) and holds no one-item sequence node at any depth, inside list elements included.
    /// </summary>
    private static void AssertCanonical(Result value, string context)
    {
        Assert.True(SemanticExplorerHarness.SingletonNodeCount(value) == 0,
            $"{context}: {SemanticExplorerHarness.Neutral(value)} holds a one-item sequence.");
        Assert.True(ReferenceEquals(value, value.Normalize()),
            $"{context}: {SemanticExplorerHarness.Neutral(value)} is not its own normal form.");
    }

    // ── 1. A capture of a variable number of items ──────────────────────────

    [Theory]
    [InlineData("CaptureItems([])", "ok raw=S[] n=1")]
    [InlineData("CaptureItems([7])", "ok raw=7 n=1")]
    [InlineData("CaptureItems([7, 8])", "ok raw=S[7, 8] n=1")]
    [InlineData("CaptureItems([[7]])", "ok raw=L[7] n=1")]
    [InlineData("[CaptureItems([7]), [7]]", "ok raw=L[7, L[7]] n=1")]
    [InlineData("CaptureItems([(7, 8)])", "ok raw=S[7, 8] n=1")]
    [InlineData("CaptureItems([()])", "ok raw=S[] n=1")]
    [InlineData("CaptureItems([[]])", "ok raw=L[] n=1")]
    public async Task CapturedSupply_OfZeroOneOrSeveralItems_IsEmptyTheItemItselfOrOneSequence(string row, string expected)
    {
        Assert.Equal(expected, Neutral(CaptureItems + row));
        Assert.Equal(expected, await NeutralOnTheAsyncTwin(CaptureItems + row));
    }

    [Fact]
    public void CapturedSupply_Rows_AreTheDecisionsExpectedRows()
    {
        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run(
            CaptureItems + "\nCaptureItems([])\nCaptureItems([7])\nCaptureItems([7, 8])\nCaptureItems([[7]])\n[CaptureItems([7]), [7]]"));

        Assert.Equal("()\n7\n(7, 8)\n[7]\n[7, [7]]", success.ToDisplayString().ReplaceLineEndings("\n"));
        Assert.Equal(5, success.OutputRows.Count);
        foreach (var row in success.OutputRows)
            AssertCanonical(row, "captured row");
    }

    /// <summary>
    /// The example the Q-50 record added to VAL-03 of <c>docs/constitution/constitution.md</c>, as it
    /// is written there: two declarations and two output rows, nine slots (no test reads the
    /// document, so this row is its pin).
    /// </summary>
    [Fact]
    public async Task ConstitutionExample_HoldsAsWritten()
    {
        const string Example =
            "CaptureItems(items) = (items*)\n" +
            "Gather(*items) = items\n" +
            "CaptureItems([]), CaptureItems([7]), CaptureItems([7, 8]), CaptureItems([[7]]), [CaptureItems([7]), [7]]\n" +
            "Gather(), Gather(7), Gather(7, 8), Gather((7, 8))";
        const string Expected = "ok raw=S[S[], 7, S[7, 8], L[7], L[7, L[7]], L[], L[7], L[7, 8], L[S[7, 8]]] n=9";

        Assert.Equal(Expected, Neutral(Example));
        Assert.Equal(Expected, await NeutralOnTheAsyncTwin(Example));
    }

    // ── 2. A collecting parameter always receives a list ────────────────────

    [Theory]
    [InlineData("Gather()", "ok raw=L[] n=1")]
    [InlineData("Gather(7)", "ok raw=L[7] n=1")]
    [InlineData("Gather(7, 8)", "ok raw=L[7, 8] n=1")]
    [InlineData("Gather((7, 8))", "ok raw=L[S[7, 8]] n=1")]
    [InlineData("Gather(())", "ok raw=L[S[]] n=1")]
    [InlineData("Gather([7])", "ok raw=L[L[7]] n=1")]
    public async Task CollectingParameter_ReceivesAList_AtEveryLength(string row, string expected)
    {
        Assert.Equal(expected, Neutral(Gather + row));
        Assert.Equal(expected, await NeutralOnTheAsyncTwin(Gather + row));
    }

    [Fact]
    public void CollectingParameter_OfOneItem_IsNeverThatItem()
    {
        Assert.Equal("ok raw=true n=1", Neutral(Gather + "Gather(7) == [7]"));
        Assert.Equal("ok raw=false n=1", Neutral(Gather + "Gather(7) == 7"));
        Assert.Equal("ok raw=1 n=1", Neutral(Gather + "Gather(7).count"));
        Assert.Equal("ok raw=0 n=1", Neutral(Gather + "Gather().count"));
        // One tuple supplied as one argument is ONE item.
        Assert.Equal("ok raw=1 n=1", Neutral(Gather + "Gather((7, 8)).count"));
    }

    // ── 3. The value is observed INSIDE the program ─────────────────────────

    [Theory]
    // The capture of a one-row table IS the row: position 0 is its first field.
    [InlineData("Captured[0]", "ok raw='Ada' n=1")]
    [InlineData("Captured[1]", "ok raw=10 n=1")]
    [InlineData("Captured == Row", "ok raw=true n=1")]
    [InlineData("Captured.count", "ok raw=2 n=1")]
    // The list of one row keeps the row whole.
    [InlineData("Rows[0]", "ok raw=S['Ada', 10] n=1")]
    [InlineData("Rows == Row", "ok raw=false n=1")]
    [InlineData("Rows == [Row]", "ok raw=true n=1")]
    [InlineData("Rows.count", "ok raw=1 n=1")]
    [InlineData("Rows[0] == Captured", "ok raw=true n=1")]
    public async Task OneRowTable_AsACaptureIsTheRow_AndAsAListKeepsTheRow(string row, string expected)
    {
        Assert.Equal(expected, Neutral(Table + row));
        Assert.Equal(expected, await NeutralOnTheAsyncTwin(Table + row));
    }

    [Fact]
    public void StructuralPatterns_SeeTheItemItself_NeverAOneItemSequence()
    {
        const string patterns = CaptureItems + "Sum((a, b)) = a + b\nFirst([x]) = x\n";

        // The captured supply of one tuple IS the tuple, so a sequence pattern opens its two fields.
        Assert.Equal("ok raw=7 n=1", Neutral(patterns + "Sum(CaptureItems([(3, 4)]))"));
        // A list pattern still sees a list of one element.
        Assert.Equal("ok raw=7 n=1", Neutral(patterns + "First([CaptureItems([7])])"));
        Assert.Equal("ok raw=S[3, 4] n=1", Neutral(patterns + "First([CaptureItems([(3, 4)])])"));

        // The captured supply of one number IS the number: no sequence reaches the sequence pattern,
        // so the call is the pattern's kind mismatch, not a one-field match.
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(patterns + "Sum(CaptureItems([7]))"));
        Assert.Equal(KatLangErrorCode.TypeMismatch, Assert.Single(failure.Errors).Code);
    }

    [Fact]
    public void ACallResultAndAPropertyValue_AreTheItemItself()
    {
        // A property and a call return a number directly, or several related values as one tuple.
        const string source =
            CaptureItems
            + "One = CaptureItems([7])\n"
            + "Two = CaptureItems([7, 8])\n"
            + "Pass(x) = x\n"
            + "\nOne + 1\nPass(One) == 7\nTwo.count\nPass(Two) == (7, 8)\n[One] == [7]";

        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
        Assert.Equal("8\ntrue\n2\ntrue\ntrue", success.ToDisplayString().ReplaceLineEndings("\n"));
    }

    // Canonicalization adds no demands. Constructing the list itself completes the elements.

    [Theory]
    [InlineData("[7, 1 / 0][0]", "err div0")]
    [InlineData("[7, 1 / 0].count", "err div0")]
    [InlineData("CaptureItems(items) = (items*)\n[CaptureItems([7]), 1 / 0][0]", "err div0")]
    [InlineData("Ignore(x) = 7\nIgnore([1 / 0])", "ok raw=7 n=1")]
    [InlineData("Gather(*items) = items.count\nGather(7, 1 / 0)", "ok raw=2 n=1")]
    public async Task ListConstructionCompletes_AndUnusedArgumentsStillWait(string source, string expected)
    {
        Assert.Equal(expected, Neutral(source));
        Assert.Equal(expected, await NeutralOnTheAsyncTwin(source));
    }

    // ── 5. The executable-specification corpus ──────────────────────────────

    /// <summary>
    /// Every case and standalone probe that the specification says succeeds must return a canonical
    /// value on both evaluators. The public synchronous entry also exposes the individual output rows.
    /// </summary>
    [Fact]
    public async Task EverySuccessfulResultOfTheSpecCorpus_IsCanonical_OnBothEvaluators()
    {
        foreach (var specCase in LanguageSpecCorpus.AllCases())
        {
            if (specCase.Outcome == SpecOutcome.Evaluates)
                await CheckProgram(specCase.Id, specCase.Source);

            // Each probe is a separate program, even when its parent fails to parse.
            for (var i = 0; i < specCase.Probes.Count; i++)
            {
                var probe = specCase.Probes[i];
                if (probe.ExpectedNeutral.StartsWith("ok ", StringComparison.Ordinal))
                    await CheckProgram($"{specCase.Id}@probe{i}", probe.Probe);
            }
        }

        static async Task CheckProgram(string id, string source)
        {
            var run = KatLangEngine.Run(source);
            Assert.True(run is RunResult.Success, $"{id} (sync): {run.ToDisplayString()}");
            var success = (RunResult.Success)run;
            AssertCanonical(success.Value, $"{id} (sync)");
            foreach (var row in success.OutputRows)
                AssertCanonical(row, $"{id} (sync) row");

            var twin = await RunOnTheAsyncTwin(source);
            Assert.False(twin.IsError, $"{id} (async twin) failed.");
            AssertCanonical(twin.Value.Value, $"{id} (async twin)");
        }
    }
}
