using System.Globalization;
using System.Numerics;
using static KatLang.Tests.Randomness.SeededRun;

namespace KatLang.Tests.Randomness;

/// <summary>
/// A seed makes draw COUNT and ORDER observable, so these tests pin — with exact
/// seeded values — that the existing evaluation rules decide which random calls
/// execute: the zero-argument property cache, first-demand order of supplied
/// arguments after explicit spreads are formed (Model C, NEED-03/07), at-most-once
/// evaluation of written arguments (including the patterned-call
/// regression class), lazy <c>if</c> branches, callbacks in sequence order,
/// deconstruction, and the engine's order: the output, then <c>MinDecimalPlaces</c>, then
/// <c>MaxDecimalPlaces</c>.
///
/// <para>Every program draws through <c>R = Math.RandomInt(0, 4294967296)</c>: a 2^32
/// span divides 2^128, so each <c>R()</c> is exactly one un-rejected 128-bit draw
/// (two raw words) whose value is the LOW word modulo 2^32. Call k of a run therefore
/// returns reference word 2k, which makes "which draw did this position get" a direct
/// assertion against the test-side stream.</para>
/// </summary>
public class SeededEvaluationOrderTests
{
    private const long Seed = 0x5EED;

    private const string R = "R = Math.RandomInt(0, 4294967296)\n";

    /// <summary>The first <paramref name="count"/> draw values of the seed's stream, in draw order.</summary>
    private static Decimal128[] Draws(int count)
    {
        var words = Words(Seed);
        return Enumerable.Range(0, count).Select(_ => LowWordMod2Pow32(words)).ToArray();
    }

    private static Decimal128[] Run(string body) => [.. Atoms(R + body, Seed)];

    // ── Zero-argument property cache ──────────────────────────────────────────

    [Fact]
    public void PropertyStyleAccess_ReusesOneDraw_WhileExplicitCallsDrawAgain()
    {
        var d = Draws(3);

        // Fun, Fun: ONE evaluation, reused; the trailing R() proves only one draw
        // was consumed before it.
        Assert.Equal([d[0], d[0], d[1]], Run("Fun = R()\nFun, Fun, R()"));

        // Fun(), Fun(): explicit calls evaluate the body each time.
        Assert.Equal([d[0], d[1], d[2]], Run("Fun = R()\nFun(), Fun(), R()"));
    }

    [Fact]
    public void CacheHit_OfAMultiDrawProperty_ConsumesNoFurtherWords()
    {
        var d = Draws(3);

        // Both draws happen when the body evaluates; the hit replays them without
        // touching the stream, so the trailing R() is the THIRD draw.
        Assert.Equal([d[0], d[1], d[0], d[1], d[2]], Run("Fun = R(), R()\nFun, Fun, R()"));
    }

    [Fact]
    public void ExplicitCall_NeverReadsOrReplacesTheCachedEntry()
    {
        var d = Draws(3);

        // A = first draw (cached); A() = second draw (bypass, not stored); A again = the
        // cached first draw; R() = third.
        Assert.Equal([d[0], d[1], d[0], d[2]], Run("A = R()\nA, A(), A, R()"));
    }

    [Fact]
    public void LocalOnlyProperty_IsDrawnOncePerBindingContext()
    {
        // B() evaluates B fresh, but its ordinary reads of A still select F's
        // existing binding. A new activation of F establishes a different A.
        var d = Draws(3);
        var atoms = Run("F(x) = {\n    A = R() + x\n    B = A, A\n    B, B, B(), B()\n}\nF(0), R()");

        Assert.Equal([d[0], d[0], d[0], d[0], d[0], d[0], d[0], d[0], d[1]], atoms);
        Assert.Equal([d[0], d[0], d[1], d[1], d[2]],
            Run("F(x) = {\n A = R() + x\n A, A\n}\nF(0), F(0), R()"));
    }

    [Fact]
    public void SelfContainedProperty_ReadFromSeveralCalls_YieldsOneDrawForTheWholeRun()
    {
        var d = Draws(2);

        Assert.Equal([d[0], d[0], d[0], d[1]], Run("A = R()\nF(x) = A + x\nF(0), F(0), F(0), R()"));
    }

    // ── Argument demand order (formerly "Written order"; Model C, NEED-03/07) ──

    [Fact]
    public void CallArguments_DrawOnFirstDemand()
    {
        var d = Draws(4);

        Assert.Equal([d[0], d[1], d[2], d[3]], Run("F(a, b, c) = c, b, a\nF(R(), R(), R()), R()"));
    }

    [Fact]
    public void NestedCalls_DrawInEvaluationOrder()
    {
        var d = Draws(4);

        // Outer first argument, then the inner call's two arguments, then the row.
        Assert.Equal([d[0], d[1], d[2], d[3]], Run("H(a, b) = a, b\nH(R(), H(R(), R())), R()"));
    }

    [Fact]
    public void GroupedAndSpreadArguments_DrawOnceInWrittenOrder()
    {
        var d = Draws(3);

        Assert.Equal([d[0], d[1], d[2]], Run("P((x, y)) = x, y\nP((R(), R())), R()"));
        Assert.Equal([d[1], d[0], d[2]], Run("F(a, b) = b, a\nF((R(), R())*), R()"));
        Assert.Equal([d[1], d[0], d[2]], Run("S = R(), R()\nF(a, b) = b, a\nF(S*), R()"));
    }

    [Fact]
    public void UserWrapperOfBuiltinIf_FormsItsSpreadBeforeDemandingTheCondition()
    {
        var d = Draws(2);

        // Supply formation opens the spread slot first (draw 0); `if` then demands its condition
        // (draw 1) and selects the spread's item: the builtin and a user wrapper alike, since every
        // callee forms its supply the same way (constitution RAND-01, corrected 2026-10-09).
        Assert.Equal([d[0]], Run("if(R() >= 0, R()*, 0)"));
        Assert.Equal([d[0]], Run("F(c, a, b) = if(c, a, b)\nF(R() >= 0, R()*, 0)"));
        // Without the spread the wrapper's cells are demanded in first-demand order: c, then a.
        Assert.Equal([d[1]], Run("F(c, a, b) = if(c, a, b)\nF(R() >= 0, R(), 0)"));
    }

    [Fact]
    public void DeconstructionRightHandSide_IsDrawnOnce()
    {
        var d = Draws(3);

        Assert.Equal([d[0], d[1], d[0], d[1], d[2]], Run("x, y = R(), R()\nx, y, x, y, R()"));
    }

    [Fact]
    public void Callbacks_DrawInSequenceOrder()
    {
        var d = Draws(4);

        var mapped = Run("M(v) = v * 0 + R()\n[10, 20, 30].map(M)*, R()");
        Assert.Equal([d[0], d[1], d[2], d[3]], mapped);

        // reduce supplies (element, accumulator) to its reducer.
        var reduced = Run("Acc(v, total) = total + R()\nreduce((1, 2, 3), Acc, 0), R()");
        Assert.Equal([d[0] + d[1] + d[2], d[3]], reduced);
    }

    // ── Patterned-call single evaluation (historical regression class) ────────

    [Fact]
    public void PatternedCall_EvaluatesItsGroupedRandomArgumentExactlyOnce()
    {
        // The prepared call-argument path once evaluated a zero-parameter parenthesized
        // block twice (combined value + written-slot view). Under a seed a double
        // evaluation would consume four draws and shift the trailing R() to the
        // FIFTH; exactly one logical evaluation puts it at the third.
        var d = Draws(3);

        Assert.Equal([d[0], d[1], d[2]], Run("Pair((a, b)) = a, b\nPair((R(), R())), R()"));
        Assert.Equal([d[0], d[1], d[2]], Run("Pair((a, b)) = a, b\n(R(), R()).Pair, R()"));
        Assert.Equal([D(4), d[0], d[1], d[2]], Run("Pair((items, marker)) = items.count + marker * 0, marker\nPair((range(1, 4), R())), R(), R()"));
    }

    // ── Laziness ──────────────────────────────────────────────────────────────

    [Fact]
    public void BuiltinIf_DrawsTheConditionAndOnlyTheSelectedBranch()
    {
        var d = Draws(3);

        // Condition: first draw (always true); selected branch: second draw; the
        // unselected branch never draws, so the trailing R() is the third.
        Assert.Equal([d[1], d[2]], Run("if(R() >= 0, R(), R()), R()"));
        // Condition false: the THIRD written argument is the second draw.
        Assert.Equal([d[1], d[2]], Run("if(R() < 0, R(), R()), R()"));
        // A user clause family selects by pattern: only the matched body draws.
        Assert.Equal([d[0], d[1]], Run("C(0) = R()\nC(x) = R() * 0 - 1\nC(0), R()"));
    }

    // ── MinDecimalPlaces and MaxDecimalPlaces ─────────────────────────────────

    [Fact]
    public void MaxDecimalPlaces_IsEvaluatedAfterTheOutputRows_AndOccupiesTheLaterStreamPosition()
    {
        var words = Words(Seed);
        var expectedFraction = ReferenceRandomOracle.Random(words, D(0), D(1));
        var expectedDecimals = ReferenceRandomOracle.RandomInt(words, 2, 5);

        var success = Success("Math.Random(0, 1)\nMaxDecimalPlaces = Math.RandomInt(2, 5)", Seed);

        Assert.True(expectedFraction == Assert.Single(success.HostAtoms()));
        Assert.Equal((int)expectedDecimals, success.DisplayOptions.MaxDecimalPlaces);
        Assert.Null(success.DisplayOptions.MinDecimalPlaces);
        var rendered = Display(success);
        AssertRoundedTo(expectedFraction, (int)expectedDecimals, rendered);
        Assert.Equal(rendered, Display(Success("Math.Random(0, 1)\nMaxDecimalPlaces = Math.RandomInt(2, 5)", Seed)));
    }

    [Fact]
    public void MinDecimalPlaces_IsEvaluatedAfterTheOutputRows_AndOccupiesTheLaterStreamPosition()
    {
        var words = Words(Seed);
        var expectedFraction = ReferenceRandomOracle.Random(words, D(0), D(1));
        var expectedPlaces = ReferenceRandomOracle.RandomInt(words, 60, 65);

        var success = Success("Math.Random(0, 1)\nMinDecimalPlaces = Math.RandomInt(60, 65)", Seed);

        Assert.True(expectedFraction == Assert.Single(success.HostAtoms()));
        Assert.Equal((int)expectedPlaces, success.DisplayOptions.MinDecimalPlaces);
        Assert.Null(success.DisplayOptions.MaxDecimalPlaces);
        // A minimum alone never rounds: the drawn fraction is shown exactly, padded with zeros
        // to the drawn count (a Decimal128 carries at most 34 fractional digits here).
        var rendered = Display(success);
        Assert.Equal((int)expectedPlaces, rendered.Length - rendered.IndexOf('.', StringComparison.Ordinal) - 1);
        Assert.True(expectedFraction == Decimal128.Parse(rendered, System.Globalization.CultureInfo.InvariantCulture));
    }

    /// <summary>
    /// The engine reads <c>MinDecimalPlaces</c> and THEN <c>MaxDecimalPlaces</c>, whatever order
    /// the program declares them in: the minimum takes the stream position after the output's
    /// draw and the maximum the one after that.
    /// </summary>
    [Theory]
    [InlineData("Math.Random(0, 1)\nMinDecimalPlaces = Math.RandomInt(0, 4)\nMaxDecimalPlaces = Math.RandomInt(5, 9)")]
    [InlineData("Math.Random(0, 1)\nMaxDecimalPlaces = Math.RandomInt(5, 9)\nMinDecimalPlaces = Math.RandomInt(0, 4)")]
    [InlineData("MaxDecimalPlaces = Math.RandomInt(5, 9)\nMinDecimalPlaces = Math.RandomInt(0, 4)\nMath.Random(0, 1)")]
    public void BothDecimalPlaces_AreDrawnAfterTheOutput_TheMinimumBeforeTheMaximum(string source)
    {
        var words = Words(Seed);
        var expectedFraction = ReferenceRandomOracle.Random(words, D(0), D(1));
        var expectedMin = ReferenceRandomOracle.RandomInt(words, 0, 4);
        var expectedMax = ReferenceRandomOracle.RandomInt(words, 5, 9);

        var success = Success(source, Seed);

        Assert.True(expectedFraction == Assert.Single(success.HostAtoms()));
        Assert.Equal((int)expectedMin, success.DisplayOptions.MinDecimalPlaces);
        Assert.Equal((int)expectedMax, success.DisplayOptions.MaxDecimalPlaces);
        AssertRoundedTo(expectedFraction, (int)expectedMax, Display(success));
    }

    /// <summary>
    /// The displayed text is <paramref name="value"/> rounded to at most <paramref name="places"/>
    /// places, midpoints away from zero — compared as a NUMBER, because a maximum alone shows no
    /// trailing zeros, so the digit count is at most, not exactly, the maximum.
    /// </summary>
    private static void AssertRoundedTo(Decimal128 value, int places, string rendered)
    {
        var fractionalDigits = rendered.Contains('.', StringComparison.Ordinal)
            ? rendered.Length - rendered.IndexOf('.', StringComparison.Ordinal) - 1
            : 0;
        Assert.InRange(fractionalDigits, 0, places);
        Assert.True(
            Decimal128.Round(value, places, MidpointRounding.AwayFromZero)
                == Decimal128.Parse(rendered, System.Globalization.CultureInfo.InvariantCulture),
            rendered);
    }

    [Fact]
    public void MaxDecimalPlaces_ReadByAnOutputRow_IsDrawnThereAndReusedByTheEngine()
    {
        var words = Words(Seed);
        var expectedDecimals = ReferenceRandomOracle.RandomInt(words, 2, 5);
        var expectedFraction = ReferenceRandomOracle.Random(words, D(0), D(1));

        var success = Success("MaxDecimalPlaces = Math.RandomInt(2, 5)\nMaxDecimalPlaces, Math.Random(0, 1)", Seed);

        Assert.Equal(2, success.HostAtoms().Count);
        Assert.True(expectedDecimals == success.HostAtoms()[0]);
        Assert.True(expectedFraction == success.HostAtoms()[1]);
        // The engine's later property read is a cache hit: the same value, no new draw
        // (a fresh draw would have taken the fraction's stream position instead).
        Assert.Equal((int)expectedDecimals, success.DisplayOptions.MaxDecimalPlaces);
        var fractionRow = Display(success).Split('\n')[1];
        AssertRoundedTo(expectedFraction, (int)expectedDecimals, fractionRow);
    }
}
