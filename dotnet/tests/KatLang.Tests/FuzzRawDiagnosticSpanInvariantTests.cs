using KatLang.ParserFuzz;

namespace KatLang.Tests;

/// <summary>
/// The raw-parser fuzz invariant on diagnostic spans (<see cref="FuzzInvariants"/>, invariant 1; <c>dotnet/fuzz/README.md</c>,
/// Invariants; harness only, no production or Lean rule). The raw target, the frontend target's stage 2 and the UTF-16
/// target all run it. A raw diagnostic list holds at most the source-processing limit's diagnostic count and then ONE marker,
/// <see cref="DiagnosticCode.DiagnosticCountExceeded"/>, which is a fact about the list and so has no position. Before this
/// repair the invariant accepted only the source-length limits without a span, so every input with more raw diagnostics
/// than the limit failed as a crash: the frontend campaign of 2026-12-02 (engine seed 7101, FrontendTestcases) stopped on
/// one after 352 of its 600 seconds. The marker passes only as the list's last entry; every other unpositioned
/// diagnostic still fails.
/// </summary>
public sealed class FuzzRawDiagnosticSpanInvariantTests
{
    // One unexpected character per line: one positioned raw diagnostic per line.
    private static string UnexpectedCharacters(int lines) => string.Join("\n", Enumerable.Repeat("@", lines));

    [Fact]
    public void AListTruncatedAtTheDefaultLimit_EndsWithTheUnpositionedMarker_AndPassesTheRawInvariants()
    {
        var source = UnexpectedCharacters(1_200);
        var syntax = Parser.ParseSyntax(source);

        var marker = syntax.Diagnostics[^1];
        Assert.Equal(DiagnosticCode.DiagnosticCountExceeded, marker.Code);
        Assert.Null(marker.Span);
        Assert.All(syntax.Diagnostics.Take(syntax.Diagnostics.Count - 1), d => Assert.NotNull(d.Span));
        Assert.Null(Record.Exception(() => FuzzInvariants.Check(source, syntax)));
    }

    [Fact]
    public void ExceedingTheRawDiagnosticLimit_PassesFrontendReplayWithoutALoad()
    {
        var source = UnexpectedCharacters(1_200);
        var phase = FrontEndPhase.RawParse;

        var frontend = FrontEndInvariants.Run(source, ref phase, out var modules);

        Assert.Null(modules);
        Assert.Contains(frontend.Diagnostics, d => d.Code == DiagnosticCode.DiagnosticCountExceeded && d.Span is null);
    }

    [Fact]
    public void ATruncatedListOfAnyCapacity_PassesWithItsMarkerLast()
    {
        const string source = "@\n@\n@";
        var syntax = Parser.ParseSyntax(source, new DiagnosticBag(1));

        Assert.Equal(2, syntax.Diagnostics.Count);
        Assert.Equal(DiagnosticCode.DiagnosticCountExceeded, syntax.Diagnostics[1].Code);
        Assert.Null(Record.Exception(() => FuzzInvariants.Check(source, syntax)));
    }

    [Fact]
    public void TheMarkerBeforeTheEndOfTheList_FailsTheInvariant()
    {
        const string source = "@\n@";
        var positioned = Parser.ParseSyntax(source).Diagnostics[0];
        Assert.NotNull(positioned.Span);
        var marker = SourceProcessingDiagnostics.DiagnosticCountExceeded(1, DiagnosticSeverity.Error);

        var failure = Assert.Throws<FuzzInvariantException>(
            () => FuzzInvariants.CheckDiagnosticSpans(source, [marker, positioned]));
        Assert.Contains("Diagnostic span is null", failure.Message);
        Assert.Null(Record.Exception(() => FuzzInvariants.CheckDiagnosticSpans(source, [positioned, marker])));
    }

    [Fact]
    public void AnyOtherUnpositionedDiagnostic_StillFailsTheInvariant()
    {
        const string source = "@";
        var positioned = Parser.ParseSyntax(source).Diagnostics[0];
        var unpositioned = positioned with { Span = null };

        Assert.Throws<FuzzInvariantException>(() => FuzzInvariants.CheckDiagnosticSpans(source, [positioned, unpositioned]));
        Assert.Throws<FuzzInvariantException>(() => FuzzInvariants.CheckDiagnosticSpans(source, [unpositioned]));
    }
}
