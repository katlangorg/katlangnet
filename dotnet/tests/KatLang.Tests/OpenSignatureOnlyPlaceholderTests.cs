namespace KatLang.Tests;

/// <summary>
/// A signature-only prelude placeholder is no open provider (MOD-03 with MOD-07; constitution audit
/// neighbouring finding). The semantic prelude declares <c>load</c> only so that detection never infers the
/// directive's name; the runtime prelude has no such binding, so an open target's direct lookup finds
/// nothing there. An open that reaches the placeholder is therefore the ordinary
/// <see cref="KatLangErrorCode.UnresolvedOpenTarget"/>, exactly as for any other name only an open provides,
/// and never <see cref="KatLangErrorCode.IllegalInOpen"/> over a parameter no source wrote. The placeholder set
/// is read from the registry, so a future signature-only name is covered without a spelling here.
/// <para>
/// Source cannot declare the placeholder's name (Q-62, <see cref="KatLangErrorCode.ReservedLoadBinding"/>):
/// a witness that needs an opened member of that name is rejected at the member, and recovery keeps the
/// member, so the open rule under test is still reported, after it.
/// </para>
/// </summary>
public class OpenSignatureOnlyPlaceholderTests
{
    public static TheoryData<string> PlaceholderNames
    {
        get
        {
            var names = new TheoryData<string>();
            foreach (var name in BuiltinRegistry.SemanticPreludeExtraNames.Where(BuiltinRegistry.IsSemanticPreludeOnlyName))
                names.Add(name);
            return names;
        }
    }

    private static KatLangError SingleFrontEndError(string source)
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        return Assert.Single(failure.Errors);
    }

    /// <summary>
    /// The one error of a program that also declares <paramref name="name"/> on line 2. A name source may not
    /// declare (Q-62) reports that declaration first, at <paramref name="declarationColumn"/>; any other
    /// placeholder name reports nothing for it.
    /// </summary>
    private static KatLangError SingleFrontEndErrorBesideTheDeclaration(string source, string name, int declarationColumn)
    {
        if (!Parser.IsReservedBindingName(name))
            return SingleFrontEndError(source);

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.Equal(2, failure.Errors.Count);
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, failure.Errors[0].Code);
        var span = Assert.NotNull(failure.Errors[0].Span);
        Assert.Equal((2, declarationColumn), (span.Start.Line, span.Start.Column));
        return failure.Errors[1];
    }

    private static void AssertNoPhantomParameter(KatLangError error)
    {
        Assert.DoesNotContain("(found:", error.Message, StringComparison.Ordinal);
        foreach (var parameter in BuiltinRegistry.LoadParameterNames)
            Assert.DoesNotContain($"'{parameter}'", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void TheRegistryDeclaresAPlaceholder()
        => Assert.Contains("load", BuiltinRegistry.SemanticPreludeExtraNames.Where(BuiltinRegistry.IsSemanticPreludeOnlyName));

    [Theory]
    [MemberData(nameof(PlaceholderNames))]
    public void ReferenceToThePlaceholder_IsAnUnresolvedOpenTarget(string name)
    {
        var error = SingleFrontEndErrorBesideTheDeclaration(
            $"open A, B\nA = {{ public {name} = 1 }}\nB = {name}\n1", name, declarationColumn: 14);
        Assert.Equal(KatLangErrorCode.UnresolvedOpenTarget, error.Code);
        AssertNoPhantomParameter(error);
        Assert.Contains("'B'", error.Message, StringComparison.Ordinal);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((1, 9), (span.Start.Line, span.Start.Column));
    }

    [Fact]
    public void TheWitnessMatchesAnOrdinaryNameOnlyAnOpenProvides()
    {
        static string Shape(string message, string name) => message.Replace($"'{name}'", "'_'");
        var placeholder = SingleFrontEndErrorBesideTheDeclaration(
            "open A, B\nA = { public load = 1 }\nB = load\n1", "load", declarationColumn: 14);
        var ordinary = SingleFrontEndError("open A, B\nA = { public Foo = 1 }\nB = Foo\n1");
        Assert.Equal(ordinary.Code, placeholder.Code);
        Assert.Equal(Shape(ordinary.Message, "Foo"), Shape(placeholder.Message, "load"));
        Assert.Equal(ordinary.Span, placeholder.Span);
    }

    [Theory]
    [MemberData(nameof(PlaceholderNames))]
    public void ThePlaceholderWrittenAsTheTarget_IsAnUnresolvedOpenTarget(string name)
    {
        foreach (var source in new[] { $"open {name}\n1", $"open {name}.X\n1" })
        {
            var error = SingleFrontEndError(source);
            Assert.Equal(KatLangErrorCode.UnresolvedOpenTarget, error.Code);
            AssertNoPhantomParameter(error);
        }

        var behindAnOpenedMember = SingleFrontEndErrorBesideTheDeclaration(
            $"open A, {name}\nA = {{ public {name} = 1 }}\n1", name, declarationColumn: 14);
        Assert.Equal(KatLangErrorCode.UnresolvedOpenTarget, behindAnOpenedMember.Code);
        AssertNoPhantomParameter(behindAnOpenedMember);
    }

    [Fact]
    public void AnUnboundBareReferenceBehindAnOpen_KeepsItsOwnDiagnostic()
    {
        var error = SingleFrontEndError("open B\nB = load\n1");
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, error.Code);
        Assert.Equal(ParameterDetector.UnboundLoadReferenceMessage, error.Message);
    }

    [Theory]
    // A declaration of the spelling is rejected where it is written (Q-62). Recovery keeps it, and
    // it is then the provider the open and the reference select, as before: nothing else is reported.
    [InlineData("open load\nload = { public X = 1 }\nX", 1)]
    [InlineData("open B\nload = { public X = 1 }\nB = load\nX", 1)]
    // An opened public member of the spelling is rejected the same way, and still binds the bare name.
    [InlineData("open A\nA = { public load = 1 }\nload", 14)]
    [InlineData("open A\nA = { public load = 1 }\nB = load\nB", 14)]
    public void ASourceDeclaration_IsTheOneError_AndIsStillTheProvider(string source, int declarationColumn)
    {
        var error = SingleFrontEndError(source);
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((2, declarationColumn), (span.Start.Line, span.Start.Column));
    }

    [Theory]
    // Genuinely illegal targets keep their category, and a WRITTEN parameter is still named.
    [InlineData("open B\nB(x) = x\n1", KatLangErrorCode.IllegalInOpen, "(found: x)")]
    [InlineData("open count\n1", KatLangErrorCode.IllegalInOpen, "builtin")]
    [InlineData("open B\nB = count\n1", KatLangErrorCode.IllegalInOpen, "builtin")]
    [InlineData("open Nope\n1", KatLangErrorCode.UnresolvedOpenTarget, "'Nope'")]
    [InlineData("open A, B\nA = { public Foo = 1 }\nB = Foo\n1", KatLangErrorCode.UnresolvedOpenTarget, "'B'")]
    public void OtherOpenRefusals_AreUnchanged(string source, KatLangErrorCode code, string fragment)
    {
        var error = SingleFrontEndError(source);
        Assert.Equal(code, error.Code);
        Assert.Contains(fragment, error.Message, StringComparison.Ordinal);
    }
}
