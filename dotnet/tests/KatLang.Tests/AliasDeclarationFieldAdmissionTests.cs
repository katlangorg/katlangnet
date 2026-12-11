namespace KatLang.Tests;

/// <summary>
/// WHAT A DECLARED MEMBER IS (THE ONE DECLARATION RULE, <see cref="WrittenDeclarations"/>; FWD-03): the comparison of
/// two own declarations that decides whether two algorithms of one declaration identity declare the same members
/// (<see cref="WrittenDeclarations.SameMember"/>): the name, visibility, exposure and owner metadata the Lean encoding
/// carries, and the declared algorithm by its declaration identity; never a source span or the storage of the record.
/// The refusals and controls of whole programs, on every entry, are the rows of <see cref="DeclarationAdmissionTests"/>.
/// Lean: <c>CoreTests/AliasDeclarationIdentity.lean</c> § 4; the differential rows are HP-37.
/// </summary>
public sealed class AliasDeclarationFieldAdmissionTests
{
    private static Algorithm.User Block(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));

    private static Property PublicX(int v) => new("X", Block(new Expr.Num(v)), IsPublic: true);

    [Fact]
    public void SameMember_ComparesTheEncodedDeclarationNotItsSpansOrSharingIdentity()
    {
        var x = PublicX(1);
        Assert.True(WrittenDeclarations.SameMember(x, x with { }));
        Assert.True(WrittenDeclarations.SameMember(x, x with
        {
            DeclarationSpans = [new SourceSpan(new SourcePosition(1, 1), new SourcePosition(1, 2))],
        }));
        Assert.True(WrittenDeclarations.SameMember(x, x with { Value = (Algorithm.User)x.Value with { } }));
        Assert.False(WrittenDeclarations.SameMember(x, PublicX(1)));
        Assert.False(WrittenDeclarations.SameMember(x, x with { Exposure = PropertyExposure.LocalOnlyConditionalAlgorithm }));

        // A captured local-only member: its required names and, where the encoding carries them, its owner depths.
        var local = x with
        {
            Exposure = PropertyExposure.LocalOnlyCapturedAncestorParameters,
            RequiredAncestorParameters = ["n"],
            CaptureRequirements = [new CapturedParameterRequirement("n", 1)],
        };
        Assert.False(WrittenDeclarations.SameMember(local, local with { RequiredAncestorParameters = ["m"] }));
        Assert.False(WrittenDeclarations.SameMember(local, local with { CaptureRequirements = [new CapturedParameterRequirement("n", 2)] }));
        Assert.False(WrittenDeclarations.SameMember(local, local with { CaptureRequirements = null }));
        // A negative depth is the encoding's `none`, and an exported member's empty requirements are its absence.
        Assert.True(WrittenDeclarations.SameMember(
            local with { CaptureRequirements = [new CapturedParameterRequirement("n", -1)] },
            local with { CaptureRequirements = [new CapturedParameterRequirement("n", -5)] }));
        Assert.True(WrittenDeclarations.SameMember(x with { CaptureRequirements = [] }, x));
        var conditional = x with { Exposure = PropertyExposure.LocalOnlyConditionalAlgorithm };
        Assert.True(WrittenDeclarations.SameMember(conditional, conditional with { CaptureRequirements = local.CaptureRequirements }));
        var emptyCapture = local with { RequiredAncestorParameters = [], CaptureRequirements = [] };
        Assert.True(WrittenDeclarations.SameMember(emptyCapture, emptyCapture with { CaptureRequirements = null }));
        // Builtins are their builtin.
        Assert.True(WrittenDeclarations.SameMember(new Property("T", new Algorithm.Builtin(BuiltinId.@tick)),
            new Property("T", new Algorithm.Builtin(BuiltinId.@tick))));
    }
}
