using System.Numerics;

namespace KatLang.TestInfrastructure;

/// <summary>
/// The flat numeric projection of a successful run, for tests whose subject is the numbers a
/// program produced. A <see cref="RunResult.Success"/> carries no such list (Q-40): this is ONE
/// explicit <see cref="RunResult.Success.TryGetHostAtoms"/> request, required to fit the bound
/// of the run that produced the result. A test about the request itself — a refusal, its
/// cancellation, what a copy keeps — calls the method directly instead.
/// <para>Written against the public surface only, so the non-friend test projects link this
/// file too.</para>
/// </summary>
internal static class HostAtomsProjection
{
    /// <summary>The complete projection of <paramref name="success"/>; fails the test when it is refused.</summary>
    public static IReadOnlyList<Decimal128> HostAtoms(this RunResult.Success success)
    {
        var projected = success.TryGetHostAtoms(out var atoms, out var refusal);

        Assert.True(projected, $"The host-atom projection was refused: {refusal?.Message}");
        Assert.Null(refusal);
        Assert.NotNull(atoms);
        return atoms;
    }
}
