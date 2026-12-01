using System.Globalization;
using KatLang.ParserFuzz;

namespace KatLang.Tests;

/// <summary>
/// Compares the tracked seeds of one metamorphic family with selections recorded by hand.
///
/// <para>Bytes 6 and later select table entries by index, so inserting or replacing an entry can
/// redirect a tracked payload to a different case. When that case is accepted as well, replay, the
/// <c>REJECTED:</c> annotation check and the family sweeps still pass. Rows written independently
/// of the tables fail instead and name each moved seed.</para>
/// </summary>
internal static class MetamorphicSeedSelections
{
    private static string SeedDirectory =>
        Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "KatLang.ParserFuzz", "MetamorphicTestcases");

    /// <summary>
    /// Lists each tracked seed of <paramref name="family"/> whose built case no longer has its
    /// recorded selection, each seed without a row, each payload tracked twice, and each row whose
    /// payload is no longer tracked.
    /// </summary>
    internal static List<string> Mismatches<TSelection>(
        MetamorphicFamily family,
        IReadOnlyList<(string Payload, TSelection Selection)> recorded,
        Func<MetamorphicCase, TSelection> select)
        where TSelection : struct, IEquatable<TSelection>
    {
        var problems = new List<string>();
        var seeds = Directory.EnumerateFiles(SeedDirectory)
            .OrderBy(path => path, StringComparer.Ordinal)
            .SelectMany(path => MetamorphicSeedFile.Load(path, problems))
            .Where(seed => seed.DeclaredFamily == family)
            .ToList();
        Assert.Empty(problems);

        var pins = recorded.ToDictionary(row => row.Payload, row => row.Selection, StringComparer.Ordinal);
        var tracked = new HashSet<string>(StringComparer.Ordinal);
        var mismatches = new List<string>();
        foreach (var seed in seeds)
        {
            var hex = string.Join(" ", seed.Payload.Select(b => b.ToString("x2", CultureInfo.InvariantCulture)));
            if (!tracked.Add(hex))
            {
                mismatches.Add($"{seed.Location} {hex}: the payload is tracked twice.");
                continue;
            }

            if (!pins.TryGetValue(hex, out var pin))
            {
                mismatches.Add($"{seed.Location} {hex}: no recorded selection; add a row for this seed.");
                continue;
            }

            var selected = select(MetamorphicTemplates.Build(MetamorphicDecoder.Decode(seed.Payload)));
            if (!selected.Equals(pin))
                mismatches.Add($"{seed.Location} {hex}: recorded for {pin}, now selects {selected}.");
        }

        mismatches.AddRange(pins.Keys
            .Where(hex => !tracked.Contains(hex))
            .Select(hex => $"{hex}: has a recorded selection but is no longer tracked."));
        return mismatches;
    }
}
