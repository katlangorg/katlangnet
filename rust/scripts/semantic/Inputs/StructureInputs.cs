// Read the actual case tables and seeded generators. Only the sources
// cross this boundary. In particular, never call Outcome or Run here.
using KatLang.Tests;
using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

internal static class StructureInputs
{
    const BindingFlags Flags = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
    static Type Suite(string name) =>
        typeof(SignatureCompletionBridgeTests).Assembly.GetType("KatLang.Tests." + name, throwOnError: true)!;

    internal static void Write(string file)
    {
        using var output = new StreamWriter(File.Open(file, FileMode.CreateNew), new UTF8Encoding(false)) { NewLine = "\n" };
        var seen = new HashSet<string>();
        void Record(string key, string source, string? expectation = null)
        {
            var id = "structure/" + key;
            if (!seen.Add(id)) throw new InvalidDataException(id);
            var sha256 = Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(source)));
            output.WriteLine(JsonSerializer.Serialize(new { id, source, sha256, expectation }));
        }
        foreach (var (id, program) in (IReadOnlyDictionary<string, string>)
            Suite("StaticStructureWitnessSources").GetField("Cases", Flags)!.GetValue(null)!)
            Record("witness/" + id, program);

        var order = Suite("DeclarationOrderCases").GetMethod("Orders", Flags)!;
        foreach (var name in new[] { "OpenLoneDotRowProviderTests", "ReceiverExpansionReturnTests" })
        {
            foreach (var item in (IEnumerable)Suite(name).GetField("Parsed", Flags)!.GetValue(null)!)
            {
                var id = item.GetType().GetProperty("Id")!.GetValue(item);
                var outcome = (string)item.GetType().GetProperty("Expected")!.GetValue(item)!;
                int index = 0;
                foreach (var program in (IEnumerable<string>)order.Invoke(null, [item])!)
                    Record($"{name}/{id}/{index++}", program, outcome);
                if (index == 0) throw new InvalidDataException("no orders");
            }
        }

        void Generate(string name, string method, int n, int seed)
        {
            var cases = (IEnumerable<string>)Suite(name).GetMethod(method, Flags)!.Invoke(null, [n, seed])!;
            int i = 0;
            foreach (var program in cases) Record($"{method}/{seed}/{i++}", program);
            if (i != n) throw new InvalidDataException($"{method} emitted {i} of {n}");
        }
        Generate("ExposurePathPartTests", "GeneratedPrograms", 120, 5);
        Generate("ExposurePathPartTests", "GeneratedPrograms", 240, 11);
        Generate("MixedCycleMemberScheduleTests", "GeneratedCyclicLevels", 300, 27);
        Generate("MixedCycleMemberScheduleTests", "GeneratedCyclicLevels", 300, 41);
        Generate("MixedCycleMemberScheduleTests", "GeneratedCyclicLevels", 160, 1210);
        Generate("MixedCycleChordTests", "ChordedLevels", 150, 61);
        Generate("MixedCycleOrderedHoldingTests", "WideCyclicLevels", 120, 71);
        Generate("MixedCycleOrderedHoldingTests", "NarrowCycles", 120, 131);
        Console.WriteLine($"{seen.Count} static and exposure cases");
    }
}
