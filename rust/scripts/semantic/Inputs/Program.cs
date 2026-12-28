// Pin the real corpus generators. This process has no access to the Rust
// observer or its output. Internal corpora stay internal to the test assembly.
using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;
using KatLang.Tests;

if (args is ["--host-sharing", var sharing]) { HostInputs.WriteSharing(sharing); return; }
if (args is ["--host-limits", var limits]) { HostInputs.WriteLimits(limits); return; }
if (args is ["--host", var path]) { HostInputs.Write(path); return; }
if (args is ["--structure", var destination]) { StructureInputs.Write(destination); return; }
if (args.Length != 1)
    throw new ArgumentException("expected a fresh output file");
var signature = typeof(SignatureCompletionBridgeTests);
var decisions = signature.Assembly.GetType("KatLang.Tests.FrontEndDecisionCorpus", true)!;
var options = new JsonSerializerOptions { Converters = { new JsonStringEnumConverter() } };
var seen = new HashSet<(string, string)>();
using var output = new StreamWriter(File.Open(args[0], FileMode.CreateNew), new UTF8Encoding(false)) { NewLine = "\n" };
var counts = new SortedDictionary<string, int>(StringComparer.Ordinal);

void Record(string group, string id, string source, object? decisions = null)
{
    if (!seen.Add((group, id)))
        throw new InvalidDataException($"duplicate {group}/{id}");
    counts[group] = counts.GetValueOrDefault(group) + 1;
    var sha256 = Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(source)));
    output.WriteLine(JsonSerializer.Serialize(new { group, id, source, sha256, decisions }, options));
}

static object? Read(object row, string property)
    => (row.GetType().GetProperty(property) ?? throw new MissingMemberException(property)).GetValue(row);

static object[] Items(object row, string property)
    => ((IEnumerable)Read(row, property)!).Cast<object>().ToArray();

static Dictionary<string, object?> Fields(object row, params string[] fields)
    => fields.ToDictionary(name => name, name => Read(row, name));

static Dictionary<string, object?> AtLevel(object row, params string[] fields)
{
    var data = Fields(row, fields);
    data["Level"] = Read(Read(row, "Level")!, "Index");
    return data;
}

foreach (object record in (IEnumerable)decisions.GetProperty("Programs")!.GetValue(null)!)
{
    var levels = Items(record, "Levels").Select(level =>
    {
        var facts = Fields(level, "Index", "Parameters", "Properties", "Forwarded", "IsNeverCalledRoot",
            "Infers", "HasOpens", "Path", "Promotions", "Conflicts", "Forwardings");
        facts["Parent"] = Read(level, "Parent") is { } parent ? Read(parent, "Index") : null;
        return facts;
    });
    var occurrences = Items(record, "Occurrences").Select(x => AtLevel(x, "Site", "Name", "IsParameter", "Owned"));
    var slots = Items(record, "SlotRoles").Select(x =>
        AtLevel(x, "Callee", "Kind", "Position", "PositionKnown", "Role", "Reference"));
    var refusals = Items(record, "BareRefusals").Select(x => AtLevel(x, "Callee", "Reports", "Attributed"));
    var facts = Fields(record, "Skip", "Families", "Lifts", "TreeSkipReason", "SlotOutcomes", "WrittenPositions");
    Record("decision/" + Read(record, "Corpus"), (string)Read(record, "Id")!, (string)Read(record, "Source")!,
        new { facts, levels, occurrences, slots, refusals });
}

var inputs = signature.GetMethod("Corpus", BindingFlags.Static | BindingFlags.NonPublic)!;
foreach (var (id, source) in (IEnumerable<(string, string)>)inputs.Invoke(null, null)!)
    Record("signature", id, source);
Console.WriteLine(JsonSerializer.Serialize(counts));
