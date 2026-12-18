using System.Globalization;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.Json;
using KatLang.ParserFuzz;
using KatLang.Tests.LanguageSpec;
using KatLang.Tests.SemanticTesting;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace KatLang.Tests;

// Preserve individual code units, including isolated surrogates in the C# test literals.
internal sealed record ComparisonJob(string Id, string Source64, string? Module, int MaxSteps)
{
    internal string Source => new(MemoryMarshal.Cast<byte, char>(Convert.FromBase64String(Source64)));

    internal static ComparisonJob Create(string id, string source, string? module = null)
        => new(id, Convert.ToBase64String(MemoryMarshal.AsBytes(source.AsSpan())), module, 50_000);
}

internal static class ComparisonInputs
{
    private const string Library = "public A = 10\npublic B = 20\npublic X = 41\npublic Y = 42\n";

    internal static void Write(string forms, string[] folders, TextWriter plan, TextWriter omissions)
    {
        var selected = forms.Split(',').ToHashSet(StringComparer.Ordinal);
        if (!selected.IsSubsetOf(["plain", "module", "wrapped"]))
            throw new ArgumentException("Expected a comma-separated selection of plain,module,wrapped.");

        var ids = new HashSet<string>(StringComparer.Ordinal);
        var counts = new Dictionary<string, int>();
        var total = 0;
        foreach (var (group, id, source) in Corpus(folders, omissions))
        {
            var name = $"{group}/{id}";
            if (!ids.Add(name)) throw new InvalidDataException($"Duplicate input {name}");
            counts[group] = counts.GetValueOrDefault(group) + 1;
            foreach (var job in Forms(name, source, selected, omissions))
            {
                plan.WriteLine(JsonSerializer.Serialize(job));
                total++;
            }
        }

        foreach (var (group, count) in counts)
            Console.WriteLine($"{group}: {count}");
        if (total == 0) throw new InvalidDataException("No jobs selected.");
        Console.WriteLine($"{ids.Count} inputs, {total} jobs. MaxSteps=50000 throughout to bound runaway programs.");
    }

    internal static IEnumerable<ComparisonJob> Forms(string name, string source, HashSet<string> selected, TextWriter omissions)
    {
        if (selected.Contains("plain"))
            yield return ComparisonJob.Create("plain/" + name, source);
        if (selected.Count == 1 && selected.Contains("plain")) yield break;

        if (source.Length > SourceProcessingLimits.MaxSupportedSourceLength)
        {
            if (selected.Contains("module"))
                omissions.WriteLine(JsonSerializer.Serialize(new { id = name, reason = "module: source exceeds MaxSupportedSourceLength" }));
            if (selected.Contains("wrapped"))
            {
                const string import = "'https://m.test/lib.kat'";
                yield return ComparisonJob.Create("wrapped/" + name,
                    "CompareClause(0) = {\nopen " + import + "\n" + source + "\n}\nCompareClause(n) = n\nCompareClause(0)\n", Library);
            }
            yield break;
        }

        var (tokens, _) = Lexer.Tokenize(source);
        if (selected.Contains("module"))
        {
            // Include possible directives even on recovery trees and in mixed open lists.
            if (tokens.Any(t => t.Kind == TokenKind.Identifier && t.StringValue == "load")
                || tokens.Any(t => t.Kind == TokenKind.KeywordOpen) && tokens.Any(t => t.Kind == TokenKind.StringLiteral))
            {
                yield return ComparisonJob.Create("module/empty/" + name, source, "");
                yield return ComparisonJob.Create("module/values/" + name, source, Library);
                yield return ComparisonJob.Create("module/functions/" + name, source, "public A(x) = x + 1\npublic Inc(x) = x + 1\n");
            }
            else
                omissions.WriteLine(JsonSerializer.Serialize(new { id = name, reason = "module: no load name or open with a string" }));
        }

        if (selected.Contains("wrapped"))
        {
            const string import = "'https://m.test/lib.kat'";
            var first = tokens.First(t => t.Kind != TokenKind.Comment);
            var body = first.Kind == TokenKind.KeywordOpen
                ? source.Insert(first.Position + first.Length, " " + import + ", ")
                : "open " + import + "\n" + source;
            yield return ComparisonJob.Create("wrapped/" + name,
                "CompareClause(0) = {\n" + body + "\n}\nCompareClause(n) = n\nCompareClause(0)\n", Library);
        }
    }

    private static IEnumerable<(string Group, string Id, string Source)> Corpus(string[] folders, TextWriter omissions)
    {
        foreach (var c in LanguageSpecCorpus.AllCases())
            yield return ("language-spec", c.Id, c.Source);
        foreach (var c in SemanticExplorerCorpus.AllCases())
            yield return ("explorer", c.Id, c.Source);
        foreach (var c in SemanticCorpus.All())
        {
            yield return ("generated", c.CaseId, SemanticGeneratedLeanArtifactTests.BuildMember(c));
            foreach (var member in c.Members.Skip(1))
                yield return ("generated", c.CaseId + "/" + member.Role, SemanticGeneratedLeanArtifactTests.IdentityPrelude + member.Source);
        }

        foreach (var c in ConsultedLevelReentryFamily.Cases)
            yield return ("reentry", c.Id, c.Source);
        foreach (var e in TutorialCorpus.Examples)
            yield return ("tutorial", e.Index.ToString(CultureInfo.InvariantCulture), e.Source);

        var root = RepoRoot.Find();
        var seedFolders = new[] { "Testcases", "FrontendTestcases", "EvaluatorTestcases" }
            .Select(name => (Group: name, Path: Path.Combine(root, "dotnet", "fuzz", "KatLang.ParserFuzz", name)));
        var extraFolders = folders
            .Select(folder => (Group: "folder:" + folder.Replace('\\', '/'), Path: folder));
        foreach (var (group, folder) in seedFolders.Concat(extraFolders))
        {
            var files = Directory.GetFiles(folder, "*", SearchOption.AllDirectories);
            if (files.Length == 0) throw new InvalidDataException($"Empty input folder {folder}");
            foreach (var file in files.Order(StringComparer.Ordinal))
                yield return (group, Path.GetRelativePath(folder, file).Replace('\\', '/'), Encoding.UTF8.GetString(File.ReadAllBytes(file)));
        }

        var tests = Path.Combine(root, "dotnet", "tests");
        var seen = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var file in Directory.GetFiles(tests, "*.cs", SearchOption.AllDirectories).Order(StringComparer.Ordinal))
        {
            var path = Path.GetRelativePath(tests, file).Replace('\\', '/');
            if (path.Split('/').Any(part => part is "bin" or "obj")) continue;
            var tree = CSharpSyntaxTree.ParseText(File.ReadAllText(file));
            foreach (var literal in tree.GetRoot().DescendantNodes().OfType<LiteralExpressionSyntax>())
            {
                if (literal.RawKind != (int)SyntaxKind.StringLiteralExpression) continue;
                var value = literal.Token.ValueText;
                var start = literal.GetLocation().GetLineSpan().StartLinePosition;
                var id = $"{path}:{start.Line + 1}:{start.Character + 1}";
                if (seen.TryAdd(value, id))
                    yield return ("literal", id, value);
                else
                    omissions.WriteLine(JsonSerializer.Serialize(new { id = "literal/" + id, reason = "same literal as literal/" + seen[value] }));
            }
        }
    }
}
