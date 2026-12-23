// Test-only supplementary inputs. Dynamic fixture construction is covered by
// V3. String constants that are labels or messages also serve as adversarial
// inputs. Preserve occurrences, source lines and non-scalar UTF-16 separately.
using System.Text;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

internal static class Suites
{
    static string? Value(ExpressionSyntax expression) => expression switch
    {
        LiteralExpressionSyntax lit when lit.IsKind(SyntaxKind.StringLiteralExpression) =>
            lit.Token.ValueText,
        BinaryExpressionSyntax add when add.IsKind(SyntaxKind.AddExpression) &&
            Value(add.Left) is { } left && Value(add.Right) is { } right => left + right,
        ParenthesizedExpressionSyntax p => Value(p.Expression),
        _ => null
    };

    internal static void Extract(string root, string list, string file)
    {
        // Resolve const fields and locals in compound expressions. Only
        // ask Roslyn for constant strings in this file. No fixture code
        // runs, and a dynamic expression never stands in for its value.
        var core = MetadataReference.CreateFromFile(typeof(string).Assembly.Location);
        var scalars = new UTF8Encoding(false, true);
        using var output = new StreamWriter(new FileStream(file, FileMode.CreateNew), scalars);
        foreach (var path in File.ReadLines(list, scalars))
        {
            var tree = CSharpSyntaxTree.ParseText(File.ReadAllText(Path.Combine(root, path), scalars),
                new CSharpParseOptions(LanguageVersion.Preview));
            if (tree.GetDiagnostics().Any(d => d.Severity == DiagnosticSeverity.Error))
                throw new InvalidDataException($"Unable to read test syntax in {path}.");
            var model = CSharpCompilation.Create("KatLangSyntaxInput", [tree], [core],
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary)).GetSemanticModel(tree);
            int serial = 0, composite = 0;
            foreach (var item in tree.GetRoot().DescendantNodes().OfType<ExpressionSyntax>())
            {
                if (item is not (LiteralExpressionSyntax or BinaryExpressionSyntax or
                    InterpolatedStringExpressionSyntax)) continue;
                string? source = Value(item);
                string key;
                if (source is null)
                {
                    if (item is LiteralExpressionSyntax ||
                        model.GetConstantValue(item) is not { HasValue: true, Value: string text }) continue;
                    source = text;
                    key = $"bound-{composite++}";
                }
                else
                {
                    key = $"{serial++}";
                }
                int line = tree.GetLineSpan(item.Span).StartLinePosition.Line + 1;
                string id = $"suite/{path}/{line}/{key}";
                try
                {
                    scalars.GetByteCount(source);
                    output.WriteLine(JsonSerializer.Serialize(new { id, source }));
                }
                catch (EncoderFallbackException)
                {
                    var units = source.Select(c => (ushort)c).ToArray();
                    output.WriteLine(JsonSerializer.Serialize(new { id, units }));
                }
            }
        }
    }
}
