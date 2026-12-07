#:project ../dotnet/tests/KatLang.Tests/KatLang.Tests.csproj

// dotnet run --file scripts/emit-exposure-archive.cs -- <new output dir> <source dir> ...
// Every clean .kat source contributes one guard. Use the same encoder and prelude as the tracked corpus.
using KatLang;
using KatLang.Tests;

if (args.Length < 2)
    throw new ArgumentException("Expected a new output directory and one or more archived source directories.");
var output = Path.GetFullPath(args[0]);
if (Path.Exists(output))
    throw new IOException($"Output path already exists: {output}");
Directory.CreateDirectory(output);

var batch = 0;
foreach (var directory in args.Skip(1))
{
    var files = Directory.GetFiles(directory, "*.kat").Order(StringComparer.Ordinal).ToArray();
    if (files.Length == 0)
        throw new InvalidDataException($"No .kat programs in {directory}");

    IEnumerable<string> CleanGuards()
    {
        foreach (var file in files)
        {
            var parsed = Parser.Parse(File.ReadAllText(file));
            if (parsed.HasErrors)
                continue;
            var id = LeanAstEncoder.QuoteString(Path.GetFileName(file));
            yield return $"#guard check {id} ({LeanAstEncoder.EncodeProgram(parsed.Root)})";
        }
    }

    var compared = 0;
    foreach (var guards in CleanGuards().Chunk(250))
    {
        using var writer = File.CreateText(Path.Combine(output, $"archive-{batch++:D4}.lean"));
        writer.WriteLine("import CoreTests.ExposureJudgment");
        writer.WriteLine("open KatLang KatLang.NavigationSourceDomain ExposureJudgmentGuards");
        writer.WriteLine("def check (_id : String) (program : Expr) := exposureAgrees program csharpPrelude");
        foreach (var guard in guards)
            writer.WriteLine(guard);
        compared += guards.Length;
    }
    Console.WriteLine($"{directory}: {files.Length} sources, {files.Length - compared} front-end errors, {compared} compared");
}
