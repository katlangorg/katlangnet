// Public execution observer. This assembly has no friend access. The raw
// comparison uses a different project and never calls this entry point.
using KatLang;
using System.Globalization;
using System.Text;
using System.Text.Json;

internal static class Program
{
    static string Raw(Result value) => value switch
    {
        Result.Bool b => b.Value ? "true" : "false",
        Result.ListValue l => "L[" + string.Join(", ", l.Items.Select(Raw)) + "]",
        Result.SequenceValue s => "S[" + string.Join(", ", s.Items.Select(Raw)) + "]",
        _ => throw new InvalidDataException(value.GetType().Name)
    };

    static object Info(KatLangError e)
    {
        var contexts = new List<object>();
        var frame = e.Source;
        while (frame is EvalError.WithContext c)
        {
            contexts.Add(new { c.Context, c.Span });
            frame = c.Inner;
        }
        return new
        {
            code = e.Code.ToString(), e.Span, e.Message,
            inner = e.InnermostEvalError?.GetType().Name,
            innerSpan = e.InnermostEvalError?.Span,
            counts = e.InnermostEvalError switch
            {
                EvalError.ArityMismatch a => new[] { a.Expected, a.Actual },
                EvalError.VariadicArityMismatch v => new[] { v.ExpectedMinimum, v.Actual },
                _ => null
            },
            callee = (e.InnermostEvalError as EvalError.VariadicArityMismatch)?.CalleeName,
            contexts
        };
    }

    static object Read(string source)
    {
        var result = KatLangEngine.Run(source, new RunOptions { ObservePropertyValues = true });
        object observation = result switch
        {
            RunResult.Success s => new
            {
                raw = Raw(s.Value), emitted = s.OutputRows.Count, rows = s.OutputRowCounts,
                display = s.RenderDisplay().Text
            },
            RunResult.EvalFailure e => e.Errors.Select(Info).ToArray(),
            RunResult.ParseFailure e => e.Errors.Select(Info).ToArray(),
            RunResult.NoProgramOutput => new { silent = true }
        };
        return new
        {
            source, kind = result.GetType().Name, observation,
            pubs = result.PropertyObservations?.Select(p => new
            {
                p.Name, raw = p.Value is null ? null : Raw(p.Value), p.EmittedCount, p.DeclarationSpan
            }).ToArray()
        };
    }

    static void Main(string[] args)
    {
        CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
        var sources = JsonSerializer.Deserialize<string[]>(File.ReadAllText(args[0]))!;
        using var output = new StreamWriter(new FileStream(args[1], FileMode.CreateNew), new UTF8Encoding(false));
        foreach (var source in sources)
            output.WriteLine(JsonSerializer.Serialize(Read(source)));
        Console.WriteLine($"Public .NET observations {sources.Length}");
    }
}
