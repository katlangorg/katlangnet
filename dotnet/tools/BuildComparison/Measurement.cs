using System.Globalization;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.ParserFuzz;
using KatLang.Semantics;

namespace KatLang.Tests;

internal sealed class Measurement
{
    private static readonly System.Reflection.PropertyInfo[] Counters = [.. typeof(EvaluationBudget)
        .GetProperties(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)
        .Where(p => p.GetIndexParameters().Length == 0 && (p.PropertyType == typeof(long) || p.PropertyType == typeof(int)))
        .OrderBy(p => p.Name, StringComparer.Ordinal)];

    internal static string Schema => string.Join(",", Counters.Select(p => $"{p.Name}:{p.PropertyType.Name}"));
    internal static string Hash(string text) => Convert.ToHexString(SHA256.HashData(MemoryMarshal.AsBytes(text.AsSpan())));

    private readonly Dictionary<string, string> fields = new(StringComparer.Ordinal);
    private int fetches;

    // Join each route here so even after a genuine suspension the next operation starts on the worker stack.
    internal Dictionary<string, string> Observe(ComparisonJob job)
    {
        var source = job.Source;
        var limits = new EvaluationLimits { MaxSteps = job.MaxSteps };
        var options = new RunOptions
        {
            EvaluationLimits = limits,
            RandomSeed = 7,
            AllowAnyHost = job.Module != null,
            DownloadCode = job.Module is null ? null : (_, _) =>
            {
                Interlocked.Increment(ref fetches);
                return ValueTask.FromResult(job.Module);
            },
        };
        var parsed = job.Module is null ? Parser.Parse(source, options) : Parser.ParseAsync(source, options).GetAwaiter().GetResult();
        Fetches("parse");
        fields["parse.hasErrors"] = parsed.HasErrors.ToString();
        for (var i = 0; i < parsed.Diagnostics.Count; i++)
        {
            var diagnostic = parsed.Diagnostics[i];
            var key = $"diagnostic[{i}].";
            fields[key + "code"] = diagnostic.Code.ToString();
            fields[key + "severity"] = diagnostic.Severity.ToString();
            fields[key + "span"] = diagnostic.Span.ToString()!;
            Text(key + "message", diagnostic.Message);
        }

        fields["tree"] = Hash(FrontEndFingerprint.ComputeParseResult(parsed.Root, []));
        fields["requirements"] = Hash(FrontEndMemoryProbe.RequirementFingerprint(parsed.Root));
        fields["editor"] = Hash(Editor(SemanticModelBuilder.Build(parsed)));
        var (views, other, placeholders) = Elaborations(parsed.Root);
        fields["provisionalElaborations"] = views.ToString(CultureInfo.InvariantCulture);
        fields["otherElaborations"] = other.ToString(CultureInfo.InvariantCulture);
        fields["placeholders"] = placeholders.ToString(CultureInfo.InvariantCulture);

        if (!parsed.HasErrors)
        {
            var expr = new Expr.AlgorithmExpr(parsed.Root);
            if (job.Module is null)
                Counted("sync", Evaluator.RunCountedObserved(expr, limits, randomSeed: 7));
            Counted("async", Evaluator.RunCountedObservedAsync(expr, limits, randomSeed: 7).GetAwaiter().GetResult());
            if (job.Module != null)
            {
                Counted("twin", Evaluator.RunCountedObservedAsync(expr, limits, randomSeed: 7,
                    zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache()).GetAwaiter().GetResult());
                fields["editorAfter"] = Hash(Editor(SemanticModelBuilder.Build(parsed)));
            }
        }

        if (job.Module is null)
            Public("public", KatLangEngine.Run(source, options));
        Public("publicAsync", KatLangEngine.RunAsync(source, options).GetAwaiter().GetResult());
        return fields;
    }

    private void Fetches(string route) => fields[route + ".fetches"] = Interlocked.Exchange(ref fetches, 0).ToString(CultureInfo.InvariantCulture);

    private void Counted(string route, (EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) run)
    {
        Fetches(route);
        foreach (var counter in Counters)
            fields[route + ".budget." + counter.Name] = Convert.ToString(counter.GetValue(run.Budget), CultureInfo.InvariantCulture)!;
        if (run.Result.IsOk)
            Value(route, run.Result.Value.Value, run.Result.Value.EmittedCount);
        else
            Error(route, KatLangError.FromEvalError(run.Result.Error));
    }

    private void Public(string route, RunResult result)
    {
        Fetches(route);
        fields[route + ".kind"] = result.GetType().Name;
        switch (result)
        {
            case RunResult.Success success:
                Value(route, success.Value, success.EmittedCount);
                break;
            case RunResult.NoProgramOutput none:
                Error(route, none.Diagnostic);
                break;
            case RunResult.ParseFailure parse:
                for (var i = 0; i < parse.Errors.Count; i++) Error($"{route}[{i}]", parse.Errors[i]);
                break;
            case RunResult.EvalFailure eval:
                for (var i = 0; i < eval.Errors.Count; i++) Error($"{route}[{i}]", eval.Errors[i]);
                break;
            default: throw new InvalidOperationException(result.GetType().Name);
        }
    }

    private void Value(string route, Result result, int count)
    {
        fields[route + ".emittedCount"] = count.ToString(CultureInfo.InvariantCulture);
        Text(route + ".value", FrontEndMemoryProbe.ValueFingerprint(result));
    }

    // JSON replaces unpaired surrogates. Preserve the exact data for such test inputs too.
    private void Text(string key, string value)
    {
        fields[key] = value;
        if (value.AsSpan().IndexOfAnyInRange('\uD800', '\uDFFF') >= 0)
            fields[key + ".utf16"] = Convert.ToBase64String(MemoryMarshal.AsBytes(value.AsSpan()));
    }

    private void Error(string route, KatLangError error)
    {
        var key = route + ".error.";
        fields[key + "code"] = error.Code.ToString();
        Text(key + "message", error.Message);
        fields[key + "span"] = error.Span.ToString()!;
        fields[key + "resourceLimit"] = error.IsResourceLimit.ToString();
        var source = error.Source;
        var depth = 0;
        while (source is EvalError.WithContext frame)
        {
            var prefix = $"{key}context[{depth++}].";
            fields[prefix + "span"] = frame.Span.ToString()!;
            Payload(prefix, frame.ErrorContext);
            source = frame.Inner;
        }

        if (source != null) Payload(key, source);
    }

    // Read each concrete variant's public payload, including list contents. Record ToString loses them.
    private void Payload(string key, object record)
    {
        fields[key + "type"] = record.GetType().Name;
        foreach (var property in record.GetType().GetProperties()
                     .Where(static p => p.GetIndexParameters().Length == 0)
                     .OrderBy(static p => p.Name, StringComparer.Ordinal))
        {
            var value = property.GetValue(record);
            Text(key + "payload." + property.Name, value is string text ? text : JsonSerializer.Serialize(value));
        }
    }

    // Every algorithm with an elaboration identity inside a placeholder's content, and outside every placeholder.
    private static (int InViews, int Elsewhere, int Placeholders) Elaborations(Algorithm root)
    {
        var (inViews, elsewhere, placeholders) = (0, 0, 0);
        HashSet<object>[] seen = [new(ReferenceEqualityComparer.Instance), new(ReferenceEqualityComparer.Instance)];
        var pending = new Stack<(object Node, bool InView)>();
        pending.Push((root, false));
        while (pending.TryPop(out var item))
        {
            var (node, inView) = item;
            if (!seen[inView ? 1 : 0].Add(node))
                continue;
            if (node is Algorithm algorithm)
            {
                if (algorithm.DeferredRegion is not null)
                {
                    placeholders++;
                    inView = true;
                }
                else if (algorithm.Declaration is { IsElaboration: true })
                {
                    if (inView) inViews++;
                    else elsewhere++;
                }
            }

            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
            {
                if (child is not ScopeCtx)
                    pending.Push((child, inView));
            }
        }

        return (inViews, elsewhere, placeholders);
    }

    private static string Editor(SemanticModel model)
    {
        var text = new StringBuilder();
        foreach (var occurrence in model.IdentifierOccurrences)
            text.Append("O ").Append(occurrence.Name).Append('@').Append(occurrence.Span).Append(' ').Append(occurrence.Kind).Append('\n');
        foreach (var declaration in model.Declarations)
            text.Append("D ").Append(declaration.Name).Append('@').Append(declaration.Span).Append(' ').Append(declaration.Kind).Append('\n');
        foreach (var resolution in model.IdentifierResolutions)
            text.Append("R ").Append(resolution.Occurrence.Name).Append('@').Append(resolution.Occurrence.Span).Append(' ')
                .Append(resolution.Classification).Append(" -> ").Append(resolution.ResolvedDeclaration?.Span.ToString() ?? "-")
                .Append(' ').Append(Property(resolution.ResolvedProperty)).Append('\n');
        foreach (var property in model.PropertyInfos)
            text.Append("P ").Append(Property(property)).Append('\n');
        foreach (var scope in model.ScopeVisibilities)
        {
            text.Append("S ").Append(scope.Span?.ToString() ?? "-").Append(' ').Append(scope.NestingDepth).Append(':');
            foreach (var symbol in scope.Symbols)
                text.Append(' ').Append(symbol.Name).Append('/').Append(symbol.Classification).Append('/')
                    .Append(symbol.Declaration?.Span.ToString() ?? "-").Append('/').Append(symbol.Members.Count);
            text.Append('\n');
        }

        return text.ToString();
    }

    private static string Property(KatLang.Semantics.PropertyInfo? property)
        => property is null ? "-" : $"{property.Name}@{property.Declaration?.Span.ToString() ?? "-"}:{property.Shape}:{property.IsPublic}:{property.Exposure}"
            + "(" + string.Join(",", property.Parameters.Select(static p => p.Name + ":" + p.Kind)) + ")"
            + "[" + string.Join(";", property.ConditionalBranches.Select(static b => b.HeadText + "|" + string.Join(",", b.BinderNames))) + "]";
}
