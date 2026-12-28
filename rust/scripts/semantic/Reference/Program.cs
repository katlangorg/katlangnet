// Whole front end and the pre-evaluation walk. No evaluator, I/O on behalf
// of the programs or implementation changes. The downloader is a closed map.
using KatLang;
using KatLang.Evaluation;
using System.Text;
using System.Text.Json;

static class Program
{
    static object DiagnosticRow(Diagnostic d) => new object?[] {
        d.Severity.ToString(), d.Code.ToString(), Graph.At(d.Span), d.Message,
        d.RelatedModule is { } m ? new object?[]{m.CanonicalUrl, Graph.At(m.Span), m.ParserMessage} : null
    };

    static object Reports(IReadOnlyList<Diagnostic> rows) => new {
        count = (rows as DiagnosticBag)?.ReportedCount,
        errors = (rows as DiagnosticBag)?.ReportedErrorCount,
        list = rows.Select(DiagnosticRow)
    };

    /// The evaluator measures the tree before the static walk. Its weights
    /// differ from those of the elaboration gate.
    static string Admission(Algorithm root)
    {
        var program = new Expr.AlgorithmExpr(root);
        return AstStructuralPreflight.Check(program, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeSpreadChains) is { } found
            ? found.Kind + JsonSerializer.Serialize(Graph.At(found.Span))
            : AlgorithmValidation.FindFirstPreEvaluationViolation(program)?.GetType().Name ?? "admitted";
    }

    static string Refusal(EvalError error) => error switch
    {
        EvalError.AstDepthLimitExceeded => "DepthExceeded",
        EvalError.AstCycleDetected => "CycleDetected",
        _ => error.GetType().Name
    } + JsonSerializer.Serialize(Graph.At(error.Span));

    /// One run asks for the waiting clauses of an admitted program in the
    /// order of the published tree, and for those inside a body once it joins.
    /// It asks for a refused clause a second time. The front end answers with
    /// the body or with its reports. The run then admits the body.
    static async Task<List<object>> Select(Algorithm root, Graph recorder, Names lookup, List<string> requests, List<object> systems)
    {
        var program = new DeferredBodyAdmission(new Expr.AlgorithmExpr(root), EvaluationLimits.MaxSupportedAstDepth);
        var rows = new List<object>();
        var met = 0;
        var queue = new Queue<(int Number, DeferredModuleRegion Region)>();
        void Meet() { foreach (var clause in recorder.Waiting) queue.Enqueue((met++, clause)); }
        Meet();
        while (queue.TryDequeue(out var next))
        {
            for (var attempt = 0; attempt < 2 && rows.Count < 8; attempt++)
            {
                requests.Clear();
                var earlier = systems.Count;
                var result = await next.Region.MaterializeAsync(CancellationToken.None);
                object? reports = null;
                string? admission = null;
                List<object>? graph = null, names = null;
                if (result.IsError)
                    reports = ((EvalError.ModuleRegionMaterializationFailed)result.Error).Diagnostics.Select(DiagnosticRow).ToArray();
                else if (program.Admit(next.Region, result.Value) is { } refused)
                    admission = Refusal(refused);
                else
                {
                    admission = "admitted";
                    recorder.Joined.Add(next.Region, result.Value);
                    graph = recorder.Read(result.Value);
                    names = lookup.Read(next.Region);
                    Meet();
                }
                rows.Add(new {
                    clause = next.Number, requests = requests.ToArray(), reports,
                    systems = systems.Skip(earlier).ToArray(), admission, graph, names
                });
                if (graph is not null) break;
            }
        }
        return rows;
    }

    static object SystemOf(SignatureSelectionProbe probe)
    {
        var ids = new Dictionary<object,int>(ReferenceEqualityComparer.Instance);
        int Identity(object key)
        {
            if (!ids.TryGetValue(key, out var i)) ids.Add(key, i = ids.Count);
            return i;
        }
        var equations = probe.Equations.Select(e => new {
            name = e.Name, own = e.Own.Select(Graph.Shape).ToArray(),
            forwardable = e.Forwardable.Order(StringComparer.Ordinal).ToArray(), link = e.IsLink,
            reads = e.References.Select(r => new {
                name = r.DisplayName, at = Graph.At(r.Reference.Span), id = Identity(r.Identity),
                target = r.Target, guard = r.Guard, external = r.External?.ParameterPatterns.Select(Graph.Shape).ToArray()
            }).ToArray()
        }).ToArray();
        var facts = probe.Selection.Facts.OrderBy(x => x.Key).Select(x => new {
            key = x.Key, patterns = x.Value.Patterns.Select(Graph.Shape).ToArray(), violation = x.Value.Violation?.ToString(),
            lifted = x.Value.IsLifted, requires = x.Value.Requires
        }).ToArray();
        var refusals = probe.Selection.Refusals.Select(x => new {
            equations = x.Equations, links = x.Links, outcome = x.Outcome.ToString()
        }).ToArray();
        return new { equations, facts, refusals };
    }

    static async Task<object> Observe(JsonElement input)
    {
        var id = input.GetProperty("id").GetString();
        var source = input.TryGetProperty("units", out var units)
            ? new string(units.EnumerateArray().Select(u => (char)u.GetUInt16()).ToArray())
            : input.GetProperty("source").GetString()!;
        var cap = input.TryGetProperty("limit",out var limit) ? limit.GetInt32() : 1000;
        var events = new List<string>();
        var requests = new List<string>();
        var systems = new List<object>();
        var obs = new FrontEndTraversalObservations {
            StageObserver = (name, begin) => {
                if (FrontEndPassStage.IsPass(name)) events.Add((begin ? "+" : "-") + name);
            },
            OnSignatureSelection = probe => systems.Add(SystemOf(probe))
        };
        bool enabled = input.TryGetProperty("modules",out var modules);
        ValueTask<string> Fetch(string url,CancellationToken cancel)
        {
            cancel.ThrowIfCancellationRequested();
            requests.Add(url);
            return modules.TryGetProperty(url,out var body)
                ? ValueTask.FromResult(body.GetString()!)
                : throw new InvalidOperationException("404 Not Found");
        }
        var options = new RunOptions {
            TraversalObservations = obs,
            DownloadCode = enabled ? Fetch : null,
            AllowedHosts = ["modules.example", "katlang.org"],
            HostOperations = input.TryGetProperty("probeHost", out _) ? HostOperations.Create(
                HostOperation.Create("Probe", (_, _) => throw new InvalidOperationException("admission ran a row"))) : null,
            SourceProcessingLimits = new SourceProcessingLimits {
                MaxDiagnosticCount = cap,
                MaxAggregateSourceLength = input.TryGetProperty("aggregate", out var aggregate) ? aggregate.GetInt64() : null,
                MaxModuleDepth = input.TryGetProperty("moduleDepth", out var depth) ? depth.GetInt32() : null,
                MaxModuleCount = input.TryGetProperty("moduleCount", out var count) ? count.GetInt32() : null,
                MaxStaticStructureBytes = input.TryGetProperty("bytes",out var b) ? b.GetInt64() : null
            }
        };
        var result = enabled
            ? await FrontEndPipeline.ProcessAsync(source, options)
            : FrontEndPipeline.Process(source, options);
        // A refusal before parsing returns a plain list. Do not parse the
        // rejected text or attribute a bag, pass counters or a tree to it.
        if (result.Diagnostics is not DiagnosticBag && input.TryGetProperty("aggregate", out _))
            return new {
                id, requests, events, systems,
                rejected = result.HasErrors, deferred = result.HasDeferredModuleRegions,
                reports = result.Diagnostics.Select(DiagnosticRow)
            };
        var raw = Parser.ParseSyntax(source, new DiagnosticBag(cap));
        var lex = new DiagnosticBag(cap);
        if (raw.Diagnostics.ReportedCount > 0 && source.Length <= SourceProcessingLimits.MaxSupportedSourceLength)
            _ = Lexer.Tokenize(source, lex, new List<SourcePosition>());
        var root = result.ElaboratedRoot;
        var recorder = new Graph();
        var graph = recorder.Read(root);
        var lookup = new Names(recorder);
        var names = lookup.Read(root, options.HostOperations);
        List<object>? boundaries = null;
        object? positions = null;
        var missing = LoadElaborationGuard.TryFindFirstUnresolvedLoad(root, out _);
        var actual = result.Diagnostics as DiagnosticBag ?? throw new InvalidDataException("missing counters");
        var later = actual.ReportedCount > raw.Diagnostics.ReportedCount;
        if (later || enabled || missing)
        {
            var standard = requests;
            requests = [];
            var (observed, counters, places) = await Boundaries.Replay(source, options);
            if (!requests.SequenceEqual(standard) ||
                !counters.Cast<object[]>().Skip(1).SkipLast(1).Select(c => (string)c[0]).SequenceEqual(events) ||
                JsonSerializer.Serialize(Reports(observed.Diagnostics)) != JsonSerializer.Serialize(Reports(actual)) ||
                JsonSerializer.Serialize(new Graph().Read(observed.ElaboratedRoot)) != JsonSerializer.Serialize(graph) ||
                observed.HasDeferredModuleRegions != result.HasDeferredModuleRegions)
                throw new InvalidDataException("boundary observation diverged from unmodified entry");
            if (later) boundaries = counters;
            positions = places;
            requests = standard;
        }
        var admission = result.HasErrors || missing ? null : Admission(root);
        var rows = root.RootRowInputs is { } inputs
            ? Enumerable.Range(0, inputs.RowCount).Select(inputs.NamesOf).ToArray() : null;
        var asked = requests;
        var passes = events.ToArray();
        var selected = systems.ToArray();
        requests = [];
        var selections = admission == "admitted" ? await Select(root, recorder, lookup, requests, systems) : [];
        return new {
            id, syntax = Reports(raw.Diagnostics), reports = Reports(result.Diagnostics),
            requests = asked, events = passes, systems = selected, missing, deferred = result.HasDeferredModuleRegions,
            graph, names, rows, admission, lexical = lex.ReportedErrorCount, boundaries, positions, selections
        };
    }

    /// The front end refuses a program when the thread of the host runs out of
    /// stack. That point is no language rule, so the observer keeps it away. No
    /// fetch suspends, and the whole walk stays on this thread.
    public static int Main(string[] args)
    {
        Exception? failure = null;
        var worker = new Thread(() => {
            try { Record(args).GetAwaiter().GetResult(); } catch (Exception e) { failure = e; }
        }, 512 << 20);
        worker.Start();
        worker.Join();
        if (failure is not null) Console.Error.WriteLine(failure);
        return failure is null ? 0 : 1;
    }

    static async Task Record(string[] args)
    {
        if (args.Length != 2) throw new ArgumentException("expected input.jsonl and a fresh output.jsonl");
        using var output = new StreamWriter(File.Open(args[1], FileMode.CreateNew), new UTF8Encoding(false)) { NewLine = "\n" };
        int n = 0;
        foreach (var line in File.ReadLines(args[0]))
        {
            using var input = JsonDocument.Parse(line);
            try { output.WriteLine(JsonSerializer.Serialize(await Observe(input.RootElement))); }
            catch { Console.Error.WriteLine(input.RootElement.GetProperty("id").GetString()); throw; }
            n++;
        }
        if (n == 0) throw new InvalidDataException("empty corpus");
        Console.WriteLine($"{n} programs observed");
    }
}
