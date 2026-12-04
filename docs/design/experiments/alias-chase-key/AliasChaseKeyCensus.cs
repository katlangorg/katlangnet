// Alias chase key experiment (docs/design/experiments/alias-chase-key/README.md). reproduce.ps1 copies this class
// into a scratch copy of dotnet/tests/KatLang.Tests, beside the probe instrument.py installs in the library; it is
// never built in the repository. Run it with ALIAS_CHASE_KEY_OUT set to an output directory; ALIAS_CHASE_KEY_MODE=chain
// selects the mutant arm (the chase's visited key carries the whole activation chain).
using System.Globalization;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using KatLang.Evaluation.Caching;
using KatLang.ParserFuzz;
using KatLang.Tests.LanguageSpec;
using Probe = KatLang.Evaluator.AliasChaseKeyProbe;

namespace KatLang.Tests;

public sealed class AliasChaseKeyCensus
{
    private sealed record CensusCase(string Corpus, string Id, Expr Program, bool Divergence, Func<string?> LeanProgram, string? LeanRootRows);

    private sealed class Row
    {
        public required CensusCase Case { get; init; }
        public string Outcome { get; set; } = "";
        public string TwinOutcome { get; set; } = "";
        public int Runs, Visits, Cycles, Revisits, ActivatedVisits, MultiActivationVisits, MaxActivations, MaxDepth;
        public int FdViolations, MintViolations, Resumes, ResumeDisagreements;
        public int ControlsBuilt, ControlsSensitive, ControlsNoActivation, ControlsNoOuterLevel, ControlsHostLevel;
        public int ControlsRefusedByEncoder, ControlsEncoded;
    }

    [Fact]
    public async Task Census()
    {
        var output = Environment.GetEnvironmentVariable("ALIAS_CHASE_KEY_OUT");
        Assert.False(string.IsNullOrEmpty(output), "Set ALIAS_CHASE_KEY_OUT to the output directory.");
        Directory.CreateDirectory(output!);
        var mode = Probe.FullChain ? "chain" : "nearest";
        long serial = 1L << 40;

        var rows = new List<Row>();
        foreach (var census in Cases())
        {
            var row = new Row { Case = census };
            Probe.Drain();
            Probe.Enabled = true;
            try
            {
                row.Outcome = HostParentDifferentialHarness.Observe(new HostParentCase(census.Id, census.Corpus, census.Program, [])).Neutral;
                // Force the async twin on the thread pool with a nonsuspending run-scoped cache.
                var (twin, _) = await Task.Run(async () => await Evaluator.RunCountedObservedAsync(census.Program,
                    zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache()));
                row.TwinOutcome = twin.IsError
                    ? $"err {DifferentialErrors.Observe(twin.Error).Category}"
                    : $"ok raw={SemanticExplorerHarness.Neutral(twin.Value.Value)} n={twin.Value.EmittedCount}";
            }
            finally
            {
                Probe.Enabled = false;
            }

            var (visits, resumes) = Probe.Drain();
            foreach (var run in visits.GroupBy(static visit => visit.Run, ReferenceEqualityComparer.Instance))
            {
                row.Runs++;
                var keyChains = new Dictionary<object, ParameterActivation?[]>();
                var minted = new Dictionary<ParameterActivation, ParameterActivation?[]>(ReferenceEqualityComparer.Instance);
                foreach (var visit in run)
                {
                    row.Visits++;
                    if (!visit.Added)
                        row.Cycles++;
                    if (keyChains.TryGetValue(visit.Key, out var first))
                    {
                        row.Revisits++;
                        if (!Probe.SameChain(first, visit.Chain))
                            row.FdViolations++;
                    }
                    else
                    {
                        keyChains.Add(visit.Key, visit.Chain);
                    }

                    var activations = visit.Chain.Count(static activation => activation is not null);
                    if (activations > 0)
                        row.ActivatedVisits++;
                    if (activations > 1)
                        row.MultiActivationVisits++;
                    row.MaxActivations = Math.Max(row.MaxActivations, activations);
                    row.MaxDepth = Math.Max(row.MaxDepth, visit.Chain.Length);
                    for (var index = 0; index < visit.Chain.Length; index++)
                    {
                        if (visit.Chain[index] is not { } activation)
                            continue;
                        var above = visit.Chain[(index + 1)..];
                        if (minted.TryGetValue(activation, out var recorded))
                        {
                            if (!Probe.SameChain(recorded, above))
                                row.MintViolations++;
                        }
                        else
                        {
                            minted.Add(activation, above);
                        }
                    }
                }
            }

            foreach (var resume in resumes)
            {
                row.Resumes++;
                if (resume.Same != resume.SameProductionKey || (resume.SameProductionKey && !resume.SameChain))
                    row.ResumeDisagreements++;
            }

            // The controls run after the case's runs are over (see Probe.ChangeOuterActivation).
            foreach (var visit in visits)
            {
                var control = Probe.ChangeOuterActivation(visit.Step, serial++);
                switch (control.Kind)
                {
                    case Probe.ControlKind.Built:
                        row.ControlsBuilt++;
                        if (control.ProductionKeyEqual && control.NearestSame && control.ChainDiffers &&
                            control.ArmReportsCycle == !Probe.FullChain)
                            row.ControlsSensitive++;
                        // Representability: the encoder refuses every evaluator-created level (owner or activation).
                        try
                        {
                            LeanAstEncoder.EncodeAlgorithm(control.Step!);
                            row.ControlsEncoded++;
                        }
                        catch (NotSupportedException e) when (e.Message.Contains("cannot encode an evaluator-created ScopeCtx", StringComparison.Ordinal))
                        {
                            row.ControlsRefusedByEncoder++;
                        }
                        break;
                    case Probe.ControlKind.NoActivation:
                        row.ControlsNoActivation++;
                        break;
                    case Probe.ControlKind.NoOuterLevel:
                        row.ControlsNoOuterLevel++;
                        break;
                    case Probe.ControlKind.HostLevelOnTheWay:
                        row.ControlsHostLevel++;
                        break;
                }
            }

            rows.Add(row);
        }

        WriteRows(Path.Combine(output!, $"csharp-{mode}.tsv"), rows);
        WriteRepresentability(Path.Combine(output!, $"representability-{mode}.txt"));
        WriteCrossExposurePair(Path.Combine(output!, $"cross-exposure-{mode}.lean"));
        File.WriteAllLines(Path.Combine(output!, $"skipped-{mode}.txt"), Skipped);
        if (!Probe.FullChain)
            WriteLeanDriver(Path.Combine(output!, "AliasChaseKeyDriver.lean"), Path.Combine(output!, "lean-cases.tsv"), rows);
    }

    // Lean 14 C3: two views of ONE declaration put the same alias in opposite exposure slots.
    // Encode the whole public graph in one call so the views share a provenance namespace.
    private static void WriteCrossExposurePair(string path)
    {
        var first = new Algorithm.Alias(null, [], [], new Expr.Param("p"));
        var second = new Algorithm.Alias(null, [], [], new Expr.Param("p"));
        var exported = new Property("A", first);
        var local = new Property("B", second, Exposure: PropertyExposure.LocalOnlyCapturedAncestorParameters)
            { RequiredAncestorParameters = ["p"] };
        var left = new Algorithm.User(null, [new CaptureParameterPattern("p")], [], [exported, local], [new Expr.Num(1)]);
        var right = left with { Properties = [exported with { Value = second }, local with { Value = first }] };
        var pair = new Expr.Capture([new Expr.AlgorithmExpr(left), new Expr.AlgorithmExpr(right)]);
        var encoded = LeanAstEncoder.EncodeExpr(pair);

        // Supply the report's one owning invocation after constructing the public input graph.
        var ctx = Evaluator.EvalCtx.Empty;
        var activation = ParameterActivation.Capture([], ctx, [], invoked: true);
        var a = Probe.CellInView(left, first, activation, ctx);
        var b = Probe.CellInView(right, first, activation, ctx);
        Assert.Same(exported, a.Binding);
        Assert.Same(right.Properties[1], b.Binding);
        Assert.Same(a.Key.BindingIdentity, b.Key.BindingIdentity);
        Assert.Same(a.Key.ValueEnvironmentIdentity, b.Key.ValueEnvironmentIdentity);
        Assert.Same(a.Key.RunIdentity, b.Key.RunIdentity);
        Assert.False(ZeroArgPropertyCacheKeyComparer.OwnerIdentityEquals(a.Key.OwnerIdentity, b.Key.OwnerIdentity));
        Assert.False(ZeroArgPropertyCacheKeyComparer.Instance.Equals(a.Key, b.Key));
        File.WriteAllText(path, $"open KatLang in\n#guard CrossExposure.observes ({encoded}) true\n");
    }

    private static IEnumerable<CensusCase> Cases()
    {
        foreach (var hostCase in HostParentDifferentialCorpus.AllCases())
            yield return new("host-parent", hostCase.Id, hostCase.Program, hostCase.Divergence is not null,
                () => LeanAstEncoder.EncodeExpr(hostCase.Program), null);

        foreach (var (id, program) in HostBuiltTrees())
            yield return new("host-built", id, program, false, () => LeanAstEncoder.EncodeExpr(program), null);

        foreach (var reentryCase in ConsultedLevelReentryFamily.Cases.Where(static c => !c.Recovering))
        {
            if (FromSource("consulted-level", reentryCase.Id, reentryCase.Source) is { } census)
                yield return census;
        }

        foreach (var (id, source) in TargetedSources())
        {
            if (FromSource("targeted", id, source) is { } census)
                yield return census;
        }

        foreach (var spec in LanguageSpecCorpus.AllCases())
        {
            if (spec.Outcome == SpecOutcome.ParseError || spec.LeanProgram is null || spec.LeanProgramOverride is not null)
                continue;
            var root = SourceProvenance.ParseValid(spec.Source).Root;
            var leanProgram = spec.LeanProgram;
            yield return new("language-spec", spec.Id, new Expr.AlgorithmExpr(root), false, () => leanProgram, spec.LeanRootRows);
        }

        foreach (var explorer in SemanticExplorerCorpus.AllCases())
        {
            if (explorer.LeanProgram is not { } leanProgram)
                continue;
            var parsed = Parser.Parse(explorer.Source);
            if (parsed.HasErrors)
                continue;
            yield return new("semantic-explorer", explorer.Id, new Expr.AlgorithmExpr(parsed.Root), false, () => leanProgram, explorer.LeanRootRows);
        }
    }

    // Cases whose source did not parse, written beside the rows.
    private static readonly List<string> Skipped = [];

    private static CensusCase? FromSource(string corpus, string id, string source)
    {
        Algorithm.User root;
        try
        {
            root = SourceProvenance.ParseValid(source).Root;
        }
        catch (Exception exception)
        {
            Skipped.Add($"{corpus}\t{id}\t{Flatten(exception.Message)}");
            return null;
        }
        return new(corpus, id, new Expr.AlgorithmExpr(root), false, () => LeanAstEncoder.EncodeProgram(root), LeanAstEncoder.EncodeRootRowInputs(root));
    }

    // CallableAliasBindingIndirectionTests: a host-built cycle closed through an open (the runtime chase reports it)
    // and a shared host alias revisited in a different scope (not a cycle).
    private static IEnumerable<(string Id, Expr Program)> HostBuiltTrees()
    {
        var lib = new Algorithm.User(null, [], [], [new Property("X", new Algorithm.Alias(null, [], [], new Expr.Resolve("A")), IsPublic: true)], []);
        yield return ("host-cycle-through-open", new Expr.AlgorithmExpr(new Algorithm.User(
            null,
            [],
            [new Expr.Resolve("Lib")],
            [new Property("Lib", lib), new Property("A", new Algorithm.Alias(null, [], [], new Expr.Resolve("X")))],
            [new Expr.Call(new Expr.Resolve("A"), [new Expr.Num(1)])])));

        var shared = new Algorithm.Alias(null, [], [], new Expr.Resolve("F"));
        var terminal = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Param("x")]);
        var sharedLib = new Algorithm.User(null, [], [], [new Property("A", shared), new Property("F", terminal)], []);
        var indirect = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("Lib"), "A", null));
        yield return ("host-shared-alias-revisit", new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", shared), new Property("F", indirect), new Property("Lib", sharedLib)],
            [new Expr.Call(new Expr.Resolve("A"), [new Expr.Num(5)])])));
    }

    // Aliases declared under nested activations, called more than once: the visits with more than one activated
    // level on the declaring chain, which is where the two keys could differ.
    private static IEnumerable<(string Id, string Source)> TargetedSources()
    {
        yield return ("nested-static-block", """
            F(x) = {
              G(y) = {
                H(z) = z + x + y
                S = {
                  A = H
                }
                S.A(1)
              }
              G(1) + G(2)
            }
            F(10) + F(20)
            """);
        yield return ("nested-direct", """
            F(x) = {
              G(y) = {
                H(z) = z * x + y
                A = H
                A(2) + A(3)
              }
              G(x) + G(x + 1)
            }
            F(1) + F(2)
            """);
        yield return ("runtime-row-twice", """
            Use(f) = {
              A = f
              A(9)
            }
            Twice(g) = Use(g) + Use(g)
            Inc(x) = x + 1
            Twice(Inc)
            """);
        yield return ("carrier-passed-on", """
            Pass(f) = {
              A = f
              Next(A)
            }
            Next(h) = {
              B = h
              B(1)
            }
            Inc(x) = x + 1
            Pass(Inc) + Pass(Inc)
            """);
        yield return ("nested-runtime-member", """
            Box = {
              G(x) = x * 10
            }
            Wrap(b) = {
              Inner(y) = {
                A = b.G
                A(y)
              }
              Inner(1) + Inner(2)
            }
            Wrap(Box) + Wrap(Box)
            """);
        yield return ("nested-algorithm-link", """
            R(x) = x + 100
            F(x) = {
              G(y) = {
                A = R.Algorithm
                A(x + y)
              }
              G(1) + G(2)
            }
            F(1) + F(2)
            """);
        yield return ("three-levels", """
            F(x) = {
              G(y) = {
                K(w) = {
                  H(z) = z + x + y + w
                  S = {
                    A = H
                  }
                  S.A(1) + S.A(2)
                }
                K(1) + K(2)
              }
              G(1) + G(2)
            }
            F(10) + F(20)
            """);
        yield return ("link-chain", "Box = {\n  public M = Box\n  public V = 7\n  V(1)\n}\nA6 = Box\n"
            + "A5 = A6.Algorithm\nA4 = A5.Algorithm\nA3 = A4.Algorithm\nA2 = A3.Algorithm\nA1 = A2.Algorithm\nA1");
        yield return ("activation-route-reuse", """
            Box = {
              public M = Box
              public Algorithm = 5
              public V = 7
            }
            W(k) = {
              A2 = Box
              A1 = A2.Algorithm
              A1
            }
            W(1), W(2)
            """);
        yield return ("nested-route-reuse", """
            Box = {
              public M = Box
              public V = 7
            }
            F(x) = {
              W(k) = {
                A3 = Box
                A2 = A3.Algorithm
                A1 = A2.Algorithm
                A1.V + k + x
              }
              W(1) + W(2)
            }
            F(10) + F(20)
            """);
        yield return ("nested-link-chain", """
            F(x) = {
              G(y) = {
                Box = {
                  public M = Box
                  public V = 7
                }
                A4 = Box
                A3 = A4.Algorithm
                A2 = A3.Algorithm
                A1 = A2.Algorithm
                A1.V + x + y
              }
              G(1) + G(2)
            }
            F(1) + F(2)
            """);
        yield return ("nested-alias-chain", """
            F(x) = {
              G(y) = {
                H(z) = z + y
                A = H
                B = A
                C = B
                C(x)
              }
              G(1) + G(2)
            }
            F(5) + F(6)
            """);
    }

    private static void WriteRows(string path, List<Row> rows)
    {
        var text = new StringBuilder();
        text.Append("corpus\tid\tdivergence\toutcome\ttwinAgrees\truns\tvisits\tcycles\trevisits\tactivatedVisits\tmultiActivationVisits\t")
            .Append("maxActivations\tmaxDepth\tfdViolations\tmintViolations\tresumes\tresumeDisagreements\t")
            .Append("controlsBuilt\tcontrolsSensitive\tcontrolsNoActivation\tcontrolsNoOuterLevel\tcontrolsHostLevel\t")
            .Append("controlsRefusedByEncoder\tcontrolsEncoded\n");
        foreach (var row in rows)
        {
            text.Append(CultureInfo.InvariantCulture,
                $"{row.Case.Corpus}\t{row.Case.Id}\t{(row.Case.Divergence ? 1 : 0)}\t{Flatten(row.Outcome)}\t{(row.TwinOutcome == row.Outcome ? 1 : 0)}\t{row.Runs}\t{row.Visits}\t{row.Cycles}\t")
                .Append(CultureInfo.InvariantCulture,
                $"{row.Revisits}\t{row.ActivatedVisits}\t{row.MultiActivationVisits}\t{row.MaxActivations}\t{row.MaxDepth}\t")
                .Append(CultureInfo.InvariantCulture,
                $"{row.FdViolations}\t{row.MintViolations}\t{row.Resumes}\t{row.ResumeDisagreements}\t")
                .Append(CultureInfo.InvariantCulture,
                $"{row.ControlsBuilt}\t{row.ControlsSensitive}\t{row.ControlsNoActivation}\t{row.ControlsNoOuterLevel}\t{row.ControlsHostLevel}\t")
                .Append(CultureInfo.InvariantCulture, $"{row.ControlsRefusedByEncoder}\t{row.ControlsEncoded}\n");
        }
        File.WriteAllText(path, text.ToString());
    }

    // The Lean half: every case with at least one C# visit whose program Lean can run, through the instrumented
    // scratch build of KatLang.lean. Each run is delimited by RUN/END traces; the probe's AKEY traces fall between.
    private static void WriteLeanDriver(string path, string manifestPath, List<Row> rows)
    {
        var text = new StringBuilder();
        text.Append("""
            import KatLang

            /-! Generated by AliasChaseKeyCensus (docs/design/experiments/alias-chase-key). Run with `lake env lean --run`. -/

            set_option maxRecDepth 4096

            namespace AliasChaseKeyDriver
            open KatLang


            """).Append(LeanObsTemplate.SharedDefinitions).Append("""


            /-- `obs` of the shared definitions, with each run delimited by traces. -/
            def observe (id : String) (c : ProgramCase) : String :=
              let counted := dbgTrace s!"RUN {id} counted" fun _ => (runCountedM c.expr c.rootRows).run EvalState.empty
              let plain := dbgTrace s!"RUN {id} plain {counted matches .ok _}" fun _ => runResult c.expr c.rootRows
              let o := match counted, plain with
                | .ok ((r, n), _), .ok r2 =>
                    if r == r2 then s!"ok raw={neutral r} n={n}"
                    else s!"internalMismatch counted={neutral r} plain={neutral r2}"
                | .error e1, .error e2 =>
                    if errCategory e1 == errCategory e2 then s!"err {errCategory e1}"
                    else s!"internalMismatch countedErr={errCategory e1} plainErr={errCategory e2}"
                | .ok ((r, _), _), .error e2 => s!"internalMismatch counted=ok:{neutral r} plain=err:{errCategory e2}"
                | .error e1, .ok r2 => s!"internalMismatch counted=err:{errCategory e1} plain=ok:{neutral r2}"
              dbgTrace s!"END {id}" fun _ => o


            """);
        var manifest = new StringBuilder("corpus\tid\tlean\treason\n");
        var entries = new List<string>();
        var index = 0;
        foreach (var row in rows)
        {
            if (row.Visits == 0)
                continue;
            string? program;
            try
            {
                program = row.Case.LeanProgram();
            }
            catch (Exception exception)
            {
                manifest.Append(CultureInfo.InvariantCulture, $"{row.Case.Corpus}\t{row.Case.Id}\t0\t{Flatten(exception.GetType().Name + ": " + exception.Message)}\n");
                continue;
            }
            if (program is null)
            {
                manifest.Append(CultureInfo.InvariantCulture, $"{row.Case.Corpus}\t{row.Case.Id}\t0\tno Lean program\n");
                continue;
            }

            var name = $"c{index++}";
            text.Append(CultureInfo.InvariantCulture, $"def {name} : Expr :=\n  {program}\n\n");
            var quoted = LeanAstEncoder.QuoteString(row.Case.Id);
            entries.Add(row.Case.LeanRootRows is { } rootRows
                ? $"({quoted}, withRootRows {name} {rootRows})"
                : $"({quoted}, ({{ expr := {name} }} : ProgramCase))");
            manifest.Append(CultureInfo.InvariantCulture, $"{row.Case.Corpus}\t{row.Case.Id}\t1\t\n");
        }

        text.Append("def cases : List (String × ProgramCase) := [\n  ")
            .Append(string.Join(",\n  ", entries))
            .Append("]\n\nend AliasChaseKeyDriver\n\n")
            .Append("""
                def main : IO Unit := do
                  for (id, c) in AliasChaseKeyDriver.cases do
                    IO.println s!"{id}\t{AliasChaseKeyDriver.observe id c}"

                """);
        File.WriteAllText(path, text.ToString().ReplaceLineEndings("\n"));
        File.WriteAllText(manifestPath, manifest.ToString());
    }

    // Who can build a level with an activation: the property's accessors and the assemblies the library trusts.
    private static void WriteRepresentability(string path)
    {
        var property = typeof(ScopeCtx).GetProperty("Activation", BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public)!;
        var text = new StringBuilder();
        text.Append(CultureInfo.InvariantCulture, $"ScopeCtx.Activation getter: {Access(property.GetMethod!)}; init accessor: {Access(property.SetMethod!)}\n");
        var owner = typeof(ScopeCtx).GetProperty("Owner", BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public)!;
        text.Append(CultureInfo.InvariantCulture, $"ScopeCtx.Owner getter: {Access(owner.GetMethod!)}; init accessor: {Access(owner.SetMethod!)}\n");
        var friends = typeof(ScopeCtx).Assembly.GetCustomAttributes<InternalsVisibleToAttribute>().Select(static a => a.AssemblyName).Order(StringComparer.Ordinal);
        text.Append("InternalsVisibleTo: ").Append(string.Join(", ", friends)).Append('\n');
        File.WriteAllText(path, text.ToString());

        static string Access(MethodInfo method)
            => method.IsPublic ? "public" : method.IsAssembly ? "internal" : method.IsFamilyOrAssembly ? "protected internal"
                : method.IsFamilyAndAssembly ? "private protected" : method.IsPrivate ? "private" : "other";
    }

    private static string Flatten(string text) => text.Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ');
}
