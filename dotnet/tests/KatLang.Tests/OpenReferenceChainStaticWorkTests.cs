namespace KatLang.Tests;

/// <summary>
/// THE FRONT END'S STATIC WORK ON LONG OPEN-REFERENCE CHAINS (November 2026, from the open-chain investigation over
/// <c>19c4fcd8</c>; <c>docs/design/static-structure-resolver-2026-10.md</c> § 3, <i>Open-reference chains</i>).
/// <para><c>katlang check</c> of an N-link chain <c>A0 = Lib</c>, <c>A1 = A0</c>, …, opened as <c>open AN</c>, took
/// superlinear time (2.6 s at 5,000 links, 6.8 s at 10,000) although every count of the static work below was already
/// linear: the static query engine cleared one shared read set before every computation, and that set kept the
/// capacity of the widest computation so far, a namespace certificate that reads every link
/// (<c>StaticQueryEngineTests.EachComputationRecordsItsDistinctReads_AfterAComputationAsWideAsTheSolve</c>).</para>
/// <para>Each further bare link shares its direct open head and immediate open row target across strata.
/// Structure still checks the target cycles of the requesting stratum. The per-link costs include those gates
/// and, under a root open, the opened-name search reached while the lexical binding is still unknown.</para>
/// </summary>
public sealed class OpenReferenceChainStaticWorkTests
{
    private const string Library = "Lib = {\n  public X = 7\n  public Sub = {\n    public Y = 8\n  }\n}\n";
    private static string CircularOwner(string head)
        => $"L = {{ public x = {{ public x = 1 }} }}\n{head} = {{\n    N = {{\n        open L\n        public S = x\n        0\n    }}\n    N.S.x\n}}\n5";

    private static string NameChain(string head, int length, string target)
        => $"{head}0 = {target}\n" + string.Concat(Enumerable.Range(1, length).Select(i => $"{head}{i} = {head}{i - 1}\n"));

    private static string MemberChain(int length)
        => "L = {\n  public X = 5\n  public S = L\n}\nM0 = L\n" + string.Concat(Enumerable.Range(1, length).Select(i => $"M{i} = M{i - 1}.S\n"));

    private static string Cycle(int length)
        => $"A0 = A{length}\n" + string.Concat(Enumerable.Range(1, length).Select(i => $"A{i} = A{i - 1}\n"));

    /// <summary>
    /// The compared families. Beside the settled chain, two levels keep a still-deferred provider: "verdict" opens a
    /// target on a ring of member-path bodies, so the level's member index waits for an open receiver-expansion verdict,
    /// and in "self-dependent" the provider <c>R = C</c> is a reference only if C has no input, which depends on whether
    /// the level's own opens provide <c>q</c>, so its names read presence witnesses.
    /// </summary>
    private static string Source(string family, int n) => family switch
    {
        "root-open" => $"open A{n}\n" + Library + NameChain("A", n, "Lib") + "X\n",
        "body-open" => Library + NameChain("A", n, "Lib") + $"Use = {{\n  open A{n}\n  X\n}}\nUse\n",
        "dot" => Library + NameChain("A", n, "Lib") + $"A{n}.X\n",
        "dotted-open" => Library + NameChain("A", n, "Lib") + $"Use = {{\n  open A{n}.Sub\n  Y\n}}\nUse\n",
        "member-path-open" => Library + NameChain("A", n, "Lib") + $"S = A{n}.Sub\nUse = {{\n  open S\n  Y + 1\n}}\nUse\n",
        "member-steps" => MemberChain(n) + $"Use = {{\n  open M{n}\n  X\n}}\nUse\n",
        "member-steps-dot" => MemberChain(n) + $"M{n}.X\n",
        "shared-suffix" => Library + NameChain("A", n, "Lib") + NameChain("B", n, $"A{n / 2}")
            + $"U = {{\n  open A{n}\n  V = {{\n    open B{n}\n    X\n  }}\n  V + X\n}}\nU\n",
        "ambiguous" => Library + "Lib2 = {\n  public X = 70\n}\n" + NameChain("A", n, "Lib") + NameChain("D", n, "Lib2")
            + $"Use = {{\n  open A{n}, D{n}\n  X\n}}\nUse\n",
        "cycle" => Library + Cycle(n) + $"Use = {{\n  open A{n}\n  X\n}}\nUse\n",
        "verdict" => Library + NameChain("A", n, "Lib")
            + "A1x = B1\nB1 = { public M = C2\n 0 }\nC1 = A1x.M.abs\nA2x = B2\nB2 = { public M = C1\n 0 }\nC2 = A2x.M.abs\nP3 = C1\n"
            + $"Use = {{\n  open A{n}, P3\n  X\n}}\nUse\n",
        "self-dependent" => Library + NameChain("A", n, "Lib") + "L = {\n  public q = 5\n}\n"
            + $"P = {{\n  open A{n}, R\n  public R = C\n  C = {{ open L\n  public W = 9\n  q }}\n  q + X + W\n}}\nP(1)\n",
        _ => throw new ArgumentOutOfRangeException(nameof(family), family, null),
    };

    private sealed record Work(long Keys, long Evaluations, long ConsumerReads, Dictionary<StaticQueryKind, int> KeysByFamily, string Diagnostics);

    private static Work Observe(string family, int n)
    {
        var observations = new FrontEndTraversalObservations();
        var parsed = Parser.ParseObserved(Source(family, n), null, observations);
        return new(observations.StaticQueryEvaluations.Count, observations.StaticQueryEvaluationCount, observations.StaticQueryReads,
            observations.StaticQueryEvaluations.Keys.GroupBy(key => key.Kind).ToDictionary(group => group.Key, group => group.Count()),
            string.Join(", ", parsed.Diagnostics.Select(diagnostic => diagnostic.Code)));
    }

    [Theory]
    [InlineData("root-open", "")]
    [InlineData("body-open", "")]
    [InlineData("dot", "")]
    [InlineData("dotted-open", "")]
    [InlineData("member-path-open", "")]
    [InlineData("member-steps", "")]
    [InlineData("member-steps-dot", "")]
    [InlineData("shared-suffix", "")]
    [InlineData("ambiguous", "AmbiguousOpen")]
    [InlineData("cycle", "")]
    [InlineData("verdict", "")]
    [InlineData("self-dependent", "")]
    public void EveryFurtherLink_AddsTheSameStaticWork(string family, string diagnostics)
    {
        const int step = 64;
        var work = new[] { Observe(family, step), Observe(family, 2 * step), Observe(family, 3 * step) };

        Assert.All(work, observed => Assert.Equal(diagnostics, observed.Diagnostics));
        Assert.Equal(work[1].Keys - work[0].Keys, work[2].Keys - work[1].Keys);
        Assert.Equal(work[1].Evaluations - work[0].Evaluations, work[2].Evaluations - work[1].Evaluations);
        Assert.Equal(work[1].ConsumerReads - work[0].ConsumerReads, work[2].ConsumerReads - work[1].ConsumerReads);
    }

    [Fact]
    public void RootOpen_UsesTheSameEntryLimitAfterSharing()
    {
        var options = new RunOptions { SourceProcessingLimits = new() { MaxStaticStructureBytes = 1024 * 1024 } };
        Assert.Empty(Parser.Parse(Source("root-open", 16), options).Diagnostics);
        var refused = Parser.Parse(Source("root-open", 17), options);
        var diagnostic = Assert.Single(refused.Diagnostics);
        Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, diagnostic.Code);
        Assert.Contains("entry bound (1024)", diagnostic.Message, StringComparison.Ordinal);
        Assert.Null(refused.Root.CompletedStructure);
    }

    /// <summary>
    /// What a root-open link adds over a body-open link: exactly the opened-name search that its alias body starts while
    /// the owner walk of its row's name is still Unknown. That is <c>OpenedBinding</c> at the alias body, the root and the
    /// prelude, plus the root's <c>OpenMatches</c> and <c>DeferredOpenPresence</c>, in each of the three strata (15 keys).
    /// The owner walk then finds the root declaration. Whether these reads can wait is an open owner decision
    /// (<c>docs/design/root-open-lookup-owner-decision-brief-2026-11.md</c>).
    /// </summary>
    [Fact]
    public void ARootOpenLink_AddsExactlyTheOpenedNameSearch_OverABodyOpenLink()
    {
        static Dictionary<(StaticQueryKind, StaticQueryProjection, StaticCycleCheck, int), int> Keys(string family, int n)
        {
            var observations = new FrontEndTraversalObservations();
            Assert.Empty(Parser.ParseObserved(Source(family, n), null, observations).Diagnostics);
            return observations.StaticQueryEvaluations.Keys.GroupBy(key => (key.Kind, key.Projection, key.Stratum, key.Scope.Depth))
                .ToDictionary(group => group.Key, group => group.Count());
        }
        static Dictionary<(StaticQueryKind, StaticQueryProjection, StaticCycleCheck, int), int> PerLink(string family)
        {
            var (shorter, longer) = (Keys(family, 100), Keys(family, 101));
            return longer.Keys.Union(shorter.Keys)
                .ToDictionary(group => group, group => longer.GetValueOrDefault(group) - shorter.GetValueOrDefault(group));
        }

        var root = PerLink("root-open");
        var body = PerLink("body-open");
        var extra = root.Keys.Union(body.Keys)
            .Select(group => (group, count: root.GetValueOrDefault(group) - body.GetValueOrDefault(group)))
            .Where(pair => pair.count != 0).OrderBy(pair => pair.group).ToList();
        var expected = new[] { StaticCycleCheck.None, StaticCycleCheck.Lower, StaticCycleCheck.Formation }
            .SelectMany(stratum => new[]
            {
                ((StaticQueryKind.Binding, StaticQueryProjection.OpenedBinding, stratum, 0), 1), // prelude
                ((StaticQueryKind.Binding, StaticQueryProjection.OpenedBinding, stratum, 1), 1), // program
                ((StaticQueryKind.Binding, StaticQueryProjection.OpenedBinding, stratum, 2), 1), // alias body
                ((StaticQueryKind.Binding, StaticQueryProjection.OpenMatches, stratum, 1), 1),
                ((StaticQueryKind.Binding, StaticQueryProjection.DeferredOpenPresence, stratum, 1), 1),
            }).OrderBy(pair => pair.Item1).ToList();
        Assert.Equal(expected, extra);
        Assert.Equal(15, extra.Sum(pair => pair.count));
    }

    /// <summary>
    /// THE OPENED-NAME LOWER BOUND IN CYCLIC INFERENCE: why the search above cannot simply be dropped while the owner is
    /// Unknown. <c>P</c>'s classification of <c>x</c> has two consistent answers and is reported as circular. If
    /// <c>x</c> is <c>P</c>'s input, <c>S = x</c> reads that parameter and the fallback <c>x</c> of <c>N.S.x</c> can be
    /// selected. If it is not, <c>open L</c> gives <c>S</c> the member <c>x</c>, so the fallback is never selected. Either
    /// way <c>S</c>'s own <c>x</c> is bound. The opened search finds <c>L.x</c> while <c>P</c>'s ownership is still
    /// Unknown, and the resulting <c>Bound</c> fact decides that <c>S</c> has no input. Without that read <c>S</c> would
    /// be reported as circular too. The control writes <c>P</c>'s parameter explicitly, so the owner walk decides <c>S</c>'s
    /// <c>x</c> as that parameter.
    /// </summary>
    [Fact]
    public void TheOpenedNameSearch_DecidesABodyBelowACircularOwner()
    {
        static (ParseResult Parsed, Dictionary<StaticQueryKey, StaticFactKind> Answers, object S) Observe(string source)
        {
            var observations = new FrontEndTraversalObservations();
            var parsed = Parser.ParseObserved(source, null, observations);
            var p = parsed.Root.Properties.Single(property => property.Name == "P").Value;
            var n = p.Properties.Single(property => property.Name == "N").Value;
            var s = n.Properties.Single(property => property.Name == "S").Value;
            return (parsed, observations.StaticQueryAnswers, s.Declaration!);
        }
        static StaticFactKind Answer(Dictionary<StaticQueryKey, StaticFactKind> answers, object declaration, StaticQueryKind kind,
            StaticQueryProjection projection, StaticCycleCheck stratum)
            => Assert.Single(answers, pair => ReferenceEquals(pair.Key.Scope.Declaration, declaration) && pair.Key.Kind == kind
                && pair.Key.Projection == projection && pair.Key.Stratum == stratum && pair.Key.Name is null or "x").Value;

        var (circular, answers, s) = Observe(CircularOwner("P"));
        var diagnostic = Assert.Single(circular.Diagnostics);
        Assert.Equal(DiagnosticCode.SelfDependentInferredParameters, diagnostic.Code);
        Assert.Contains("for 'P' because their classification is circular (x)", diagnostic.Message, StringComparison.Ordinal);
        Assert.Single(answers, pair => pair.Key.Kind == StaticQueryKind.Inputs && pair.Value == StaticFactKind.Unknown);
        Assert.Equal(StaticFactKind.Bound, Answer(answers, s, StaticQueryKind.Binding, StaticQueryProjection.Default, StaticCycleCheck.Formation));
        Assert.Equal(StaticFactKind.No, Answer(answers, s, StaticQueryKind.IsInput, StaticQueryProjection.Default, default));
        Assert.Equal(StaticFactKind.Inputs, Answer(answers, s, StaticQueryKind.Inputs, StaticQueryProjection.Default, default));

        var (control, controlAnswers, controlS) = Observe(CircularOwner("P(x)"));
        Assert.Empty(control.Diagnostics);
        Assert.Equal(StaticFactKind.Parameter, Answer(controlAnswers, controlS, StaticQueryKind.Binding, StaticQueryProjection.Default, StaticCycleCheck.Formation));
        Assert.Equal(StaticFactKind.No, Answer(controlAnswers, controlS, StaticQueryKind.IsInput, StaticQueryProjection.Default, default));
    }

    public static TheoryData<string> OwnerWalkPrograms()
    {
        var programs = new TheoryData<string>
        {
            CircularOwner("P"),
            StaticStructureWitnessSources.Cases["A.3.2"],
            StaticStructureWitnessSources.Cases["strata0-get"],
        };
        foreach (var family in new[] { "root-open", "body-open", "dot", "cycle", "verdict", "self-dependent", "shared-suffix" })
            programs.Add(Source(family, 3));
        return programs;
    }

    /// <summary>
    /// The premise of sharing the ordinary owner walk across strata, a separate proposal in the same brief. Each
    /// <c>OwnedBinding</c> equation reads its level's stratum-free Q6 input and the same projection, in the same stratum,
    /// at its parent. Its least solution is therefore identical in all three strata, as the shared <c>OpenHeadBinding</c>
    /// already relies on. Every owner-walk key that detection reaches has the same fact in each stratum.
    /// </summary>
    [Theory]
    [MemberData(nameof(OwnerWalkPrograms))]
    public void TheOwnerWalk_HasTheSameFact_InEveryStratum(string source)
    {
        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        var observations = new FrontEndTraversalObservations();
        var operation = new StaticStructureOperation(raw, new(20_000_000, 4, 2_000_000, 80_000_000));
        ParameterDetector.DetectPrevalidated(raw, observations: observations, structuralOperation: operation);
        var owned = observations.StaticQueryEvaluations.Keys
            .Where(key => key.Kind == StaticQueryKind.Binding && key.Projection == StaticQueryProjection.OwnedBinding).ToList();
        Assert.NotEmpty(owned);
        foreach (var key in owned)
        {
            var facts = new[] { StaticCycleCheck.None, StaticCycleCheck.Lower, StaticCycleCheck.Formation }
                .Select(stratum => operation.Binding(key.Scope, key.Name!, StaticQueryProjection.OwnedBinding, stratum)).ToArray();
            Assert.All(facts, fact => Assert.True(fact.Kind == facts[0].Kind && ReferenceEquals(fact.Scope, facts[0].Scope)
                && ReferenceEquals(fact.Property, facts[0].Property), $"{key}: {string.Join(", ", facts.Select(f => f.Kind))}"));
        }
    }

    /// <summary>Per-link keys of Q1 (bindings), Q2 (open providers), Q3 (target walks), Q4 (members), Q6 and Q7 (inputs).</summary>
    [Theory]
    [InlineData("root-open", 51, 27, 0, 17, 1, 5, 1)]
    [InlineData("body-open", 36, 12, 0, 17, 1, 5, 1)]
    [InlineData("dot", 34, 12, 0, 15, 1, 5, 1)]
    public void ABareChainLink_CostsTheseKeys_ByQueryFamily(string family, int total, int bindings, int providers, int walks, int members, int input, int inputs)
    {
        const int step = 100;
        var shorter = Observe(family, step);
        var longer = Observe(family, 2 * step);

        int Added(StaticQueryKind kind) => longer.KeysByFamily.GetValueOrDefault(kind) - shorter.KeysByFamily.GetValueOrDefault(kind);
        Assert.Equal(total * step, longer.Keys - shorter.Keys);
        Assert.Equal(
            (bindings * step, providers * step, walks * step, members * step, 0, input * step, inputs * step),
            (Added(StaticQueryKind.Binding), Added(StaticQueryKind.OpenProviders), Added(StaticQueryKind.TargetWalk),
                Added(StaticQueryKind.Members), Added(StaticQueryKind.MissSelection), Added(StaticQueryKind.IsInput), Added(StaticQueryKind.Inputs)));
    }
}
