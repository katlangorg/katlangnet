using System.Text;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

public sealed partial class DeclarationAdmissionTests
{
    // ----- THE BODIES THAT JOIN A PROGRAM AFTER ADMISSION ---------------------------------------------------------------
    //
    // A deferred branch (B2c) is a placeholder at admission; its body is fetched, parsed and elaborated when a run first
    // selects the branch, and joins the program then (owner decision of 2026-12-09, option 1). Its front-end run identifies
    // its elaborations as an admission run identifies the program's (FrontEndElaborations, through the program's
    // MaterializedElaborations), and the run compares the joining body with what it admitted and with every body that
    // joined before (WrittenDeclarations.JoiningBodies), with admission's messages and rank order. Source text cannot share
    // a body between binding regions: the witnesses share one written branch body through the parser's raw tree, as a host
    // building a graph from parser output can. What a host copies from a placeholder's provisional view is judged in
    // DeclarationAdmissionProvisionalViewTests.cs.

    private const string JoinHost = "m.test";
    private const string LibraryUrl = "https://" + JoinHost + "/lib.kat";
    private const string OtherUrl = "https://" + JoinHost + "/other.kat";
    private const string LoadingOpen = "open '" + LibraryUrl + "'";
    private const string InlineOpen = "open { public A = 10 }";

    /// <summary>The module host: <c>lib.kat</c> declares <c>A = 10</c>, <c>other.kat</c> <c>B = 20</c>; every request is recorded.</summary>
    private sealed class JoinModules
    {
        public List<string> Requests { get; } = [];

        public ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            Requests.Add(url);
            return ValueTask.FromResult(url switch
            {
                LibraryUrl => "public A = 10\n",
                OtherUrl => "public B = 20\n",
                _ => throw new InvalidOperationException("no module at " + url),
            });
        }

        public RunOptions Options => new() { AllowedHosts = [JoinHost], DownloadCode = Download };
    }

    /// <summary>The branch <see cref="Branch"/> of the family <see cref="Family"/>, declared by the root's block <see cref="Block"/> or, when null, by the root.</summary>
    public sealed record BranchSite(string? Block, string Family, int Branch);

    private static Algorithm.User SiteOwner(Algorithm.User root, string? block)
        => block is null ? root : Assert.IsType<Algorithm.User>(root.Properties.Single(property => property.Name == block).Value);

    private static Algorithm.Conditional SiteFamily(Algorithm.User root, BranchSite site)
        => Assert.IsType<Algorithm.Conditional>(SiteOwner(root, site.Block).Properties.Single(property => property.Name == site.Family).Value);

    private static Algorithm BranchAt(Algorithm.User root, BranchSite site) => SiteFamily(root, site).Branches[site.Branch].Body;

    private static Algorithm.User WithBranch(Algorithm.User root, BranchSite site, Algorithm body)
    {
        var family = SiteFamily(root, site);
        var branches = family.Branches.ToArray();
        branches[site.Branch] = branches[site.Branch] with { Body = body };
        var owner = SiteOwner(root, site.Block);
        var rebuilt = owner with
        {
            Properties = [.. owner.Properties.Select(property => property.Name == site.Family ? property.WithValue(family with { Branches = branches }) : property)],
        };
        return site.Block is null
            ? rebuilt
            : root with { Properties = [.. root.Properties.Select(property => property.Name == site.Block ? property.WithValue(rebuilt) : property)] };
    }

    /// <summary>The raw tree holding <paramref name="from"/>'s written body at <paramref name="to"/> too: ONE written body in two binding regions.</summary>
    private static Func<Algorithm.User, Algorithm.User> ShareBody(BranchSite from, BranchSite to)
        => raw => WithBranch(raw, to, BranchAt(raw, from));

    /// <summary>
    /// <paramref name="source"/> elaborated by the production front-end passes over its raw tree reshaped by
    /// <paramref name="shape"/> (the host's graph): the parser's raw tree, the module loader, admission with parameter
    /// detection and implicit-argument resolution, and exposure, as <see cref="Parser.ParseAsync(string, RunOptions?)"/>
    /// runs them, with the tree as written handed to admission and the elaborated root published as the program's
    /// compiled root. No public entry elaborates a host-built raw tree with loads
    /// (<c>DeferredSharedOpenTargetBlockTests</c> stages alike).
    /// </summary>
    private static async Task<Algorithm.User> Elaborate(string source, Func<Algorithm.User, Algorithm.User> shape, JoinModules modules)
    {
        var diagnostics = new DiagnosticBag();
        var input = FrontEndPipeline.ElaborationInput.Parse(source, diagnostics);
        Assert.Empty(diagnostics);
        var loader = new ModuleLoader(diagnostics, modules.Download, [JoinHost]);
        var written = shape(Assert.IsType<Algorithm.User>(input.Take()));
        input.Put(await loader.ElaborateAsync(written));
        Assert.Empty(diagnostics);
        if (loader.DeferredRegionCount > 0)
            input.WrittenRoot = written;
        var units = loader.ModuleUnits.BeginOperation();
        var rejected = FrontEndPipeline.CompleteBeforeExposure(input, diagnostics, null, units, loader.DeferredRegionCount > 0, null,
            out var deferredOperation, CancellationToken.None);
        Assert.Null(rejected);
        Assert.Empty(diagnostics);
        var root = Assert.IsType<Algorithm.User>(PropertyExposureResolver.ResolveCompilation(input.Take(), null, null, units,
            input.TakeExposureElaborations(), CancellationToken.None));
        units.Publish(deferredOperation?.Freeze());
        return root;
    }

    private static readonly Route[] SynchronousRoutes =
        [Route.Plain, Route.Flat, Route.Generic, Route.Optimized, Route.TopLevel, Route.Cancellable];

    private static readonly Route[] AsynchronousRoutes = [Route.Async, Route.FlatAsync, Route.ForcedTwin, Route.SuspendingTwin];

    /// <summary>
    /// The outcome of <paramref name="program"/> on the asynchronous <paramref name="route"/>, described as <see cref="Run"/>
    /// describes it, a refusal by its innermost error (a refusal at a branch's selection arrives inside the call's frames);
    /// <paramref name="traversal"/> observes the run's deferred-body admission on the counted twin routes.
    /// </summary>
    private static async Task<string> RunJoining(Route route, Algorithm.User program, FrontEndTraversalObservations? traversal = null)
    {
        var expr = new Expr.AlgorithmExpr(program);
        switch (route)
        {
            case Route.Async:
            {
                var result = await Evaluator.RunAsync(expr);
                return result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value) : DescribeLeaf(result.Error);
            }
            case Route.FlatAsync:
            {
                var result = await Evaluator.RunFlatAsync(expr);
                return result.IsOk ? "ok-flat" : DescribeLeaf(result.Error);
            }
            case Route.ForcedTwin or Route.SuspendingTwin:
            {
                IZeroArgPropertyResultCache cache = route is Route.SuspendingTwin
                    ? new SuspendingAsyncZeroArgPropertyResultCache()
                    : new RunScopedAsyncZeroArgPropertyResultCache();
                var (result, _) = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(expr,
                    zeroArgPropertyResultCache: cache, observations: new EvaluationObservations { DeferredAdmissionTraversal = traversal }));
                return result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : DescribeLeaf(result.Error);
            }
            default:
                throw new ArgumentOutOfRangeException(nameof(route));
        }
    }

    private static EvalError Leaf(EvalError error)
    {
        while (error is EvalError.WithContext(_, var inner))
            error = inner;
        return error;
    }

    private static string DescribeLeaf(EvalError error) => DescribeError(Leaf(error));

    /// <summary>Every synchronous entry refuses a program with deferred regions before evaluating it, fetching nothing: the documented asynchronous-only contract.</summary>
    private static async Task AssertSynchronousEntriesRefuse(Algorithm.User program, JoinModules modules)
    {
        var requests = modules.Requests.Count;
        foreach (var route in SynchronousRoutes)
        {
            var refused = await Assert.ThrowsAsync<InvalidOperationException>(() => Run(route, new Expr.AlgorithmExpr(program)));
            Assert.StartsWith("The program contains conditional branches whose module dependencies load on demand", refused.Message,
                StringComparison.Ordinal);
        }

        Assert.Equal(requests, modules.Requests.Count);
    }

    /// <summary>What a run evaluates at <paramref name="site"/>: the eager body, or the deferred branch's materialization (null before one).</summary>
    private static Algorithm? Evaluated(Algorithm.User root, BranchSite site)
    {
        var body = BranchAt(root, site);
        if (body.DeferredRegion is not { } region)
            return body;
        return region.TryGetMaterialized(out var materialized) ? materialized : null;
    }

    /// <summary>
    /// The identity structure of algorithms: every declaration identity labelled when first met, <c>W</c>n a written
    /// declaration and <c>E</c>n an elaboration followed by its written declaration's label, with each body's parameters,
    /// opens, declarations and rows. Two renderings are equal exactly when the trees agree and the same elaborations share
    /// an identity.
    /// </summary>
    private sealed class IdentityStructure
    {
        private readonly Dictionary<DeclarationIdentity, string> _labels = new(ReferenceEqualityComparer.Instance);
        private int _written;
        private int _elaborations;

        private string Label(DeclarationIdentity? identity)
        {
            if (identity is null)
                return "-";
            if (_labels.TryGetValue(identity, out var label))
                return label;
            label = identity.IsElaboration ? $"E{++_elaborations}<{Label(identity.Written)}" : $"W{++_written}";
            _labels[identity] = label;
            return label;
        }

        public string Of(Algorithm algorithm) => algorithm switch
        {
            { DeferredRegion: not null } => $"[placeholder {Label(algorithm.Declaration)}]",
            Algorithm.User user => $"{Label(user.Declaration)}({string.Join(",", user.Params)}){{"
                + (user.Opens.Count > 0 ? " opens[" + string.Join("; ", user.Opens.Select(open => OfExpr(open))) + "]" : "")
                + (user.Properties.Count > 0
                    ? " props[" + string.Join("; ", user.Properties.Select(property => property.Name + "=" + Of(property.Value))) + "]"
                    : "")
                + " rows[" + string.Join(", ", user.Output.Select(row => OfExpr(row))) + "] }",
            Algorithm.Conditional family => $"{Label(family.Declaration)}cond{{ "
                + string.Join(" | ", family.Branches.Select(branch => branch.Pattern + " -> " + Of(branch.Body))) + " }",
            Algorithm.Alias alias => $"{Label(alias.Declaration)}alias({OfExpr(alias.Target)})",
            _ => algorithm.GetType().Name,
        };

        private string OfExpr(Expr expr) => expr switch
        {
            Expr.Num number => KatLang.Rendering.ValueTextRenderer.FormatNumberInvariant(number.Value),
            Expr.Param parameter => "Param " + parameter.Name,
            Expr.Resolve resolve => "Resolve " + resolve.Name,
            Expr.Binary binary => "(" + OfExpr(binary.Left) + " " + binary.Op + " " + OfExpr(binary.Right) + ")",
            Expr.Call call => OfExpr(call.Function) + "(" + string.Join(", ", call.Args.Select(argument => OfExpr(argument))) + ")",
            Expr.DotCall dot => OfExpr(dot.Target) + "." + dot.Name
                + (dot.Args is null ? "" : "(" + string.Join(", ", dot.Args.Select(argument => OfExpr(argument))) + ")"),
            Expr.AlgorithmExpr block => Of(block.Algorithm),
            _ => expr.GetType().Name,
        };
    }

    // ── the witnesses: one written branch body in two binding regions ──

    /// <summary>
    /// A witness: <see cref="Source"/> writes a load-bearing branch body at <see cref="From"/> and at <see cref="To"/>, two
    /// binding regions, and the host's graph shares From's written body at To. <see cref="Outcome"/> is the program's
    /// result, with or without the load (the module and the inline block both declare <c>A = 10</c>).
    /// </summary>
    public sealed record JoinWitness(string Source, BranchSite From, BranchSite To, string Outcome)
    {
        /// <summary>The same program without the load: the open target written inline.</summary>
        public string Eager => Source.Replace(LoadingOpen, InlineOpen, StringComparison.Ordinal);
    }

    private const string ParameterOrPropertyWitness = "W1: x is a parameter in one region, a property in the other";
    private const string ForwardingWitness = "W2: implicit forwarding names a different parameter in each region";
    private const string AgreeingWitness = "WA: both regions elaborate the body alike";

    private const string ForwardingSource = """
        Left = {
          F(x) = x
          P(0) = { open 'https://m.test/lib.kat'
            S = F + A
            S(5) }
          P(n) = n
          P(0)
        }
        Right = {
          F(y) = y + 1
          Q(0) = { open 'https://m.test/lib.kat'
            S = F + A
            S(5) }
          Q(n) = n
          Q(0)
        }
        Left, Right
        """;

    internal static readonly Dictionary<string, JoinWitness> JoinWitnesses = new()
    {
        // The detector's difference: Binds' elaboration makes x G's parameter, Holder's reads its property x.
        [ParameterOrPropertyWitness] = new("""
            Binds = {
              G(0) = 0
              G(x) = { open 'https://m.test/lib.kat'
                x + A }
              G(2)
            }
            Holder = {
              x = 1
              H(0) = { open 'https://m.test/lib.kat'
                x + A }
              H(n) = n
              H(0)
            }
            Binds, Holder
            """, new("Binds", "G", 1), new("Holder", "H", 0), "ok S[12, 11]"),
        // The resolver's difference: S forwards x to Left's F and y to Right's F.
        [ForwardingWitness] = new(ForwardingSource, new("Left", "P", 0), new("Right", "Q", 0), "ok S[15, 16]"),
        // Both regions forward x: the two elaborations agree.
        [AgreeingWitness] = new(ForwardingSource.Replace("F(y) = y + 1", "F(x) = x * 2", StringComparison.Ordinal),
            new("Left", "P", 0), new("Right", "Q", 0), "ok S[15, 20]"),
        // One block, both families: a zero-argument member of the shared body reads the region's x.
        ["W3: a member reads the region's x, both families in one block"] = new("""
            Blk = {
              x = 1
              G(0) = 0
              G(x) = { open 'https://m.test/lib.kat'
                V = x + A
                V }
              H(0) = { open 'https://m.test/lib.kat'
                V = x + A
                V }
              H(n) = n
              G(2) + H(0) * 100
            }
            Blk
            """, new("Blk", "G", 1), new("Blk", "H", 0), "ok 1112"),
        // An alias member of the shared body names a callable that differs per region; the elaborations agree (the alias is
        // written alike), so the regions share one elaboration identity, as eagerly, and only the run reads two callables.
        ["W4: an alias member names a different callable in each region"] = new("""
            Left = {
              F(x) = x
              P(0) = { open 'https://m.test/lib.kat'
                K = F
                K(5) + A }
              P(n) = n
              P(0)
            }
            Right = {
              F(y) = y + 1
              Q(0) = { open 'https://m.test/lib.kat'
                K = F
                K(5) + A }
              Q(n) = n
              Q(0)
            }
            Left, Right
            """, new("Left", "P", 0), new("Right", "Q", 0), "ok S[15, 16]"),
    };

    public static TheoryData<string> JoinWitnessNames => new(JoinWitnesses.Keys);

    private static string IdentityStructureOf(Algorithm.User root, JoinWitness witness)
    {
        var structure = new IdentityStructure();
        var from = Evaluated(root, witness.From) ?? throw new InvalidOperationException("From is not materialized");
        var to = Evaluated(root, witness.To) ?? throw new InvalidOperationException("To is not materialized");
        return structure.Of(from) + " | " + structure.Of(to);
    }

    /// <summary>
    /// THE EAGER-VERSUS-DEFERRED EQUIVALENCE: the materialized branches are the tree eager elaboration produces for the
    /// same contexts, identities included. The same graph without the load runs alike on every entry, synchronous and
    /// asynchronous. The deferred graph is refused by every synchronous entry before anything runs (the documented
    /// asynchronous-only contract), and on every asynchronous entry, each from a fresh elaboration, it gives the same result,
    /// materializes each branch once, fetches only the selected branches' module and holds the eager tree's identity
    /// structure: the same bodies, and the same elaborations sharing an identity.
    /// </summary>
    [Theory]
    [MemberData(nameof(JoinWitnessNames))]
    public async Task AMaterializedBranch_IsTheEagerElaboration_IdentitiesIncluded(string name)
    {
        var witness = JoinWitnesses[name];
        var shared = ShareBody(witness.From, witness.To);

        var eagerModules = new JoinModules();
        var eager = await Elaborate(witness.Eager, shared, eagerModules);
        Assert.Null(BranchAt(eager, witness.From).DeferredRegion);
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, witness.Outcome), (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
        Assert.Empty(eagerModules.Requests);
        var expected = IdentityStructureOf(eager, witness);

        var refusedModules = new JoinModules();
        await AssertSynchronousEntriesRefuse(await Elaborate(witness.Source, shared, refusedModules), refusedModules);
        foreach (var route in AsynchronousRoutes)
        {
            var modules = new JoinModules();
            var deferred = await Elaborate(witness.Source, shared, modules);
            var (from, to) = (BranchAt(deferred, witness.From).DeferredRegion!, BranchAt(deferred, witness.To).DeferredRegion!);
            Assert.NotSame(from, to);
            Assert.Equal(Expected(route, witness.Outcome), await RunJoining(route, deferred));
            Assert.Equal(1, from.MaterializationAttempts);
            Assert.Equal(1, to.MaterializationAttempts);
            Assert.True(expected == IdentityStructureOf(deferred, witness), $"{route}: {IdentityStructureOf(deferred, witness)}\neager: {expected}");
            Assert.Equal([LibraryUrl], modules.Requests);
        }
    }

    /// <summary>The witness's two regions of ONE written declaration, both materialized by one run, and what the run observed.</summary>
    private static async Task<(Algorithm From, Algorithm To, DeclarationIdentity Written, FrontEndTraversalObservations Traversal)> MaterializeBoth(string name)
    {
        var witness = JoinWitnesses[name];
        var root = await Elaborate(witness.Source, ShareBody(witness.From, witness.To), new JoinModules());
        var (from, to) = (BranchAt(root, witness.From), BranchAt(root, witness.To));
        Assert.NotSame(from.DeferredRegion, to.DeferredRegion);
        var written = from.DeferredRegion!.RawBody.Declaration!;
        Assert.Same(written, to.DeferredRegion!.RawBody.Declaration);
        var traversal = new FrontEndTraversalObservations();
        Assert.Equal(witness.Outcome, await RunJoining(Route.ForcedTwin, root, traversal));
        return (Evaluated(root, witness.From)!, Evaluated(root, witness.To)!, written, traversal);
    }

    /// <summary>
    /// THE WITNESS, identified as admission identifies an elaboration (<see cref="FrontEndElaborations"/>): a
    /// materialization that changes the written body gets an elaboration identity linked to the written declaration, a
    /// second one that changes it alike shares that identity, one that changes it otherwise gets its own, and one that keeps
    /// it keeps the written declaration. Before the rule both materializations of W1 and W2 held the written declaration's
    /// ONE identity with two written bodies. Each run compares both joining bodies and admits them.
    /// </summary>
    [Fact]
    public async Task EachMaterialization_IsIdentifiedAsAdmissionIdentifiesAnElaboration()
    {
        // W1: Binds' elaboration changes the written body (x becomes G's parameter); Holder's keeps it.
        var (binds, holder, written, traversal) = await MaterializeBoth(ParameterOrPropertyWitness);
        Assert.True(binds.Declaration!.IsElaboration);
        Assert.Same(written, binds.Declaration.Written);
        Assert.Same(written, holder.Declaration);
        Assert.Equal(DeclarationField.Output, WrittenDeclarations.Difference(binds, holder));
        Assert.Equal(2, traversal.JoiningBodiesCompared);

        // W2: both elaborations change it, differently: two elaboration identities of the one written declaration.
        var (left, right, writtenS, forwarding) = await MaterializeBoth(ForwardingWitness);
        Assert.True(left.Declaration!.IsElaboration);
        Assert.True(right.Declaration!.IsElaboration);
        Assert.NotSame(left.Declaration, right.Declaration);
        Assert.Same(writtenS, left.Declaration.Written);
        Assert.Same(writtenS, right.Declaration.Written);
        Assert.Equal(2, forwarding.JoiningBodiesCompared);

        // WA, THE AGREEING MATERIALIZATION: the second shares the first's elaboration identity, and the run compares them.
        var (first, second, writtenA, agreeing) = await MaterializeBoth(AgreeingWitness);
        Assert.NotSame(first, second);
        Assert.Same(first.Declaration, second.Declaration);
        Assert.True(first.Declaration!.IsElaboration);
        Assert.Same(writtenA, first.Declaration.Written);
        Assert.Null(WrittenDeclarations.Difference(first, second));
        Assert.Equal(2, agreeing.JoiningBodiesCompared);
        Assert.InRange(agreeing.JoiningBodyOccurrenceComparisons, 1, long.MaxValue);
    }

    /// <summary>
    /// A CONFLICT BETWEEN TWO REACHED MATERIALIZATIONS. The host's raw tree holds F's written branch body and, at G, a copy
    /// of it (<c>with</c>, which keeps the declaration) with G's own row. Admission holds two placeholders, no occurrence,
    /// and admits the program; a run that reaches either branch alone runs it; a run that reaches both refuses the second
    /// body where it joins, at its selection, with admission's message, whichever joins first. The same graph without the
    /// loads holds both bodies at admission, which refuses it with the same message on every entry.
    /// </summary>
    [Fact]
    public async Task TwoReachedMaterializations_OfOneDeclaration_WithTwoWrittenBodies_AreRefusedWhereTheSecondJoins()
    {
        const string Declarations = """
            F(0) = { open 'https://m.test/lib.kat'
              A + 1 }
            F(n) = n
            G(0) = { open 'https://m.test/lib.kat'
              A + 2 }
            G(n) = n

            """;
        BranchSite f = new(null, "F", 0), g = new(null, "G", 0);
        Algorithm.User Copied(Algorithm.User raw)
            => WithBranch(raw, g, Assert.IsType<Algorithm.User>(BranchAt(raw, f)) with { Output = BranchAt(raw, g).Output });

        async Task<(string Outcome, Algorithm.User Root)> RunRows(string rows, Route route = Route.ForcedTwin)
        {
            var root = await Elaborate(Declarations + rows + "\n", Copied, new JoinModules());
            Assert.Same(BranchAt(root, f).Declaration, BranchAt(root, g).Declaration);
            return (await RunJoining(route, root), root);
        }

        Assert.Equal("ok 11", (await RunRows("F(0)")).Outcome);
        Assert.Equal("ok 12", (await RunRows("G(0)")).Outcome);
        foreach (var route in AsynchronousRoutes)
        {
            foreach (var rows in new[] { "F(0), G(0)", "G(0), F(0)" })
            {
                var (outcome, root) = await RunRows(rows, route);
                Assert.Equal("illegal " + OutputMessage, outcome);
                // Each branch was materialized once; the refused body was never evaluated (the run ended where it joined).
                Assert.Equal(1, BranchAt(root, f).DeferredRegion!.MaterializationAttempts);
                Assert.Equal(1, BranchAt(root, g).DeferredRegion!.MaterializationAttempts);
            }
        }

        // Positioned as admission positions it: an algorithm's difference names no position, so the refusal carries the
        // region's import site, which a branch the program itself writes has not (a branch inside a module has its load's).
        var positioned = await Elaborate(Declarations + "F(0), G(0)\n", Copied, new JoinModules());
        var refusal = Leaf((await Evaluator.RunAsync(new Expr.AlgorithmExpr(positioned))).Error);
        Assert.Equal(OutputMessage, Assert.IsType<EvalError.IllegalInEval>(refusal).Reason);
        Assert.Null(BranchAt(positioned, g).DeferredRegion!.ImportSite);
        Assert.Null(refusal.Span);

        var eager = await Elaborate((Declarations + "F(0)\n").Replace(LoadingOpen, InlineOpen, StringComparison.Ordinal), Copied,
            new JoinModules());
        foreach (var route in AllRoutes)
            Assert.Equal("illegal " + OutputMessage, (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
    }

    /// <summary>The raw tree holding, as the property <paramref name="property"/> of <paramref name="site"/>'s block, <paramref name="copy"/> of the written branch body at <paramref name="site"/>.</summary>
    private static Func<Algorithm.User, Algorithm.User> AtProperty(BranchSite site, string property, Func<Algorithm, Algorithm> copy) => raw =>
    {
        var block = SiteOwner(raw, site.Block);
        var body = copy(BranchAt(raw, site));
        var rebuilt = block with { Properties = [.. block.Properties.Select(member => member.Name == property ? member.WithValue(body) : member)] };
        return raw with { Properties = [.. raw.Properties.Select(member => member.Name == site.Block ? member.WithValue(rebuilt) : member)] };
    };

    /// <summary>The identity structure of what a run evaluates at <paramref name="site"/> and of the property <paramref name="property"/> of its block.</summary>
    private static string StructureWithProperty(Algorithm.User root, BranchSite site, string property)
    {
        var structure = new IdentityStructure();
        var materialized = Evaluated(root, site) ?? throw new InvalidOperationException(site.Family + " is not materialized");
        return structure.Of(materialized) + " | " + structure.Of(SiteOwner(root, site.Block).Properties.Single(member => member.Name == property).Value);
    }

    /// <summary>
    /// ONE WRITTEN BODY AT A DEFERRED BRANCH AND AT A PROPERTY THE LOADER LOADS EAGERLY. The host's raw tree holds G's
    /// load-bearing branch body as Blk's property P too: the loader defers the branch and loads P. Admission holds the
    /// placeholder and the loaded P, and reads nothing of the branch's written body. P keeps the written declaration (x is
    /// Blk's property there), G's materialization (x is G's parameter) gets an elaboration identity, and every asynchronous
    /// entry gives what the same graph without the load gives on every entry, with the same identity structure. A copy of
    /// the body with another row at P is the host's change: where the materialization joins, the run compares the branch's
    /// body as the host wrote it with the program's other written forms and refuses it, as the graph without the load is
    /// refused at admission, with the same message.
    /// </summary>
    [Fact]
    public async Task ABodyAtADeferredBranchAndAnEagerlyLoadedProperty_IsTheEagerElaboration()
    {
        const string Source = """
            Blk = {
              x = 1
              G(0) = 0
              G(x) = { open 'https://m.test/lib.kat'
                x + A }
              P = { open 'https://m.test/lib.kat'
                x + A }
              G(2) + P * 100
            }
            Blk
            """;
        var eagerSource = Source.Replace(LoadingOpen, InlineOpen, StringComparison.Ordinal);
        BranchSite g = new("Blk", "G", 1);

        var shared = AtProperty(g, "P", body => body);
        var eager = await Elaborate(eagerSource, shared, new JoinModules());
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, "ok 1112"), (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
        var expected = StructureWithProperty(eager, g, "P");
        foreach (var route in AsynchronousRoutes)
        {
            var deferred = await Elaborate(Source, shared, new JoinModules());
            Assert.NotNull(BranchAt(deferred, g).DeferredRegion);
            Assert.Equal(Expected(route, "ok 1112"), await RunJoining(route, deferred));
            var actual = StructureWithProperty(deferred, g, "P");
            Assert.True(expected == actual, route + ": " + actual + "\neager: " + expected);
        }

        var changed = AtProperty(g, "P", body => Assert.IsType<Algorithm.User>(body) with { Output = OutputBundle.From([N(7)]) });
        var refusedEagerly = await Elaborate(eagerSource, changed, new JoinModules());
        foreach (var route in AllRoutes)
            Assert.Equal("illegal " + OutputMessage, (await Run(route, new Expr.AlgorithmExpr(refusedEagerly))).Outcome);
        foreach (var route in AsynchronousRoutes)
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, await Elaborate(Source, changed, new JoinModules())));
        // Admission's rank order over the written forms: the copy's open targets (rank 4) before its rows (rank 5).
        var unopened = AtProperty(g, "P", body => Assert.IsType<Algorithm.User>(body) with { Opens = [], Output = OutputBundle.From([N(7)]) });
        Assert.Equal("illegal " + OpensMessage, await RunJoining(Route.Async, await Elaborate(Source, unopened, new JoinModules())));
    }

    /// <summary>
    /// AN EAGER ELABORATION AND A MATERIALIZATION THAT AGREE SHARE ONE IDENTITY. Blk's parameter <c>t</c> is read by the
    /// one written body at G's deferred branch and at the eagerly loaded property P: both elaborations change the written
    /// body, alike. Without the load they share one elaboration identity; with it P is identified by admission's passes
    /// and G's materialization, reached later by a run, shares P's identity: the same identity structure, and the same
    /// result on every entry.
    /// </summary>
    [Fact]
    public async Task AnEagerElaborationAndAnAgreeingMaterialization_ShareOneIdentity()
    {
        const string Source = """
            Blk(t) = {
              G(0) = 0
              G(n) = { open 'https://m.test/lib.kat'
                t + A }
              P = { open 'https://m.test/lib.kat'
                t + A }
              G(2) + P
            }
            Blk(3)
            """;
        BranchSite g = new("Blk", "G", 1);
        var shared = AtProperty(g, "P", body => body);
        static Algorithm AtP(Algorithm.User root) => SiteOwner(root, "Blk").Properties.Single(member => member.Name == "P").Value;

        var eager = await Elaborate(Source.Replace(LoadingOpen, InlineOpen, StringComparison.Ordinal), shared, new JoinModules());
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, "ok 26"), (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
        Assert.True(AtP(eager).Declaration!.IsElaboration);
        Assert.Same(AtP(eager).Declaration, Evaluated(eager, g)!.Declaration);
        var expected = StructureWithProperty(eager, g, "P");

        foreach (var route in AsynchronousRoutes)
        {
            var deferred = await Elaborate(Source, shared, new JoinModules());
            var region = BranchAt(deferred, g).DeferredRegion!;
            Assert.Equal(Expected(route, "ok 26"), await RunJoining(route, deferred));
            var materialized = Evaluated(deferred, g)!;
            Assert.True(materialized.Declaration!.IsElaboration);
            Assert.Same(region.RawBody.Declaration, materialized.Declaration.Written);
            Assert.Same(AtP(deferred).Declaration, materialized.Declaration);
            var actual = StructureWithProperty(deferred, g, "P");
            Assert.True(expected == actual, route + ": " + actual + "\neager: " + expected);
        }
    }

    /// <summary>
    /// Three blocks <c>Left</c>, <c>Middle</c> and <c>Right</c>, each with its own <c>F</c> over the parameter the head
    /// names and a family <c>P</c> whose load-bearing branch is ONE written body the host's graph shares: <c>S</c> forwards
    /// the block's parameter, so blocks with the same head elaborate the body alike.
    /// </summary>
    private static async Task<Algorithm.User> ThreeRegions(string[] heads, string rows, bool loading, JoinModules modules)
    {
        string[] names = ["Left", "Middle", "Right"];
        var source = string.Concat(names.Zip(heads, (name, head)
            => $"{name} = {{\n  F({head}) = {head}\n  P(0) = {{ {LoadingOpen}\n    S = F + A\n    S(5) }}\n  P(n) = n\n  P(0)\n}}\n")) + rows + "\n";
        BranchSite left = new("Left", "P", 0);
        return await Elaborate(loading ? source : source.Replace(LoadingOpen, InlineOpen, StringComparison.Ordinal),
            raw => WithBranch(WithBranch(raw, new("Middle", "P", 0), BranchAt(raw, left)), new("Right", "P", 0), BranchAt(raw, left)), modules);
    }

    private static Algorithm[] ThreeRegionBodies(Algorithm.User root)
        => [.. new[] { "Left", "Middle", "Right" }.Select(name => Evaluated(root, new(name, "P", 0)) ?? throw new InvalidOperationException(name + " is not materialized"))];

    private static string ThreeRegionStructure(Algorithm.User root)
    {
        var structure = new IdentityStructure();
        return string.Join(" | ", ThreeRegionBodies(root).Select(structure.Of));
    }

    /// <summary>
    /// AGREEING MATERIALIZATIONS SHARE ONE IDENTITY, WHICHEVER A RUN REACHES FIRST. Left and Middle elaborate the shared
    /// body alike and Right otherwise. Whether a run reaches Left first or Right first, Left's and Middle's
    /// materializations share one elaboration identity (their nested <c>S</c> too) and Right's has its own: the identity
    /// structure of the same graph without the loads, with the same result on every entry.
    /// </summary>
    [Fact]
    public async Task AgreeingMaterializations_ShareOneIdentity_WhicheverIsReachedFirst()
    {
        string[] heads = ["x", "x", "y"];
        foreach (var rows in new[] { "Left, Middle, Right", "Right, Middle, Left", "Middle, Right, Left" })
        {
            var eager = await ThreeRegions(heads, rows, loading: false, new JoinModules());
            foreach (var route in AllRoutes)
                Assert.Equal(Expected(route, "ok S[15, 15, 15]"), (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
            var expected = ThreeRegionStructure(eager);
            foreach (var route in AsynchronousRoutes)
            {
                var modules = new JoinModules();
                var deferred = await ThreeRegions(heads, rows, loading: true, modules);
                Assert.Equal(Expected(route, "ok S[15, 15, 15]"), await RunJoining(route, deferred));
                var bodies = ThreeRegionBodies(deferred);
                Assert.True(bodies[0].Declaration!.IsElaboration);
                Assert.Same(bodies[0].Declaration, bodies[1].Declaration);
                Assert.NotSame(bodies[0].Declaration, bodies[2].Declaration);
                var actual = ThreeRegionStructure(deferred);
                Assert.True(expected == actual, $"{rows} on {route}: {actual}\neager: {expected}");
                Assert.Equal([LibraryUrl], modules.Requests);
            }
        }
    }

    /// <summary>
    /// ONE RULE FOR EAGER AND DEFERRED ELABORATION. Left elaborates the shared body otherwise than Middle and Right, which
    /// agree, so the first changed elaboration of the body is not the one the two later ones agree with. The eager passes
    /// give Middle's and Right's elaborations one identity (their nested <c>S</c> too) and Left's another: an elaboration
    /// shares the identity of whichever earlier one it agrees with (<see cref="FrontEndElaborations"/>). The
    /// materializations of the same graph with the loads hold the same identity structure, whichever region a run reaches
    /// first, with the same results on every entry.
    /// </summary>
    [Fact]
    public async Task AgreeingElaborations_ShareOneIdentity_WhereTheFirstRegionDiffers()
    {
        string[] heads = ["y", "x", "x"];
        static Algorithm S(Algorithm body) => Assert.IsType<Algorithm.User>(body).Properties.Single(member => member.Name == "S").Value;
        static void AssertMiddleAndRightShare(Algorithm[] bodies)
        {
            Assert.True(bodies[1].Declaration!.IsElaboration);
            Assert.Same(S(bodies[1]).Declaration, S(bodies[2]).Declaration);
            Assert.Same(bodies[1].Declaration, bodies[2].Declaration);
            Assert.Null(WrittenDeclarations.Difference(bodies[1], bodies[2]));
            Assert.NotSame(S(bodies[0]).Declaration, S(bodies[1]).Declaration);
            Assert.NotSame(bodies[0].Declaration, bodies[1].Declaration);
            Assert.Same(bodies[0].Declaration!.Written, bodies[1].Declaration!.Written);
        }

        foreach (var rows in new[] { "Left, Middle, Right", "Right, Middle, Left", "Middle, Left, Right" })
        {
            var eager = await ThreeRegions(heads, rows, loading: false, new JoinModules());
            foreach (var route in AllRoutes)
                Assert.Equal(Expected(route, "ok S[15, 15, 15]"), (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
            AssertMiddleAndRightShare(ThreeRegionBodies(eager));
            var expected = ThreeRegionStructure(eager);

            foreach (var route in AsynchronousRoutes)
            {
                var deferred = await ThreeRegions(heads, rows, loading: true, new JoinModules());
                Assert.Equal(Expected(route, "ok S[15, 15, 15]"), await RunJoining(route, deferred));
                AssertMiddleAndRightShare(ThreeRegionBodies(deferred));
                var actual = ThreeRegionStructure(deferred);
                Assert.True(expected == actual, $"{rows} on {route}: {actual}\neager: {expected}");
            }
        }
    }

    /// <summary>
    /// A REFUSED HOST COPY OF A MATERIALIZED BODY. A host takes the body a run materialized for <c>F(0)</c> in a parsed
    /// program and declares a copy of it (<c>with</c>, which keeps the declaration) with another row, in a program around
    /// the same family. Admission holds the copy and F's placeholder, no occurrence of the body, and admits the program;
    /// when a run selects <c>F(0)</c> the materialized body joins and is refused there, before it is evaluated, with
    /// admission's message and rank order and its public error. The copy runs alone, and with the branch unselected the body
    /// never joins; an unchanged copy, or one constructed anew, is admitted.
    /// </summary>
    [Fact]
    public async Task AHostCopyOfAMaterializedBody_WithAnotherWrittenBody_IsRefusedWhenTheBodyJoins()
    {
        var modules = new JoinModules();
        var parsed = (await SourceProvenance.ParseValidAsync("Holder = 0\nF(0) = { " + LoadingOpen + "\n  A + 1 }\nF(n) = n\nF(0)\n",
            modules.Options)).Root;
        Assert.Equal("ok 11", await RunJoining(Route.Async, parsed));
        var region = BranchAt(parsed, new(null, "F", 0)).DeferredRegion!;
        Assert.True(region.TryGetMaterialized(out var materialized));
        var body = Assert.IsType<Algorithm.User>(materialized);

        Algorithm.User Around(Algorithm holder, Expr row) => parsed with
        {
            Properties = [.. parsed.Properties.Select(property => property.Name == "Holder" ? property.WithValue(holder) : property)],
            Output = OutputBundle.From([row]),
        };

        var copy = body with { Output = OutputBundle.From([N(2)]) };
        foreach (var route in AsynchronousRoutes)
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Around(copy, Call("F", N(0)))));
        // Admission's rank order: the copy's open targets (rank 4) before its rows (rank 5).
        Assert.Equal("illegal " + OpensMessage, await RunJoining(Route.Async, Around(copy with { Opens = [] }, Call("F", N(0)))));
        var refused = await Evaluator.RunAsync(new Expr.AlgorithmExpr(Around(copy, Call("F", N(0)))));
        var publicError = KatLangError.FromEvalError(refused.Error);
        Assert.Equal(KatLangErrorCode.IllegalInEval, publicError.Code);
        Assert.EndsWith("Illegal in eval: " + OutputMessage, publicError.Message, StringComparison.Ordinal);

        Assert.Equal("ok 1", await RunJoining(Route.Async, Around(copy, Call("F", N(1)))));
        Assert.Equal("ok 2", await RunJoining(Route.Async, Around(copy, R("Holder"))));
        Assert.Equal("ok 11", await RunJoining(Route.Async, Around(body with { }, Call("F", N(0)))));
        var fresh = new Algorithm.User(null, body.ParameterPatterns, body.Opens, body.Properties, OutputBundle.From([N(2)]));
        Assert.Equal("ok 11", await RunJoining(Route.Async, Around(fresh, Call("F", N(0)))));
        Assert.Equal(1, region.MaterializationAttempts);
    }

    /// <summary>
    /// THROUGH THE PUBLIC SURFACE ALONE (<see cref="Parser.ParseAsync"/> output, public members and <c>with</c>): a deferred
    /// branch's placeholder holds the blocks of its body as the provisional view the front end gave them, under their
    /// declaration identities, and a host can declare a copy of one elsewhere in the program. A copy with another row is
    /// refused where the materialized body joins, at the selection, with admission's message; with the branch unselected
    /// the body never joins. An unchanged copy of a block the view keeps as written (<c>P</c>), and a copy constructed
    /// anew, run. So does an unchanged copy of a block the view elaborated otherwise than the materialization does:
    /// <c>A</c>, which only the loaded module declares, is an inferred parameter of <c>Q</c> in the view, so the view's
    /// <c>Q</c> holds an elaboration identity of its own and is no second form of the materialized <c>Q</c> (owner decision
    /// of 2026-12-11, review-log item 6(c), option (b)). A copy of it with another row is refused like a copy of <c>P</c>.
    /// </summary>
    [Fact]
    public async Task AHostCopyOfABlockAPlaceholderHolds_IsComparedWhereTheBodyJoins_ThroughThePublicSurface()
    {
        var modules = new JoinModules();
        var parsed = await Parser.ParseAsync(
            "Holder = 0\nF(0) = {\n  " + LoadingOpen + "\n  P = { 5 }\n  Q = { A + 1 }\n  P + Q\n}\nF(n) = n\nF(0)\n", modules.Options);
        Assert.False(parsed.HasErrors);
        var root = parsed.Root;
        Assert.Equal("ok 16", await RunJoining(Route.Async, root));
        var family = Assert.IsType<Algorithm.Conditional>(root.Properties.Single(property => property.Name == "F").Value);
        var placeholder = Assert.IsType<Algorithm.User>(family.Branches[0].Body);
        Algorithm.User Block(string name) => Assert.IsType<Algorithm.User>(placeholder.Properties.Single(property => property.Name == name).Value);
        var (p, q) = (Block("P"), Block("Q"));
        // The view's Q infers the parameter A, which the module declares once the branch is materialized.
        Assert.Single(q.ParameterPatterns);

        Algorithm.User Around(Algorithm holder, Expr row) => root with
        {
            Properties = [.. root.Properties.Select(property => property.Name == "Holder" ? property with { Value = holder } : property)],
            Output = OutputBundle.From([row]),
        };

        var changed = p with { Output = OutputBundle.From([N(6)]) };
        foreach (var route in AsynchronousRoutes)
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Around(changed, Call("F", N(0)))));
        Assert.Equal("ok 1", await RunJoining(Route.Async, Around(changed, Call("F", N(1)))));
        Assert.Equal("ok 16", await RunJoining(Route.Async, Around(p with { }, Call("F", N(0)))));
        var fresh = new Algorithm.User(null, p.ParameterPatterns, p.Opens, p.Properties, OutputBundle.From([N(6)]));
        Assert.Equal("ok 16", await RunJoining(Route.Async, Around(fresh, Call("F", N(0)))));

        foreach (var route in AsynchronousRoutes)
        {
            Assert.Equal(Expected(route, "ok 16"), await RunJoining(route, Around(q with { }, Call("F", N(0)))));
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route,
                Around(q with { Output = OutputBundle.From([N(6)]) }, Call("F", N(0)))));
        }

        Assert.Equal("ok 1", await RunJoining(Route.Async, Around(q with { }, Call("F", N(1)))));
    }

    /// <summary>
    /// EVERY RUN COMPARES WHAT JOINS, a run of the very root a parse published included: a host can edit that root in
    /// place between runs, and the program a run admits is the root it is given, as it stands then. The parsed program
    /// holds every declaration once and no pass changed a block of its branch, so the materialization keeps the written
    /// identities and the comparison finds nothing. The host then
    /// puts a copy of the branch's block <c>P</c> with another row in the root's own property list (the public surface:
    /// <see cref="Parser.ParseAsync(string, RunOptions?)"/> output, public members and <c>with</c>): the same root, and a
    /// record copy of it, are refused where the body joins, on every asynchronous entry, with admission's message. The
    /// decision is the run's: with the edit undone the root runs again, and the branch was materialized once throughout.
    /// </summary>
    [Fact]
    public async Task EveryRunComparesWhatJoins_AnInPlaceHostEditOfAParsedRootIncluded()
    {
        var modules = new JoinModules();
        var parsed = await Parser.ParseAsync("Holder = 0\nF(0) = { " + LoadingOpen + "\n  P = { 5 }\n  P + A }\nF(n) = n\nF(0)\n",
            modules.Options);
        Assert.False(parsed.HasErrors);
        var root = parsed.Root;
        var traversal = new FrontEndTraversalObservations();
        Assert.Equal("ok 15", await RunJoining(Route.ForcedTwin, root, traversal));
        Assert.Equal(1, traversal.JoiningBodiesCompared);
        Assert.InRange(traversal.JoiningBodyNodes, 1, long.MaxValue);
        Assert.Equal(0, traversal.JoiningBodyOccurrenceComparisons);
        var placeholder = Assert.IsType<Algorithm.User>(BranchAt(root, new(null, "F", 0)));
        var region = placeholder.DeferredRegion!;
        Assert.True(region.TryGetMaterialized(out var materialized));
        Assert.Same(region.RawBody.Declaration, materialized.Declaration);

        var properties = Assert.IsAssignableFrom<IList<Property>>(root.Properties);
        var holder = properties.IndexOf(properties.Single(property => property.Name == "Holder"));
        var original = properties[holder];
        var p = Assert.IsType<Algorithm.User>(placeholder.Properties.Single(property => property.Name == "P").Value);
        properties[holder] = original with { Value = p with { Output = OutputBundle.From([N(6)]) } };
        foreach (var route in AsynchronousRoutes)
        {
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, root));
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, root with { }));
        }

        properties[holder] = original;
        foreach (var route in AsynchronousRoutes)
            Assert.Equal(Expected(route, "ok 15"), await RunJoining(route, root));
        Assert.Equal(1, region.MaterializationAttempts);
        Assert.Equal([LibraryUrl], modules.Requests);
    }

    /// <summary>
    /// A REFUSED JOIN EVALUATES NOTHING OF THE BODY, AND THE MATERIALIZATION STAYS THE REGION'S. The first run that selects
    /// <c>F(0)</c> is of a host root holding a changed copy of the branch's block <c>P</c>: the region is fetched, parsed
    /// and elaborated (that is what the run must hold to compare it), the body is refused where it joins, and no row of it
    /// is evaluated: the branch of <c>K</c> the body would select next is never fetched. The materialization is the
    /// region's, not the run's (it reads nothing of the run's root, and concurrent runs share it), so it stays for later
    /// runs: the refusing root is refused again without another fetch, and the parsed root then runs the same
    /// materialization, fetching only what its evaluation selects.
    /// </summary>
    [Fact]
    public async Task ARefusedJoin_EvaluatesNothingOfTheBody_AndLeavesTheMaterializationToLaterRuns()
    {
        var modules = new JoinModules();
        var parsed = await Parser.ParseAsync("Holder = 0\nF(0) = { " + LoadingOpen + "\n  P = { 5 }\n  K(0) = { open '" + OtherUrl
            + "'\n    B }\n  K(n) = n\n  P + A + K(0) }\nF(n) = n\nF(0)\n", modules.Options);
        Assert.False(parsed.HasErrors);
        var root = parsed.Root;
        var placeholder = Assert.IsType<Algorithm.User>(BranchAt(root, new(null, "F", 0)));
        var region = placeholder.DeferredRegion!;
        var p = Assert.IsType<Algorithm.User>(placeholder.Properties.Single(property => property.Name == "P").Value);
        var refusing = root with
        {
            Properties = [.. root.Properties.Select(property
                => property.Name == "Holder" ? property with { Value = p with { Output = OutputBundle.From([N(6)]) } } : property)],
        };
        Assert.False(region.IsMaterialized);
        Assert.Empty(modules.Requests);

        foreach (var route in AsynchronousRoutes)
        {
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, refusing));
            Assert.True(region.IsMaterialized);
            Assert.Equal(1, region.MaterializationAttempts);
            // Nothing of the refused body ran: the branch of K it selects was never fetched.
            Assert.Equal([LibraryUrl], modules.Requests);
        }

        Assert.Equal("ok 35", await RunJoining(Route.Async, root));
        Assert.Equal(1, region.MaterializationAttempts);
        Assert.Equal([LibraryUrl, OtherUrl], modules.Requests);
    }

    /// <summary>
    /// A REFUSING RUN AND AN ADMITTING RUN SHARE ONE MATERIALIZATION (owner decision of 2026-12-11: a refused join leaves
    /// the materialization to the region). Two runs select <c>F(0)</c> while its module is still being fetched: one of the
    /// parsed root, one of a host root holding a changed copy of the branch's block <c>P</c>. Both wait for the one
    /// materialization, whichever arrives first; when the fetch completes the parsed root's run gives its value and the
    /// host root's run is refused where the body joins, each judged against its own program. The module was fetched once
    /// and the region materialized once.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public async Task ARefusingRunAndAnAdmittingRun_ShareOneMaterialization(bool refusingFirst)
    {
        var requests = new List<string>();
        var fetched = new TaskCompletionSource<string>(TaskCreationOptions.RunContinuationsAsynchronously);
        var options = new RunOptions
        {
            AllowedHosts = [JoinHost],
            DownloadCode = async (url, _) =>
            {
                lock (requests)
                    requests.Add(url);
                return await fetched.Task;
            },
        };
        var parsed = await Parser.ParseAsync("Holder = 0\nF(0) = { " + LoadingOpen + "\n  P = { 5 }\n  P + A }\nF(n) = n\nF(0)\n", options);
        Assert.False(parsed.HasErrors);
        var root = parsed.Root;
        var placeholder = Assert.IsType<Algorithm.User>(BranchAt(root, new(null, "F", 0)));
        var region = placeholder.DeferredRegion!;
        var p = Assert.IsType<Algorithm.User>(placeholder.Properties.Single(property => property.Name == "P").Value);
        var refusing = root with
        {
            Properties = [.. root.Properties.Select(property
                => property.Name == "Holder" ? property with { Value = p with { Output = OutputBundle.From([N(6)]) } } : property)],
        };
        Assert.Empty(requests);

        var first = RunJoining(Route.Async, refusingFirst ? refusing : root);
        var second = RunJoining(Route.Async, refusingFirst ? root : refusing);
        // Both runs wait for the one fetch: the second found the region's materialization in flight.
        Assert.False(first.IsCompleted);
        Assert.False(second.IsCompleted);
        Assert.False(region.IsMaterialized);
        lock (requests)
            Assert.Equal([LibraryUrl], requests);

        fetched.SetResult("public A = 10\n");
        var outcomes = await Task.WhenAll(first, second).WaitAsync(TimeSpan.FromSeconds(30));
        Assert.Equal(refusingFirst ? "illegal " + OutputMessage : "ok 15", outcomes[0]);
        Assert.Equal(refusingFirst ? "ok 15" : "illegal " + OutputMessage, outcomes[1]);
        Assert.Equal(1, region.MaterializationAttempts);
        lock (requests)
            Assert.Equal([LibraryUrl], requests);
    }

    /// <summary>
    /// A JOINING BODY THAT IS A CHANGED COPY OF ITS PROGRAM'S ROOT IS REFUSED (owner decision of 2026-12-11). The smallest
    /// witness of the rule at the admission boundary: the root declares one deferred branch, and the body handed to the
    /// run's deferred-body admission is a record copy of the root (<c>with</c>, which keeps the declaration) without that
    /// declaration, so the run's program would hold the root's identity with two written declarations. The admission
    /// refuses it with the message admission gives the same two algorithms in one program, and admits the same body
    /// constructed anew. Two fixtures of the deferred-admission suites had this shape and were rebuilt
    /// (<c>DeferredBodyEvaluatorAdmissionTests.T3_SharedModulePayload_IsNotRescannedForEveryDeferredBody</c>,
    /// <c>EvaluatorRouteAndAdmissionCancellationTests.ACancelledAdmission_IsAbandoned_AndNeverReusesItsPartialState</c>).
    /// </summary>
    [Fact]
    public async Task AJoiningBodyThatIsAChangedCopyOfItsProgramsRoot_IsRefused_AndOneConstructedAnewIsAdmitted()
    {
        var raw = new Algorithm.User(null, [], [], [], [N(1)]);
        var loader = new ModuleLoader(new DiagnosticBag(), (_, _) => throw new InvalidOperationException("nothing is fetched"));
        var region = new DeferredModuleRegion(loader, raw, ModuleLoader.LoadContext.PropertyDef, 0, 0, null, []);
        var root = new Expr.AlgorithmExpr(raw with { Properties = [new Property("F", raw with { DeferredRegion = region })] });
        Assert.Null(AstStructuralPreflight.Check(root, EvaluationLimits.MaxSupportedAstDepth, AstConsumerProfile.EvaluatorIterativeSpreadChains));

        var refused = new Evaluation.DeferredBodyAdmission(root, EvaluationLimits.MaxSupportedAstDepth).Admit(region, raw);
        Assert.Equal(DeclarationsMessage, Assert.IsType<EvalError.IllegalInEval>(refused).Reason);
        Assert.Null(new Evaluation.DeferredBodyAdmission(root, EvaluationLimits.MaxSupportedAstDepth)
            .Admit(region, new Algorithm.User(null, [], [], [], [N(1)])));

        // The same two algorithms in one program: admission refuses it with that message on every entry.
        var member = new Algorithm.User(null, [], [], [], [N(2)]);
        var together = new Algorithm.User(null, [], [],
            [new Property("Whole", raw with { Properties = [new Property("F", member)] }), new Property("Copy", raw)], [N(0)]);
        foreach (var route in AllRoutes)
            Assert.Equal("illegal " + DeclarationsMessage, (await Run(route, new Expr.AlgorithmExpr(together))).Outcome);
    }

    /// <summary>A list that counts the reads the one-declaration comparison (<see cref="WrittenDeclarations"/>) makes of it.</summary>
    private sealed class ComparisonWatched<T>(IReadOnlyList<T> items) : IReadOnlyList<T>
    {
        public int Reads { get; private set; }

        private void Read()
        {
            if (Environment.StackTrace.Contains("KatLang.WrittenDeclarations.", StringComparison.Ordinal))
                Reads++;
        }

        public int Count
        {
            get
            {
                Read();
                return items.Count;
            }
        }

        public T this[int index]
        {
            get
            {
                Read();
                return items[index];
            }
        }

        public IEnumerator<T> GetEnumerator()
        {
            Read();
            return items.GetEnumerator();
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>
    /// AN UNSELECTED BRANCH STAYS UNMATERIALIZED: never fetched, parsed, elaborated or compared. W1's graph reaching Binds
    /// only leaves Holder's region of the shared body unmaterialized and compares one body; a branch loading another module
    /// that no run selects is never requested, and a branch selected twice is materialized and compared once.
    /// <para>
    /// The comparison reads no written body of an unselected branch either. The host's raw tree holds, at <c>F(0)</c> and at
    /// <c>G(0)</c>, two copies of one declaration with different rows, each with a parameter list that counts the
    /// comparison's reads. Admitting the program and running a row that selects neither reads neither list and fetches
    /// nothing; selecting <c>F(0)</c> alone runs it and never reads G's; a run that selects both reads both where the second
    /// joins and refuses it.
    /// </para>
    /// </summary>
    [Fact]
    public async Task AnUnselectedBranch_IsNeverFetchedMaterializedOrCompared()
    {
        var witness = JoinWitnesses[ParameterOrPropertyWitness];
        var root = await Elaborate(witness.Source.Replace("Binds, Holder", "Binds", StringComparison.Ordinal),
            ShareBody(witness.From, witness.To), new JoinModules());
        var traversal = new FrontEndTraversalObservations();
        Assert.Equal("ok 12", await RunJoining(Route.ForcedTwin, root, traversal));
        Assert.Equal(1, traversal.JoiningBodiesCompared);
        var unselected = BranchAt(root, witness.To).DeferredRegion!;
        Assert.Equal(0, unselected.MaterializationAttempts);
        Assert.False(unselected.IsMaterialized);

        var modules = new JoinModules();
        var family = await Elaborate("F(0) = { " + LoadingOpen + "\n  A + 1 }\nF(n) = { open '" + OtherUrl + "'\n  B + n }\nF(0) + F(0)\n",
            raw => raw, modules);
        var observed = new FrontEndTraversalObservations();
        Assert.Equal("ok 22", await RunJoining(Route.ForcedTwin, family, observed));
        Assert.Equal([LibraryUrl], modules.Requests);
        Assert.Equal(1, observed.JoiningBodiesCompared);
        Assert.Equal(1, BranchAt(family, new(null, "F", 0)).DeferredRegion!.MaterializationAttempts);
        Assert.Equal(0, BranchAt(family, new(null, "F", 1)).DeferredRegion!.MaterializationAttempts);

        const string Declarations = """
            F(0) = { open 'https://m.test/lib.kat'
              A + 1 }
            F(n) = n
            G(0) = { open 'https://m.test/lib.kat'
              A + 2 }
            G(n) = n

            """;
        BranchSite f = new(null, "F", 0), g = new(null, "G", 0);
        async Task<(string Outcome, int AtF, int AtG, Algorithm.User Root, JoinModules Modules)> RunRows(string rows)
        {
            ComparisonWatched<ParameterPattern>? atF = null, atG = null;
            var watchedModules = new JoinModules();
            var watched = await Elaborate(Declarations + rows + "\n", raw =>
            {
                var body = Assert.IsType<Algorithm.User>(BranchAt(raw, f));
                atF = new(body.ParameterPatterns);
                atG = new(body.ParameterPatterns);
                return WithBranch(WithBranch(raw, f, body with { ParameterPatterns = atF }), g,
                    body with { ParameterPatterns = atG, Output = BranchAt(raw, g).Output });
            }, watchedModules);
            Assert.Same(BranchAt(watched, f).Declaration, BranchAt(watched, g).Declaration);
            // Admission read neither written body.
            Assert.Equal((0, 0), (atF!.Reads, atG!.Reads));
            Assert.Empty(watchedModules.Requests);
            return (await RunJoining(Route.Async, watched), atF.Reads, atG.Reads, watched, watchedModules);
        }

        var neither = await RunRows("F(1) + G(1)");
        Assert.Equal("ok 2", neither.Outcome);
        Assert.Equal((0, 0), (neither.AtF, neither.AtG));
        Assert.Empty(neither.Modules.Requests);
        Assert.Equal(0, BranchAt(neither.Root, f).DeferredRegion!.MaterializationAttempts);
        Assert.Equal(0, BranchAt(neither.Root, g).DeferredRegion!.MaterializationAttempts);

        var one = await RunRows("F(0) + G(1)");
        Assert.Equal("ok 12", one.Outcome);
        Assert.Equal(0, one.AtG);
        Assert.Equal(0, BranchAt(one.Root, g).DeferredRegion!.MaterializationAttempts);

        var both = await RunRows("F(0) + G(0)");
        Assert.Equal("illegal " + OutputMessage, both.Outcome);
        Assert.InRange(both.AtF, 1, int.MaxValue);
        Assert.InRange(both.AtG, 1, int.MaxValue);
    }

    /// <summary>
    /// A BRANCH INSIDE A DEFERRED BRANCH IS COMPARED WHEN A RUN SELECTS IT, not when its enclosing branch joins. The host's
    /// raw tree holds, as the eagerly loaded <c>Holder</c>, a copy of the body of <c>K(0)</c>, a branch that <c>F(0)</c>'s
    /// body defers again, with another row. A run that selects <c>F(0)</c> and not <c>K(0)</c> joins F's body, whose
    /// comparison passes over the written body of the branch it defers again, and runs; a run that selects <c>K(0)</c>
    /// too is refused where K's body joins. The same graph without the loads is refused at admission on every entry.
    /// </summary>
    [Fact]
    public async Task ABranchADeferredBodyDefersAgain_IsComparedWhenItIsSelected()
    {
        const string Source = """
            Holder = { 0 }
            P1 = { 7 }
            P2 = { 7 }
            F(0) = { open 'https://m.test/lib.kat'
              K(0) = { open 'https://m.test/other.kat'
                B }
              K(n) = n
              A + K(1) }
            F(n) = n
            F(0)
            """;
        static Algorithm.User Shaped(Algorithm.User raw)
        {
            var outer = Assert.IsType<Algorithm.User>(BranchAt(raw, new(null, "F", 0)));
            var inner = Assert.IsType<Algorithm.Conditional>(outer.Properties.Single(member => member.Name == "K").Value);
            var copy = Assert.IsType<Algorithm.User>(inner.Branches[0].Body) with { Output = OutputBundle.From([N(9)]) };
            var p1 = raw.Properties.Single(member => member.Name == "P1").Value;
            return raw with
            {
                Properties = [.. raw.Properties.Select(member => member.Name switch
                {
                    "Holder" => member.WithValue(copy),
                    // One declaration in two algorithms, written alike: the program keeps its written forms.
                    "P2" => member.WithValue(Assert.IsType<Algorithm.User>(p1) with { }),
                    _ => member,
                })],
            };
        }

        foreach (var route in AsynchronousRoutes)
        {
            var unselected = await Elaborate(Source, Shaped, new JoinModules());
            var outer = BranchAt(unselected, new(null, "F", 0)).DeferredRegion!;
            Assert.Equal(Expected(route, "ok 11"), await RunJoining(route, unselected));
            Assert.Equal(1, outer.MaterializationAttempts);

            var selected = await Elaborate(Source.Replace("A + K(1)", "A + K(0)", StringComparison.Ordinal), Shaped, new JoinModules());
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, selected));
        }

        var eager = await Elaborate(Source.Replace(LoadingOpen, InlineOpen, StringComparison.Ordinal)
            .Replace("open '" + OtherUrl + "'", "open { public B = 20 }", StringComparison.Ordinal), Shaped, new JoinModules());
        foreach (var route in AllRoutes)
            Assert.Equal("illegal " + OutputMessage, (await Run(route, new Expr.AlgorithmExpr(eager))).Outcome);
    }

    /// <summary>
    /// <paramref name="regions"/> blocks each declaring its own <c>x</c> and a family whose load-bearing branch is ONE
    /// written body the host's graph shares, every block reached: each materialization keeps the written declaration (the
    /// regions elaborate the body alike) and joins.
    /// </summary>
    private static async Task<FrontEndTraversalObservations> JoinAlike(int regions)
    {
        var source = new StringBuilder();
        for (var block = 1; block <= regions; block++)
            source.Append($"B{block} = {{\n  x = {block}\n  H(0) = {{ {LoadingOpen}\n    x + A }}\n  H(n) = n\n  H(0)\n}}\n");
        source.Append(string.Join(" + ", Enumerable.Range(1, regions).Select(block => $"B{block}"))).Append('\n');
        BranchSite first = new("B1", "H", 0);
        var root = await Elaborate(source.ToString(), raw => Enumerable.Range(2, regions - 1)
            .Aggregate(raw, (tree, block) => WithBranch(tree, new($"B{block}", "H", 0), BranchAt(raw, first))), new JoinModules());
        var traversal = new FrontEndTraversalObservations();
        var sum = Enumerable.Range(1, regions).Sum(block => block + 10);
        Assert.Equal($"ok {sum}", await RunJoining(Route.ForcedTwin, root, traversal));
        var written = BranchAt(root, first).DeferredRegion!.RawBody.Declaration;
        for (var block = 1; block <= regions; block++)
            Assert.Same(written, Evaluated(root, new($"B{block}", "H", 0))!.Declaration);
        return traversal;
    }

    /// <summary>
    /// THE WORK IS LINEAR: the run walks the admitted program once and each joining body's own nodes once (the module view
    /// every body splices is walked once, and so is the body as the host wrote it, however many regions share it), and
    /// compares each repeated occurrence once with the first occurrence of its identity, never with every earlier body. At
    /// four times the regions the nodes walked grow at most four times (measured: 16 per region and 14 more, 142 and 526; a
    /// walk of the program per body would grow sixteen times), and the comparisons are one per materialization after the
    /// first.
    /// </summary>
    [Fact]
    public async Task TheJoiningComparison_IsLinear_InTheProgramAndTheJoinedBodies()
    {
        var small = await JoinAlike(8);
        var large = await JoinAlike(32);
        Assert.Equal(8, small.JoiningBodiesCompared);
        Assert.Equal(32, large.JoiningBodiesCompared);
        Assert.InRange(large.JoiningBodyNodes, small.JoiningBodyNodes + 1, 4 * small.JoiningBodyNodes);
        // Every materialization after the first is compared once, with the first: never with every earlier one.
        Assert.Equal(7, small.JoiningBodyOccurrenceComparisons);
        Assert.Equal(31, large.JoiningBodyOccurrenceComparisons);
    }

    /// <summary>
    /// THE COMPARISON OBSERVES THE RUN'S TOKEN as admission's scan does, once per block of comparison work
    /// (<see cref="AstStructuralPreflight.CancellationCheckpointEdges"/>): building it over a program of several blocks ends
    /// with the run's cancellation, and so does a body of several blocks that joins after the token was cancelled (the
    /// run's deferred-body admission then abandons itself, as after any cancelled walk). Under a token that is never
    /// cancelled it reports what it reports without a token.
    /// </summary>
    [Fact]
    public void TheJoiningComparison_ObservesTheRunsToken_OncePerBlockOfWork()
    {
        static Algorithm.User Wide(int members) => new(null, [], [],
            [.. Enumerable.Range(0, members).Select(member => new Property($"P{member}", new Algorithm.User(null, [], [], [], [N(member)])))],
            [N(0)]);
        var program = Wide(4 * AstStructuralPreflight.CancellationCheckpointEdges);
        var member = Assert.IsType<Algorithm.User>(program.Properties[1].Value);
        var changed = new Algorithm.User(null, [], [], [new Property("Q", member with { Output = OutputBundle.From([N(9)]) })], [N(0)]);

        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();
        var thrown = Assert.ThrowsAny<OperationCanceledException>(
            () => WrittenDeclarations.JoiningBodies.Of(program, WrittenDeclarations.CancellableWork(cancelled.Token)));
        Assert.Equal(cancelled.Token, thrown.CancellationToken);

        using var later = new CancellationTokenSource();
        var comparison = WrittenDeclarations.JoiningBodies.Of(Wide(2), WrittenDeclarations.CancellableWork(later.Token));
        later.Cancel();
        thrown = Assert.ThrowsAny<OperationCanceledException>(() => comparison.Join(program));
        Assert.Equal(later.Token, thrown.CancellationToken);

        using var never = new CancellationTokenSource();
        var expected = WrittenDeclarations.JoiningBodies.Of(program, work: null).Join(changed);
        var observed = WrittenDeclarations.JoiningBodies.Of(program, WrittenDeclarations.CancellableWork(never.Token)).Join(changed);
        Assert.NotNull(expected);
        Assert.NotNull(observed);
        Assert.Equal(DeclarationField.Output, expected.Field);
        Assert.Equal(expected.Field, observed.Field);
        Assert.Same(expected.First, observed.First);
        Assert.Same(expected.Conflicting, observed.Conflicting);
    }
}
