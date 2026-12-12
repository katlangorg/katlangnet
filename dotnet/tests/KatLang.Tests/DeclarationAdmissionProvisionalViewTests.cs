using System.Text;

namespace KatLang.Tests;

public sealed partial class DeclarationAdmissionTests
{
    // ----- WHAT A HOST COPIES FROM A DEFERRED BRANCH'S PROVISIONAL VIEW -----------------------------------------------
    //
    // A deferred branch's placeholder holds the branch's body as the front end elaborated it PROVISIONALLY, as if the
    // modules it loads were empty, and that view is the only form of the body a host can reach. A block the view changed
    // holds an elaboration identity, linked to the written declaration and shared with every elaboration it agrees with,
    // the later materialization included; a block it left as written keeps the written identity (owner decision of
    // 2026-12-11, review-log item 6(c), option (b): the rule every front-end pass follows, FrontEndElaborations). So an
    // unchanged copy of such a block is no second form of the materialized block: it joins and runs as the elaboration it
    // is. A copy with another written body is a second form of its own identity and is refused where a run selects the
    // branch (WrittenDeclarations.JoiningBodies).

    private static readonly BranchSite ViewedClause = new(null, "F", 0);

    /// <summary>The decided example: only the module declares <c>A</c>, so the view holds <c>Q(A)</c> and the materialization a <c>Q</c> without a parameter.</summary>
    private const string ViewedSource =
        "Holder(v) = 0\nF(0) = {\n  " + LoadingOpen + "\n  P = { 5 }\n  Q = { A + 1 }\n  P + Q\n}\nF(n) = n\nF(0), Holder(4)\n";

    private static async Task<Algorithm.User> ParsedRoot(string source, RunOptions options)
        => (await SourceProvenance.ParseValidAsync(source, options)).Root;

    /// <summary>The block that <paramref name="body"/> declares under <paramref name="path"/>; a number in the path is a branch of the family met there.</summary>
    private static Algorithm BlockAt(Algorithm body, params object[] path)
        => path.Aggregate(body, (at, step) => step is int branch
            ? Assert.IsType<Algorithm.Conditional>(at).Branches[branch].Body
            : at.Properties.Single(property => property.Name == (string)step).Value);

    private static Algorithm.User Viewed(Algorithm.User root, params object[] path)
        => Assert.IsType<Algorithm.User>(BlockAt(BranchAt(root, ViewedClause), path));

    /// <summary>A copy of <paramref name="root"/> whose <c>Holder</c> is <paramref name="holder"/>, with the rows <paramref name="rows"/> when given.</summary>
    private static Algorithm.User Holding(Algorithm.User root, Algorithm holder, params Expr[] rows) => root with
    {
        Properties = [.. root.Properties.Select(property => property.Name == "Holder" ? property with { Value = holder } : property)],
        Output = rows.Length == 0 ? root.Output : OutputBundle.From(rows),
    };

    /// <summary>The host's edit IN PLACE: replace one declaration in the algorithm's own property list.</summary>
    private static Algorithm.User HoldingInPlace(Algorithm.User root, Algorithm holder, string name = "Holder")
    {
        var properties = Assert.IsAssignableFrom<IList<Property>>(root.Properties);
        var index = properties.IndexOf(properties.Single(property => property.Name == name));
        properties[index] = properties[index] with { Value = holder };
        return root;
    }

    private static Algorithm.User WithRow(Algorithm algorithm, Expr row)
        => Assert.IsType<Algorithm.User>(algorithm) with { Output = OutputBundle.From([row]) };

    /// <summary>An algorithm that declares <paramref name="blocks"/>: a program or a branch's body for a comparison a test asks directly.</summary>
    private static Algorithm.User Declaring(params IEnumerable<Algorithm> blocks)
        => new(null, [], [], [.. blocks.Select((block, index) => new Property($"P{index}", block))], [N(0)]);

    /// <summary>A module host over <paramref name="texts"/>, by URL; it records every request.</summary>
    private sealed class TextModules(params (string Url, string Text)[] texts)
    {
        public List<string> Requests { get; } = [];

        public RunOptions Options => new()
        {
            AllowedHosts = [JoinHost],
            DownloadCode = (url, _) =>
            {
                Requests.Add(url);
                return ValueTask.FromResult(texts.Single(module => module.Url == url).Text);
            },
        };
    }

    /// <summary>
    /// AN UNCHANGED COPY OF A BLOCK THE VIEW CHANGED JOINS AND RUNS AS ITS OWN ELABORATION. The host declares the view's
    /// <c>Q(A)</c> as <c>Holder</c>, in a copy of the root and by an edit of the parsed root in place, and calls it beside
    /// the selected branch: the branch gives <c>5 + (10 + 1)</c> and the copy, whose <c>A</c> is its own parameter,
    /// <c>4 + 1</c>, on every asynchronous route, whichever run selects the branch first. A program with a branch that
    /// loads on demand runs on the asynchronous entries only, so the synchronous entries refuse it as before, fetching
    /// nothing. Replacing the placeholder with the very body that joined lets the synchronous entries evaluate both rows.
    /// </summary>
    [Fact]
    public async Task AnUnchangedCopyOfABlockTheViewChanged_JoinsAndRunsAsItsOwnElaboration()
    {
        foreach (var route in AsynchronousRoutes)
        {
            foreach (var inPlace in new[] { false, true })
            {
                var modules = new JoinModules();
                var root = await ParsedRoot(ViewedSource, modules.Options);
                var q = Viewed(root, "Q");
                Assert.Equal(["A"], q.Params);
                var program = inPlace ? HoldingInPlace(root, q with { }) : Holding(root, q with { });
                await AssertSynchronousEntriesRefuse(program, modules);
                Assert.Empty(modules.Requests);

                Assert.Equal(Expected(route, "ok S[16, 5]"), await RunJoining(route, program));
                var joined = WithBranch(program, ViewedClause, Evaluated(root, ViewedClause)!);
                foreach (var synchronous in SynchronousRoutes)
                    Assert.Equal(Expected(synchronous, "ok S[16, 5]"), (await Run(synchronous, new Expr.AlgorithmExpr(joined))).Outcome);
                Assert.Equal(1, BranchAt(root, ViewedClause).DeferredRegion!.MaterializationAttempts);
                Assert.Equal([LibraryUrl], modules.Requests);
            }
        }

        var parsed = await ParsedRoot(ViewedSource, new JoinModules().Options);
        var alone = parsed with
        {
            Properties = [parsed.Properties.Single(property => property.Name == "Holder") with { Value = Viewed(parsed, "Q") with { } }],
            Output = OutputBundle.From([Call("Holder", N(4))]),
        };
        foreach (var route in AllRoutes)
            Assert.Equal(Expected(route, "ok 5"), (await Run(route, new Expr.AlgorithmExpr(alone))).Outcome);
    }

    /// <summary>
    /// A placeholder copy retains the region even when the host rebuilds its property list. The host can also edit
    /// that list in place. Neither can remove or replace the form the front end gave Q's elaboration identity.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task RebuildingThePlaceholder_DoesNotChangeWhatTheCopyIsHeldTo(bool inPlace)
    {
        var modules = new JoinModules();
        var root = await ParsedRoot(ViewedSource, modules.Options);
        var q = Viewed(root, "Q");
        var changed = WithRow(q, N(6));
        var placeholder = Assert.IsType<Algorithm.User>(BranchAt(root, ViewedClause));
        if (inPlace)
            HoldingInPlace(placeholder, changed, "Q");
        else
            root = WithBranch(root, ViewedClause, placeholder with { Properties = [] });

        Assert.Equal("ok 1", await RunJoining(Route.Async, Holding(root, changed, Call("F", N(1)))));
        Assert.Empty(modules.Requests);
        foreach (var route in AsynchronousRoutes)
        {
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Holding(root, changed)));
            Assert.Equal(Expected(route, "ok S[16, 5]"), await RunJoining(route, Holding(root, q with { })));
        }

        Assert.Equal(1, placeholder.DeferredRegion!.MaterializationAttempts);
        Assert.Equal([LibraryUrl], modules.Requests);
    }

    /// <summary>
    /// A COPY WITH ANOTHER WRITTEN BODY IS REFUSED AT THE SELECTION, with admission's message for what it changed, in a copy
    /// of the root and in an edit in place: one identity, two bodies. The public error is <c>IllegalInEval</c>. Before a run
    /// selects the branch nothing is compared; the refusing run leaves the region materialized (a refused join is the run's,
    /// not the region's), so the parsed root then runs without another fetch; and the same body constructed anew runs.
    /// </summary>
    [Fact]
    public async Task ACopyWithAnotherWrittenBody_IsRefusedWhereTheBranchIsSelected()
    {
        var modules = new JoinModules();
        var root = await ParsedRoot(ViewedSource, modules.Options);
        var q = Viewed(root, "Q");
        var region = BranchAt(root, ViewedClause).DeferredRegion!;
        var changes = new (string Message, Algorithm.User Copy)[]
        {
            (OutputMessage, WithRow(q, N(6))),
            (ParametersMessage, q with { ParameterPatterns = [new CaptureParameterPattern("B")] }),
            (OpensMessage, q with { Opens = [R("Holder")] }),
            (DeclarationsMessage, q with { Properties = [new Property("V", new Algorithm.User(null, [], [], [], [N(1)]))] }),
        };

        foreach (var (_, copy) in changes)
            Assert.Equal("ok 1", await RunJoining(Route.Async, Holding(root, copy, Call("F", N(1)))));
        Assert.Empty(modules.Requests);
        Assert.False(region.IsMaterialized);

        foreach (var (message, copy) in changes)
        {
            foreach (var route in AsynchronousRoutes)
                Assert.Equal("illegal " + message, await RunJoining(route, Holding(root, copy, Call("F", N(0)))));
        }

        var refused = await Evaluator.RunAsync(new Expr.AlgorithmExpr(Holding(root, changes[0].Copy)));
        Assert.Equal(KatLangErrorCode.IllegalInEval, KatLangError.FromEvalError(refused.Error).Code);
        Assert.True(region.IsMaterialized);
        Assert.Equal("ok S[16, 0]", await RunJoining(Route.Async, root));
        var fresh = new Algorithm.User(null, q.ParameterPatterns, q.Opens, q.Properties, OutputBundle.From([N(6)]));
        Assert.Equal("ok S[16, 6]", await RunJoining(Route.Async, Holding(root, fresh)));

        HoldingInPlace(root, changes[0].Copy);
        foreach (var route in AsynchronousRoutes)
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, root));
        Assert.Equal(1, region.MaterializationAttempts);
        Assert.Equal([LibraryUrl], modules.Requests);
    }

    /// <summary>
    /// WHICH IDENTITY EACH BLOCK HOLDS, in a parsed program. The view gives an elaboration identity, linked to the written
    /// declaration, to every block it changed (<c>Q</c>, whose inferred parameter only the module resolves, and <c>S</c>,
    /// which lifts the parameter of the program's own <c>G</c>) and to nothing else: <c>P</c> keeps the written identity,
    /// and so does the placeholder itself, which is no occurrence of its body. The materialization is identified by the same
    /// rule: its <c>Q</c> is as written, its <c>S</c> agrees with the view's and shares that identity, and its root, which
    /// holds the changed <c>S</c>, is changed. Outside the branch nothing is identified, because nothing else is elaborated
    /// twice: the program's own <c>Lifted</c>, changed as much as <c>S</c>, keeps its written identity, and so does every
    /// declaration of the loaded module, in which each pass changes one (<c>Own</c> infers a parameter, <c>Lift</c> lifts
    /// it, <c>Deep</c> declares a member that captures). The table the program's materializations share keeps one entry per
    /// identity given.
    /// </summary>
    [Fact]
    public async Task EveryBlockTheViewChanged_HoldsAnElaborationIdentity_SharedWithAnAgreeingMaterialization()
    {
        var modules = new TextModules((LibraryUrl,
            "public A = 10\nOwn = { w + 1 }\nLift = Own + 1\npublic Deep(y) = {\n  V = y + Own(1) + Lift(1)\n  V\n}\n"));
        var root = await ParsedRoot("Holder = 0\nG(x) = x * 2\nLifted = G + 1\nF(0) = {\n  " + LoadingOpen
            + "\n  P = { 5 }\n  Q = { A + 1 }\n  S = G + 1\n  P + Q + S(A) + Deep(A)\n}\nF(n) = n\nF(0) + Lifted(1)\n", modules.Options);
        var placeholder = BranchAt(root, ViewedClause);
        var region = placeholder.DeferredRegion!;
        var raw = region.RawBody;
        var (p, q, s) = (Viewed(root, "P"), Viewed(root, "Q"), Viewed(root, "S"));
        var table = region.Loader.ModuleUnits.MaterializedElaborations!;

        Assert.Equal(["A"], q.Params);
        Assert.Equal(["x"], s.Params);
        Assert.Same(BlockAt(raw, "P").Declaration, p.Declaration);
        Assert.Same(raw.Declaration, placeholder.Declaration);
        foreach (var (name, block) in new[] { ("Q", q), ("S", s) })
        {
            Assert.True(block.Declaration!.IsElaboration, name);
            Assert.Same(BlockAt(raw, name).Declaration, block.Declaration.Written);
        }

        Assert.Equal(["x"], Assert.IsType<Algorithm.User>(BlockAt(root, "Lifted")).Params);
        Assert.False(BlockAt(root, "Lifted").Declaration!.IsElaboration);
        Assert.False(root.Declaration!.IsElaboration);
        Assert.Equal(2, table.RetainedEntries);

        Assert.Equal("ok 55", await RunJoining(Route.Async, root));
        Assert.True(region.TryGetMaterialized(out var materialized));
        Assert.Same(p.Declaration, BlockAt(materialized, "P").Declaration);
        Assert.Same(BlockAt(raw, "Q").Declaration, BlockAt(materialized, "Q").Declaration);
        Assert.Empty(Assert.IsType<Algorithm.User>(BlockAt(materialized, "Q")).ParameterPatterns);
        Assert.Same(s.Declaration, BlockAt(materialized, "S").Declaration);
        Assert.Null(WrittenDeclarations.Difference(s, BlockAt(materialized, "S")));
        Assert.True(materialized.Declaration!.IsElaboration);
        Assert.Same(raw.Declaration, materialized.Declaration.Written);

        // The module the body opens: each pass elaborated it once, whatever it changed in it.
        var module = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(materialized.Opens)).Algorithm;
        Assert.Equal(["w"], Assert.IsType<Algorithm.User>(BlockAt(module, "Own")).Params);
        Assert.Equal(["w"], Assert.IsType<Algorithm.User>(BlockAt(module, "Lift")).Params);
        Assert.NotEqual(PropertyExposure.Exported, BlockAt(module, "Deep").Properties.Single().Exposure);
        foreach (var block in new[] { module, BlockAt(module, "A"), BlockAt(module, "Own"), BlockAt(module, "Lift"),
                     BlockAt(module, "Deep"), BlockAt(module, "Deep", "V") })
            Assert.False(block.Declaration!.IsElaboration);
        // The materialized root is the one further entry: its S is the view's.
        Assert.Equal(3, table.RetainedEntries);

        // The materialization itself already compares S with a host copy. No second comparison with the view is due.
        var traversal = new FrontEndTraversalObservations();
        Assert.Equal("ok 55", await RunJoining(Route.ForcedTwin, Holding(root, s with { }), traversal));
        Assert.Equal(1, traversal.JoiningBodyOccurrenceComparisons);
    }

    /// <summary>
    /// A COPY OF A BLOCK THE VIEW LEFT AS WRITTEN AND THE MATERIALIZATION CHANGED. The view classifies no declaration, so it
    /// leaves <c>B</c> as written; the materialized <c>B</c> declares a <c>V</c> that captures the binder <c>n</c>, and is
    /// changed. The copy holds the written identity, which the joined body no longer does: it is held to the block as the
    /// branch writes it. An unchanged copy runs; one with another row, or whose member's row differs, is refused.
    /// </summary>
    [Fact]
    public async Task ACopyOfABlockTheMaterializationChanged_IsHeldToTheBlockAsWritten()
    {
        const string source = "Holder = 0\nF(0) = 0\nF(n) = {\n  " + LoadingOpen
            + "\n  C = n\n  B = {\n    V = C + 1\n    V * 2\n  }\n  B + A\n}\nF(2)\n";
        BranchSite clause = new(null, "F", 1);
        foreach (var route in AsynchronousRoutes)
        {
            var root = await ParsedRoot(source, new JoinModules().Options);
            var b = Assert.IsType<Algorithm.User>(BlockAt(BranchAt(root, clause), "B"));
            Assert.False(b.Declaration!.IsElaboration);

            Assert.Equal(Expected(route, "ok 16"), await RunJoining(route, Holding(root, b with { })));
            var materialized = BlockAt(Evaluated(root, clause)!, "B");
            Assert.True(materialized.Declaration!.IsElaboration);
            Assert.Same(b.Declaration, materialized.Declaration.Written);

            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Holding(root, WithRow(b, N(6)))));
            var member = WithRow(BlockAt(b, "V"), N(6));
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Holding(root,
                b with { Properties = [b.Properties.Single().WithValue(member)] })));
            Assert.Equal(Expected(route, "ok 0"), await RunJoining(route, Holding(root, WithRow(b, N(6)), Call("F", N(0)))));
        }
    }

    /// <summary>
    /// THE BLOCK AS WRITTEN IS READ FROM THE SELECTED BRANCH ALONE. A run whose program holds the written identity of a
    /// block the materialization changed walks the branch's raw body for it, but enters no written body of a branch that
    /// body defers again: however much an inner branch no run selected writes, the run walks the same nodes.
    /// </summary>
    [Fact]
    public async Task TheBlockAsWritten_IsReadWithoutTheBranchesTheBodyDefersAgain()
    {
        static async Task<long> Walked(int inner)
        {
            var source = new StringBuilder("Holder = 0\nF(0) = 0\nF(n) = {\n  " + LoadingOpen
                + "\n  C = n\n  B = {\n    V = C + 1\n    V * 2\n  }\n  K(0) = {\n    open '" + OtherUrl + "'\n");
            for (var block = 1; block <= inner; block++)
                source.Append($"    Z{block} = {{ B + {block} }}\n");
            source.Append("    Z1\n  }\n  K(n) = n\n  B + A + K(1)\n}\nF(2)\n");
            var root = await ParsedRoot(source.ToString(), new JoinModules().Options);
            var b = BlockAt(BranchAt(root, new BranchSite(null, "F", 1)), "B");
            var traversal = new FrontEndTraversalObservations();
            Assert.Equal("ok 17", await RunJoining(Route.ForcedTwin, Holding(root, b with { }), traversal));
            // The copy of B with the block as written, and its member V, which the materialization left as written, with the body's.
            Assert.Equal(2, traversal.JoiningBodyOccurrenceComparisons);
            return traversal.JoiningBodyNodes;
        }

        Assert.Equal(await Walked(1), await Walked(40));
    }

    /// <summary>
    /// ONLY A COPY THE PROGRAM HOLDS IS HELD TO THE BLOCK AS WRITTEN. A body that joined before holds the written declaration
    /// as the loader made it, its directive resolved, which is no host's change: a later body that holds an elaboration of
    /// the block joins beside it. The same form in the program is a copy, and the body that holds the elaboration is refused.
    /// </summary>
    [Fact]
    public void TheBlockAsWritten_IsWhatTheProgramsCopyIsHeldTo_AndNoJoinedBody()
    {
        var written = new Algorithm.User(null, [], [new Expr.StringLiteral(LibraryUrl)], [], [N(1)]);
        var loaded = written with { Opens = [R("M")] };
        var elaborated = WithRow(loaded, N(2)).WithElaborationIdentity(written.Declaration!.NewElaboration());

        var bodies = WrittenDeclarations.JoiningBodies.Of(Declaring(), work: null);
        Assert.Null(bodies.Join(Declaring(loaded), Declaring(written)));
        Assert.Null(bodies.Join(Declaring(elaborated), Declaring(written)));

        var conflict = WrittenDeclarations.JoiningBodies.Of(Declaring(loaded), work: null).Join(Declaring(elaborated), Declaring(written));
        Assert.NotNull(conflict);
        Assert.Equal(DeclarationField.Opens, conflict.Field);
        Assert.Same(loaded, conflict.First);
        Assert.Same(written, conflict.Conflicting);
    }

    /// <summary>
    /// A BLOCK INSIDE A BRANCH THE BODY DEFERS AGAIN IS COMPARED WHEN A RUN SELECTS THAT BRANCH, with the block its identity
    /// names. The outer view elaborates the inner branch too, so a host copies <c>Z</c> from it. In the first program the
    /// outer module leaves <c>Z</c>'s inferred parameter as it was, and the outer materialization's own view of the inner
    /// branch holds the same elaboration; in the second the outer module declares one of the two names <c>Z</c> inferred, so
    /// that view holds another elaboration and the copy's is held by the outer view alone. Both ways an unchanged copy
    /// runs, and one with another row is refused where the inner branch is selected and admitted where it is not. A copy
    /// taken from the outer materialization's view is judged alike.
    /// </summary>
    [Theory]
    [InlineData("{ B + 1 }", 1, "ok S[31, 5]", "ok S[11, 5]")]
    [InlineData("{ A + B }", 2, "ok S[40, 9]", "ok S[11, 9]")]
    public async Task ACopyOfABlockInsideANestedBranch_IsComparedWhenThatBranchIsSelected(
        string block, int parameters, string selected, string unselected)
    {
        Expr[] arguments = [N(4), N(5)];
        var called = Call("Holder", arguments[..parameters]);
        var source = "Holder = 0\nF(0) = {\n  " + LoadingOpen + "\n  K(0) = {\n    open '" + OtherUrl + "'\n    Z = " + block
            + "\n    Z\n  }\n  K(n) = n\n  A + K(0)\n}\nF(n) = n\nF(0)\n";
        foreach (var (text, outcome, refused) in new[]
                 {
                     (source, selected, true),
                     (source.Replace("A + K(0)", "A + K(1)", StringComparison.Ordinal), unselected, false),
                 })
        {
            foreach (var route in AsynchronousRoutes)
            {
                var root = await ParsedRoot(text, new JoinModules().Options);
                var z = Viewed(root, "K", 0, "Z");
                Assert.Equal(parameters, z.Params.Count);
                Assert.True(z.Declaration!.IsElaboration);
                Assert.Equal(Expected(route, outcome), await RunJoining(route, Holding(root, z with { }, Call("F", N(0)), called)));

                // The outer materialization's own view of the inner branch: the same elaboration exactly when it agrees.
                var inner = Assert.IsType<Algorithm.User>(BlockAt(Evaluated(root, ViewedClause)!, "K", 0, "Z"));
                Assert.Equal(["B"], inner.Params);
                Assert.Equal(parameters == 1, ReferenceEquals(z.Declaration, inner.Declaration));
                Assert.Same(z.Declaration.Written, inner.Declaration!.Written);

                foreach (var copy in new[] { z, inner })
                {
                    var changed = Holding(root, WithRow(copy, N(6)), Call("F", N(0)));
                    Assert.Equal(refused ? "illegal " + OutputMessage : Expected(route, "ok " + outcome[5..7]), await RunJoining(route, changed));
                }
            }
        }
    }

    /// <summary>
    /// A LOADED MODULE'S OWN DEFERRED BRANCH HAS A VIEW LIKE THE PROGRAM'S: the eagerly loaded module declares <c>F</c>, whose
    /// clause loads another module on demand, and the host copies <c>Q</c> from the placeholder the module holds. The
    /// module's other declarations keep their written identities, for each pass elaborates the module once.
    /// </summary>
    [Fact]
    public async Task ACopyFromAModulesDeferredBranch_IsJudgedAlike()
    {
        const string familyUrl = "https://" + JoinHost + "/family.kat";
        const string source = "open '" + familyUrl + "'\nHolder(v) = 0\nG(0), Holder(4)\n";
        foreach (var route in AsynchronousRoutes)
        {
            var modules = new TextModules((LibraryUrl, "public A = 10\n"),
                (familyUrl, "Own = { w + 1 }\nF(0) = {\n  " + LoadingOpen + "\n  Q = { A + 1 }\n  Q\n}\nF(n) = n\npublic G(x) = F(x) + Own(1)\n"));
            var parsed = await ParsedRoot(source, modules.Options);
            var module = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(parsed.Opens)).Algorithm;
            var q = Assert.IsType<Algorithm.User>(BlockAt(module, "F", 0, "Q"));
            Assert.Equal(["A"], q.Params);
            Assert.True(q.Declaration!.IsElaboration);
            Assert.Equal(["w"], Assert.IsType<Algorithm.User>(BlockAt(module, "Own")).Params);
            Assert.False(BlockAt(module, "Own").Declaration!.IsElaboration);

            Assert.Equal(Expected(route, "ok S[13, 5]"), await RunJoining(route, Holding(parsed, q with { })));
            Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Holding(parsed, WithRow(q, N(6)))));
        }
    }

    /// <summary>
    /// WHAT THE RULE LEAVES AS IT WAS: a block the view left as written keeps the written identity, and the loader, which is
    /// no elaborating pass, resolves the <c>load</c> directive such a block writes under that identity. So the materialized
    /// <c>Q</c>, which opens the module, is another form than the view's <c>Q</c>, whose directive no pass resolved, and an
    /// unchanged copy of the view's is still refused (review log, 2026-12-12: an open question). A property that is a module
    /// is replaced by the module when the branch materializes, so nothing of it joins and any copy is admitted.
    /// </summary>
    [Fact]
    public async Task ABlockTheViewLeftAsWritten_WithADirectiveOfItsOwn_IsJudgedAsBefore()
    {
        foreach (var route in AsynchronousRoutes)
        {
            var root = await ParsedRoot("Holder = 0\nF(0) = {\n  Q = {\n    " + LoadingOpen + "\n    5\n  }\n  M = load('" + OtherUrl
                + "')\n  Q + M.B\n}\nF(n) = n\nF(0)\n", new JoinModules().Options);
            var (q, m) = (Viewed(root, "Q"), Viewed(root, "M"));
            Assert.False(q.Declaration!.IsElaboration);
            Assert.False(m.Declaration!.IsElaboration);
            Assert.Equal("illegal " + OpensMessage, await RunJoining(route, Holding(root, q with { })));
            Assert.Equal(Expected(route, "ok 25"), await RunJoining(route, Holding(root, m with { })));
            Assert.Equal(Expected(route, "ok 25"), await RunJoining(route, Holding(root, WithRow(m, N(6)))));
        }
    }

    /// <summary>
    /// A REFUSING RUN AND AN ADMITTING RUN WAIT FOR ONE MATERIALIZATION and keep their outcomes: one of a root holding an
    /// unchanged copy of the view's <c>Q(A)</c>, one of a root holding a copy with another row. Whichever arrives first, the
    /// admitting run gives its value and the other is refused, each judged against its own program, over one fetch and one
    /// materialization.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public async Task ARefusingRunAndAnAdmittingRun_OfTheViewsChangedBlock_ShareOneMaterialization(bool refusingFirst)
    {
        var requests = 0;
        var fetched = new TaskCompletionSource<string>(TaskCreationOptions.RunContinuationsAsynchronously);
        var root = await ParsedRoot(ViewedSource, new RunOptions
        {
            AllowedHosts = [JoinHost],
            DownloadCode = async (_, _) =>
            {
                Interlocked.Increment(ref requests);
                return await fetched.Task;
            },
        });
        var q = Viewed(root, "Q");
        var region = BranchAt(root, ViewedClause).DeferredRegion!;
        var (refusing, admitting) = (Holding(root, WithRow(q, N(6))), Holding(root, q with { }));

        var first = RunJoining(Route.Async, refusingFirst ? refusing : admitting);
        var second = RunJoining(Route.Async, refusingFirst ? admitting : refusing);
        Assert.False(first.IsCompleted);
        Assert.False(second.IsCompleted);
        Assert.False(region.IsMaterialized);
        Assert.Equal(1, Volatile.Read(ref requests));

        fetched.SetResult("public A = 10\n");
        var outcomes = await Task.WhenAll(first, second).WaitAsync(TimeSpan.FromSeconds(30));
        Assert.Equal(refusingFirst ? "illegal " + OutputMessage : "ok S[16, 5]", outcomes[0]);
        Assert.Equal(refusingFirst ? "ok S[16, 5]" : "illegal " + OutputMessage, outcomes[1]);
        Assert.Equal(1, region.MaterializationAttempts);
        Assert.Equal(1, Volatile.Read(ref requests));
    }

    /// <summary>
    /// A COPY IN A PROGRAM WHOSE BINDING REGIONS SHARE A WRITTEN BODY is judged alike. The host's raw tree holds one branch
    /// body in two regions that elaborate its <c>S</c> differently (<see cref="ForwardingWitness"/>), provisionally and when
    /// it materializes: four elaborations of one written declaration. The host declares a copy of either view's <c>S</c>: an
    /// unchanged one runs beside the other three, and one with another row is held to the view its identity names.
    /// </summary>
    [Fact]
    public async Task ACopyInAHostSharedProgram_IsComparedWithTheViewItsIdentityNames()
    {
        var witness = JoinWitnesses[ForwardingWitness];
        foreach (var route in AsynchronousRoutes)
        {
            foreach (var (site, other) in new[] { (witness.From, witness.To), (witness.To, witness.From) })
            {
                var root = await Elaborate("Holder = 0\n" + witness.Source, ShareBody(witness.From, witness.To), new JoinModules());
                var s = BlockAt(BranchAt(root, site), "S");
                Assert.True(s.Declaration!.IsElaboration);
                Assert.NotSame(s.Declaration, BlockAt(BranchAt(root, other), "S").Declaration);
                Assert.Same(s.Declaration.Written, BlockAt(BranchAt(root, other), "S").Declaration!.Written);
                Assert.Equal(Expected(route, witness.Outcome), await RunJoining(route, Holding(root, s with { })));
                Assert.Equal("illegal " + OutputMessage, await RunJoining(route, Holding(root, WithRow(s, N(6)))));
            }
        }
    }

    /// <summary>
    /// WHAT A TABLE OF DEFERRED BRANCHES IDENTIFIES (<see cref="FrontEndElaborations"/>, the table of a program that holds
    /// each declaration once elsewhere): a changed elaboration holds an identity of its own inside a deferred branch's body
    /// and nowhere else, and not inside a module the body loads, except in a deferred branch of that module. A
    /// materialization's table starts inside its branch and shares the identities the program's pass gave. The table of a
    /// program that can hold a declaration twice identifies everywhere.
    /// </summary>
    [Fact]
    public void ATableOfDeferredBranches_IdentifiesTheirBodies_AndNoModuleTheyLoad()
    {
        var source = new Algorithm.User(null, [], [], [], [N(1)]);
        DeclarationIdentity Identified(FrontEndElaborations table) => table.Identify(source, WithRow(source, N(2))).Declaration!;

        var program = new MaterializedElaborations(conflicting: null, deferredBranchesOnly: true);
        var pass = program.BeginProgramPass(ModuleUnitPass.Detection, CancellationToken.None);
        Assert.Same(source.Declaration, Identified(pass));
        DeclarationIdentity given;
        using (pass.EnterDeferredBranch())
        {
            given = Identified(pass);
            Assert.True(given.IsElaboration);
            Assert.Same(source.Declaration, given.Written);
            using (pass.EnterModule())
            {
                Assert.Same(source.Declaration, Identified(pass));
                using (pass.EnterDeferredBranch())
                    Assert.Same(given, Identified(pass));
                Assert.Same(source.Declaration, Identified(pass));
            }

            Assert.Same(given, Identified(pass));
        }

        Assert.Same(source.Declaration, Identified(pass));
        Assert.Equal(1, program.RetainedEntries);

        var materialization = program.BeginPass(ModuleUnitPass.Detection, CancellationToken.None);
        Assert.Same(given, Identified(materialization));
        using (materialization.EnterModule())
            Assert.Same(source.Declaration, Identified(materialization));
        Assert.Same(given, Identified(materialization));

        var everywhere = new MaterializedElaborations(conflicting: null).BeginProgramPass(ModuleUnitPass.Detection, CancellationToken.None);
        var first = Identified(everywhere);
        Assert.True(first.IsElaboration);
        using (everywhere.EnterModule())
            Assert.Same(first, Identified(everywhere));
    }

    /// <summary>
    /// A BODY THAT IS REFUSED, OR TAKEN BACK, LEAVES THE COPIES TO THE NEXT COMPARISON, like everything else it added: the
    /// run's comparison refuses the same body for the same copy again, and a body that joined and was taken back for a later
    /// reason is compared with the copy again when it joins again. A copy whose comparison stands is not compared again,
    /// however many bodies hold a block of its written declaration.
    /// </summary>
    [Fact]
    public async Task ABodyThatIsTakenBack_LeavesTheCopiesToTheNextComparison()
    {
        var root = await ParsedRoot(ViewedSource, new JoinModules().Options);
        Assert.Equal("ok S[16, 0]", await RunJoining(Route.Async, root));
        var (q, raw) = (Viewed(root, "Q"), BranchAt(root, ViewedClause).DeferredRegion!.RawBody);
        var body = Evaluated(root, ViewedClause)!;

        var refusing = WrittenDeclarations.JoiningBodies.Of(Holding(root, WithRow(q, N(6))), work: null);
        for (var attempt = 0; attempt < 2; attempt++)
        {
            var conflict = refusing.Join(body, raw);
            Assert.NotNull(conflict);
            Assert.Equal(DeclarationField.Output, conflict.Field);
            Assert.Same(q.Declaration, conflict.Conflicting.Declaration);
            Assert.Null(WrittenDeclarations.Difference(q, conflict.Conflicting));
        }

        var traversal = new FrontEndTraversalObservations();
        var admitting = WrittenDeclarations.JoiningBodies.Of(Holding(root, q with { }), work: null, traversal);
        Assert.Null(admitting.Join(body, raw));
        Assert.Equal(1, traversal.JoiningBodyOccurrenceComparisons);
        admitting.TakeBackLastJoin();
        Assert.Null(admitting.Join(body, raw));
        Assert.Equal(2, traversal.JoiningBodyOccurrenceComparisons);

        // Two regions share the written body whose S the host copied: the first to join compares the copy, the second not.
        var witness = JoinWitnesses[ForwardingWitness];
        var shared = await Elaborate("Holder = 0\n" + witness.Source, ShareBody(witness.From, witness.To), new JoinModules());
        var (without, with) = (new FrontEndTraversalObservations(), new FrontEndTraversalObservations());
        Assert.Equal(witness.Outcome, await RunJoining(Route.ForcedTwin, shared, without));
        Assert.Equal(witness.Outcome, await RunJoining(Route.ForcedTwin,
            Holding(shared, BlockAt(BranchAt(shared, witness.From), "S") with { }), with));
        Assert.Equal(without.JoiningBodyOccurrenceComparisons + 1, with.JoiningBodyOccurrenceComparisons);
    }

    /// <summary>
    /// THE WORK STAYS LINEAR, and a program without copies does none of it. A branch body of n blocks, each inferring a
    /// parameter of its own from the module's one name: the run of the parsed root compares nothing and walks the program
    /// and the joined body alone; with one unchanged copy of every block the region's records are read once and every copy is compared
    /// once, never with every block, so every further block adds the same few nodes. A copy of a block that both
    /// elaborations left as written is compared with the joined body's block alone, and no view is walked for it.
    /// </summary>
    [Fact]
    public async Task ComparingCopies_IsLinear_AndAProgramWithoutCopiesComparesNothing()
    {
        static async Task<(FrontEndTraversalObservations Plain, FrontEndTraversalObservations Copied, FrontEndTraversalObservations Written)> Walk(int blocks)
        {
            var source = new StringBuilder("F(0) = {\n  " + LoadingOpen + "\n  P = { 5 }\n");
            for (var block = 1; block <= blocks; block++)
                source.Append($"  Q{block} = {{ A + {block} }}\n");
            source.Append("  Q1 + Q").Append(blocks).Append("\n}\nF(n) = n\nF(0)\n");
            var root = await ParsedRoot(source.ToString(), new JoinModules().Options);
            var (plain, copied, written) = (new FrontEndTraversalObservations(), new FrontEndTraversalObservations(), new FrontEndTraversalObservations());
            var value = $"ok {21 + blocks}";
            Assert.Equal(value, await RunJoining(Route.ForcedTwin, root, plain));
            var copies = root with
            {
                Properties = [.. root.Properties, .. Enumerable.Range(1, blocks).Select(block
                    => new Property($"C{block}", Viewed(root, $"Q{block}") with { }))],
            };
            Assert.Equal(value, await RunJoining(Route.ForcedTwin, copies, copied));
            Assert.Equal(value, await RunJoining(Route.ForcedTwin,
                root with { Properties = [.. root.Properties, new Property("C", Viewed(root, "P") with { })] }, written));
            return (plain, copied, written);
        }

        var small = await Walk(8);
        var large = await Walk(32);
        Assert.Equal((0L, 0L), (small.Plain.JoiningBodyOccurrenceComparisons, large.Plain.JoiningBodyOccurrenceComparisons));
        Assert.Equal((8L, 32L), (small.Copied.JoiningBodyOccurrenceComparisons, large.Copied.JoiningBodyOccurrenceComparisons));
        // A block is an algorithm whose row is an operation over a name and a number. The number is one node in every
        // elaboration, so the joined body adds three nodes for a block beside its copy, the copy four and its record one.
        Assert.Equal(4 * 24, large.Plain.JoiningBodyNodes - small.Plain.JoiningBodyNodes);
        Assert.Equal((4 + 1 + 3) * 24, large.Copied.JoiningBodyNodes - small.Copied.JoiningBodyNodes);
        // The copy of P adds its algorithm: its row is the node that the joined body holds too.
        Assert.Equal((1L, 1L), (large.Written.JoiningBodyOccurrenceComparisons, large.Written.JoiningBodyNodes - large.Plain.JoiningBodyNodes));
    }

    /// <summary>
    /// THE WALKS A COPY ASKS FOR OBSERVE THE RUN'S TOKEN like the comparison's other walks, once per block of work
    /// (<see cref="AstStructuralPreflight.CancellationCheckpointEdges"/>): reading a wide region's records, when the
    /// program holds a copy of one of its blocks, and the walk of a wide raw body, when the program holds the written
    /// identity of a block that the joined body holds an elaboration of. Without the copy neither is walked, and the small
    /// program and the small body are read within one block of work.
    /// </summary>
    [Fact]
    public async Task TheWalksACopyAsksFor_ObserveTheRunsToken()
    {
        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();
        ValidationWork? Work() => WrittenDeclarations.CancellableWork(cancelled.Token);
        void AssertCancelled(Action walk)
            => Assert.Equal(cancelled.Token, Assert.ThrowsAny<OperationCanceledException>(walk).CancellationToken);

        const int Wide = AstStructuralPreflight.CancellationCheckpointEdges;
        var source = new StringBuilder("Holder = 0\nF(0) = {\n  " + LoadingOpen + "\n");
        for (var block = 1; block <= Wide; block++)
            source.Append($"  Q{block} = {{ A + {block} }}\n");
        source.Append("  Q1\n}\nF(n) = n\nF(0)\n");
        var root = await ParsedRoot(source.ToString(), new JoinModules().Options);
        WrittenDeclarations.JoiningBodies.Of(root, Work());
        AssertCancelled(() => WrittenDeclarations.JoiningBodies.Of(Holding(root, Viewed(root, "Q1") with { }), Work()));

        var written = new Algorithm.User(null, [], [], [], [N(1)]);
        var body = Declaring(WithRow(written, N(2)).WithElaborationIdentity(written.Declaration!.NewElaboration()));
        var raw = Declaring([written, .. Enumerable.Range(0, Wide).Select(value => new Algorithm.User(null, [], [], [], [N(value)]))]);
        var (without, with) = (Declaring(), Declaring(written with { }));
        Assert.Null(WrittenDeclarations.JoiningBodies.Of(without, Work()).Join(body, raw));
        Assert.Null(WrittenDeclarations.JoiningBodies.Of(with, work: null).Join(body, raw));
        AssertCancelled(() => WrittenDeclarations.JoiningBodies.Of(with, Work()).Join(body, raw));
    }
}
