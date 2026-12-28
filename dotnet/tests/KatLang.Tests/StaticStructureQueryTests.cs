namespace KatLang.Tests;

public sealed class StaticStructureQueryTests
{
    [Fact]
    public void RuntimeRecipeIdentityIsTransported_WithoutPublishingAStaticNamespace()
    {
        var root = SourceProvenance.ParseSyntaxValidRoot("Mk(n)=n+1\nF(x)=x\nA=Mk(F+0).Algorithm\nB=A\n0");
        var operation = new StaticStructureOperation(root, Limits);
        var a = operation.ContextOf(operation.Root, root.Properties.Single(p => p.Name == "A").Value);
        var b = operation.ContextOf(operation.Root, root.Properties.Single(p => p.Name == "B").Value);
        var fact = operation.Read(StaticQueryKey.TargetWalk(b, StaticCycleCheck.Formation));
        Assert.Equal(StaticFactKind.Runtime, fact.Kind);
        Assert.Same(a, fact.Scope);
        Assert.Null(operation.StructureCell(b));
    }
    private static readonly StaticQueryLimits Limits = new(1_000_000, 4, 200_000, 4_000_000);
    private static (Algorithm Root, StaticStructureQueries Queries) Model(string source, StaticQueryLimits? limits = null)
    {
        var root = SourceProvenance.ParseSyntaxValidRoot(source);
        return (root, new(root, limits ?? Limits));
    }
    private static StaticScopeKey Child(StaticStructureQueries queries, StaticScopeKey parent, string name)
        => queries.BodyIn(parent, queries.BodyOf(parent).Properties.Single(p => p.Name == name).Value);
    private static string[] Inputs(StaticStructureQueries queries, StaticScopeKey scope)
        => Assert.IsType<string[]>(queries.Get(StaticQueryKey.Inputs(scope)).Data);

    [Fact]
    public void OrdinaryFreeNames_DoNotAcquireArtificialSelfDependencies()
    {
        var (_, q) = Model("P = x + y + x\n0");
        var p = Child(q, q.Root, "P");
        Assert.Equal(new[] { "x", "y" }, Inputs(q, p));
        Assert.Equal(StaticFactKind.Yes, q.Get(StaticQueryKey.IsInput(p, "x")).Kind);
        var binding = q.Get(StaticQueryKey.Binding(p, "x", StaticCycleCheck.Formation));
        Assert.Equal(StaticFactKind.Parameter, binding.Kind);
        Assert.Same(p, binding.Scope);
    }

    [Fact]
    public void ExplicitAncestorParameter_PrecedesNestedOpens()
    {
        var (_, q) = Model("Lib = { public x = 9\n0 }\nP(x) = { N = { open Lib\nx + 1 }\nN }\n0");
        var p = Child(q, q.Root, "P");
        var n = Child(q, p, "N");
        Assert.Empty(Inputs(q, n));
        var binding = q.Get(StaticQueryKey.Binding(n, "x", StaticCycleCheck.Formation));
        Assert.Equal(StaticFactKind.Parameter, binding.Kind);
        Assert.Same(p, binding.Scope);
    }

    [Fact]
    public void MembersAreWrittenIdentity_AndIncludePrivateDeclarations()
    {
        var (_, q) = Model("Lib = { V = 1\npublic W = 2\n0 }\n0");
        var lib = Child(q, q.Root, "Lib");
        var members = Assert.IsType<StaticMembers>(q.Get(StaticQueryKey.Members(lib)).Data);
        Assert.Same(q.BodyOf(lib).Properties[0], members.Declared("V"));
        Assert.Null(members.Public("V"));
        Assert.Same(q.BodyOf(lib).Properties[1], members.Public("W"));
    }

    [Fact]
    public void TransparentReferencesTransportIdentity_AndBracesKeepTheirOwnStructure()
    {
        var (_, q) = Model("Lib = { public V = 42\n0 }\nA = Lib\nC = { Lib }\n0");
        var lib = Child(q, q.Root, "Lib");
        var a = Child(q, q.Root, "A");
        var c = Child(q, q.Root, "C");
        Assert.Same(lib, q.Get(StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation)).Scope);
        Assert.Same(c, q.Get(StaticQueryKey.TargetWalk(c, StaticCycleCheck.Formation)).Scope);
    }

    [Fact]
    public void ODDTargetCyclesPassThroughCarriers_WithoutErasingTheirStructure()
    {
        var (_, q) = Model("A = B\nB = { public X = 1\nA }\n0");
        var a = Child(q, q.Root, "A");
        var b = Child(q, q.Root, "B");
        Assert.Same(a, q.Get(StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation)).Scope);
        Assert.Same(b, q.Get(StaticQueryKey.TargetWalk(b, StaticCycleCheck.Formation)).Scope);
        Assert.Equal(StaticFactKind.Refused, q.Get(StaticQueryKey.Project(StaticQueryKind.TargetWalk, a,
            StaticQueryProjection.TargetCycle, stratum: StaticCycleCheck.None)).Kind);
    }

    /// <summary>
    /// A Grace marker orders inferred names and never changes what a path denotes (PAR-06), so a marked head expands as the
    /// unmarked one, also where detection refuses the marker. Both bodies wait for a member of the body that waits for
    /// theirs: that return decides the cycle, and with it what each body transports and what a call of it invokes.
    /// </summary>
    [Theory]
    [InlineData("A")]
    [InlineData("~A")]
    [InlineData("A~")]
    [InlineData("(~A)")]
    [InlineData("~~A~")]
    public void AGraceMarkerOnAPathHead_ChangesNoFactOfAReferenceCycle(string head)
    {
        foreach (var (source, end, structure) in new[]
        {
            // The link's callable is known only at run time, and its own body is where both references end.
            ($"B = {head}.Algorithm\nA = B\n0", "B", StaticFactKind.Runtime),
            // `A` never gains the member, so it is an ordinary body and `B` a reference to it.
            ($"A = {head}.B\nB = A\n0", "A", StaticFactKind.Structure),
        })
        {
            var (_, q) = Model(source);
            var target = Child(q, q.Root, end);
            foreach (var body in new[] { Child(q, q.Root, "A"), Child(q, q.Root, "B") })
            {
                Assert.Equal(StaticFactKind.Refused, Fact(body, StaticQueryProjection.ReceiverExpansionCycle).Kind);
                Assert.Equal((structure, target), Ending(Fact(body, StaticQueryProjection.Default)));
                Assert.Equal((StaticFactKind.Structure, target), Ending(Fact(body, StaticQueryProjection.InvocationTarget)));
            }

            StaticFact Fact(StaticScopeKey body, StaticQueryProjection projection)
                => q.Get(StaticQueryKey.Project(StaticQueryKind.TargetWalk, body, projection));
        }

        static (StaticFactKind, StaticScopeKey?) Ending(StaticFact fact) => (fact.Kind, fact.Scope);
    }

    /// <summary>
    /// The marker of a body's lone row is no part of the row either. Where the name is bound the marker will be refused,
    /// and the body denotes, invokes and opens as its unmarked twin; on a name the body infers it is valid, and the row
    /// is the calculation it is without it.
    /// </summary>
    [Theory]
    [InlineData("P = { public M = 1 }\nA = ~P\n0", "root.P")]
    [InlineData("P = { public M = 1 }\nA = P~\n0", "root.P")]
    [InlineData("P = { public M = 1 }\nA = {~P}\n0", "root.A")]
    [InlineData("P = { public M = { public N = 1 } }\nA = ~P.M\n0", "root.P.M")]
    [InlineData("P(x) = x\nA = ~P\n0", "root.P")]
    [InlineData("A = ~p\n0", "root.A")]
    public void AGraceMarkerOnALoneRow_ChangesNoFactOfTheBody(string source, string denoted)
    {
        var marked = Facts(source);
        Assert.Equal(Facts(source.Replace('~', ' ')), marked);
        Assert.Equal($"Default: Structure {denoted}", marked[0]);

        static string[] Facts(string source)
        {
            var (_, q) = Model(source);
            var names = new Dictionary<StaticScopeKey, string>();
            Name(q.Root, "root");
            var a = Child(q, q.Root, "A");
            var facts = new[] { StaticQueryProjection.Default, StaticQueryProjection.InvocationTarget, StaticQueryProjection.OpenStructure }.Select(projection =>
            {
                var fact = q.Get(StaticQueryKey.Project(StaticQueryKind.TargetWalk, a, projection));
                return $"{projection}: {fact.Kind} {(fact.Scope is { } scope ? names[scope] : "-")}";
            });
            return [.. facts, $"Inputs: {string.Join(',', Inputs(q, a))}"];

            void Name(StaticScopeKey scope, string path)
            {
                names.Add(scope, path);
                foreach (var property in q.BodyOf(scope).Properties)
                    Name(Child(q, scope, property.Name), $"{path}.{property.Name}");
            }
        }
    }

    /// <summary>
    /// A second instance over the same source answers whether a marked name is bound. That is work of the same operation:
    /// one ledger counts both, its bound stops them alike, and the cost is linear in the marked rows.
    /// </summary>
    [Fact]
    public void MarkedLoneRows_AreDecidedOnTheLedgerOfTheirOperation()
    {
        static long Work(int rows, char marker, long bound = 1_000_000)
        {
            var (_, q) = Model("P(x) = x\n" + string.Concat(Enumerable.Range(0, rows).Select(row => $"A{row} = {marker}P\n")) + "0",
                Limits with { MaxEvaluations = bound });
            for (var row = 0; row < rows; row++)
                Assert.Same(Child(q, q.Root, "P"), q.Get(StaticQueryKey.TargetWalk(Child(q, q.Root, $"A{row}"), StaticCycleCheck.Formation)).Scope);
            return q.Resources.WorkCharged;
        }

        var marked = Work(100, '~');
        Assert.True(Work(100, ' ') < marked);
        Assert.InRange(Work(200, '~'), marked, 2 * marked);
        Assert.Equal(marked, Work(100, '~', marked));
        Assert.Equal(StaticQueryBoundKind.Work, Assert.Throws<StaticQueryLimitExceededException>(() => Work(100, '~', marked - 1)).Bound);
    }

    [Fact]
    public void OD_B_ParameterRootedMemberReferences_InferNoMemberNames()
    {
        var (_, q) = Model("P(b) = { A = b.C.D\nA }\n0");
        var p = Child(q, q.Root, "P");
        var a = Child(q, p, "A");
        Assert.Empty(Inputs(q, a));
        Assert.Equal(StaticFactKind.Runtime, q.Get(StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation)).Kind);
    }

    [Theory]
    [InlineData("R = y", "R", true)]
    [InlineData("R = { y }", "R", false)]
    [InlineData("R = { y }\nS = R", "S", false)]
    [InlineData("R = { public Member = y\n0 }", "R.Member", true)]
    [InlineData("R = { public Member = { y }\n0 }", "R.Member", false)]
    [InlineData("R = { public Member = y\ny }", "R.Member", true)]
    [InlineData("R = Cap(Box(0)).Algorithm", "R", true)]
    [InlineData("R = Cap(Box(0))", "R.Algorithm", false)]
    public void OD_B_UsesTheReceiversStructureRatherThanTheInvocationTarget(string bindings, string receiver, bool runtime)
    {
        var source = "Cap(meta v) = v\nBox(x) = x\nUse(y) = {\n" + bindings + "\nA = " + receiver + ".Inc\n0\n}\n0";
        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        foreach (var reverse in new[] { false, true })
        {
            var q = new StaticStructureQueries(raw, Limits);
            var a = Child(q, Child(q, q.Root, "Use"), "A");
            var target = StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation);
            if (reverse) q.Get(target);
            Assert.Equal(runtime ? Array.Empty<string>() : new[] { "Inc" }, Inputs(q, a));
            Assert.Equal(runtime ? StaticFactKind.Runtime : StaticFactKind.Structure, q.Get(target).Kind);
        }
    }

    [Fact]
    public void OD_B_IsDecidedFromPreExistingOwnership_InEveryQueryOrder()
    {
        // P's own candidate h is no pre-existing owner: without it, S is X's h, Lib, which declares no h, so P infers h
        // (and S then reads P's h). G's candidate m waits on A, so A's exemption must not wait on A's own candidacy:
        // its receiver R = y is runtime, and both A and G stay parameterless.
        var source = "Lib = { public x = 1 }\nX = { public h = Lib }\nP = {\nN = {\nopen X\npublic S = h\n0\n}\nN.S.h\n}\n"
            + "Use(y) = {\nG = {\nR = y\nA = R.m\nA.m\n}\nG\n}\n0";
        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        foreach (var reverse in new[] { false, true })
        {
            var q = new StaticStructureQueries(raw, Limits);
            var p = Child(q, q.Root, "P");
            var s = Child(q, Child(q, p, "N"), "S");
            var g = Child(q, Child(q, q.Root, "Use"), "G");
            var a = Child(q, g, "A");
            if (reverse)
            {
                q.Get(StaticQueryKey.TargetWalk(s, StaticCycleCheck.Formation));
                q.Get(StaticQueryKey.Inputs(g));
            }
            Assert.Equal(new[] { "h" }, Inputs(q, p));
            var h = q.Get(StaticQueryKey.Binding(s, "h", StaticCycleCheck.Formation));
            Assert.Equal(StaticFactKind.Parameter, h.Kind);
            Assert.Same(p, h.Scope);
            Assert.Empty(Inputs(q, a));
            Assert.Empty(Inputs(q, g));
            Assert.Equal(StaticFactKind.Runtime, q.Get(StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation)).Kind);
        }
    }

    [Fact]
    public void OpensDeduplicateTheTransportedProvider_AndPreserveAmbiguity()
    {
        var (_, q) = Model("Lib = { public V = 42\n0 }\nA = Lib\nOther = { public V = 9\n0 }\nP = { open A, Lib\nV + 0 }\nQ = { open A, Other\nV + 0 }\n0");
        var p = Child(q, q.Root, "P");
        var other = Child(q, q.Root, "Q");
        Assert.Empty(Inputs(q, p));
        var providers = Assert.IsType<StaticScopeKey[]>(q.Get(StaticQueryKey.OpenProviders(p, StaticCycleCheck.Formation)).Data);
        Assert.Single(providers);
        Assert.Same(Child(q, q.Root, "Lib"), providers[0]);
        Assert.Equal(StaticFactKind.Ambiguous, q.Get(StaticQueryKey.Binding(other, "V", StaticCycleCheck.Formation)).Kind);
        Assert.Empty(Inputs(q, other));
    }

    [Fact]
    public void RuntimeMay_IsDefiniteInformation_DistinctFromUnresolvedStaticKnowledge()
    {
        var (_, q) = Model("P(b) = b.M\n0");
        var p = Child(q, q.Root, "P");
        var edge = Assert.IsType<Expr.DotCall>(((Algorithm.User)q.BodyOf(p)).Output[0]);
        Assert.Equal(StaticFactKind.May, q.Get(StaticQueryKey.MissSelection(p, edge)).Kind);
        Assert.Empty(Inputs(q, p));
    }

    [Fact]
    public void OpenReferenceRowsNeverResolveTheirHeadsThroughAnotherOpen()
    {
        var (_, q) = Model("Lib = { public Target = { public V = 42\n0 }\n0 }\nP = { open Lib\nA = Target\nH = { open A\nV + 0 }\n0 }\n0");
        var p = Child(q, q.Root, "P");
        var a = Child(q, p, "A");
        var h = Child(q, p, "H");
        Assert.Equal(StaticFactKind.Structure, q.Get(StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation)).Kind);
        Assert.Empty(Assert.IsType<StaticScopeKey[]>(q.Get(StaticQueryKey.OpenProviders(h, StaticCycleCheck.Formation)).Data));
        Assert.Equal(new[] { "V" }, Inputs(q, h));
    }

    [Fact]
    public void InlineOpenBlocksAreRootedAtThePrelude_AndCannotCaptureTheHolder()
    {
        var (_, q) = Model("P(x) = { open { public V = x\n0 }\nV }\n0");
        var p = Child(q, q.Root, "P");
        var providers = Assert.IsType<StaticScopeKey[]>(q.Get(StaticQueryKey.OpenProviders(p, StaticCycleCheck.Formation)).Data);
        var provider = Assert.Single(providers);
        var v = Child(q, provider, "V");
        Assert.Equal(new[] { "x" }, Inputs(q, v));
        Assert.NotSame(p, q.Get(StaticQueryKey.Binding(v, "x", StaticCycleCheck.Formation)).Scope);
    }

    [Fact]
    public void GraceUsesSemanticOccurrenceOrder_AndExactSharedDagMultiplicity()
    {
        var (_, q) = Model("P = a~~ + b~\n0");
        Assert.Equal(new[] { "b", "a" }, Inputs(q, Child(q, q.Root, "P")));
        var shared = new Expr.Grace(new Expr.Resolve("a"), 1);
        var body = new Algorithm.User(null, [], [], [], [new Expr.Binary(BinaryOp.Add, shared, new Expr.Binary(BinaryOp.Add, new Expr.Resolve("b"), shared))]);
        var root = new Algorithm.User(null, [], [], [new Property("P", body)], []);
        var host = new StaticStructureQueries(root, Limits);
        Assert.Equal(new[] { "b", "a" }, Inputs(host, Child(host, host.Root, "P")));
    }

    [Fact]
    public void ScopeAndQueryDemandPermutations_PreserveBindingAndStructure()
    {
        foreach (var order in new[] { new[] { 0, 1, 2, 3 }, new[] { 3, 2, 1, 0 }, new[] { 1, 3, 0, 2 } })
        {
            var (_, q) = Model("Lib = { public V = 42\n0 }\nA = Lib\nP = A.V + x\n0");
            var a = Child(q, q.Root, "A");
            var p = Child(q, q.Root, "P");
            var keys = new[] { StaticQueryKey.Inputs(p), StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation),
                StaticQueryKey.Binding(p, "A", StaticCycleCheck.Formation), StaticQueryKey.IsInput(p, "x") };
            foreach (var index in order) q.Get(keys[index]);
            Assert.Equal(new[] { "x" }, Inputs(q, p));
            Assert.Same(Child(q, q.Root, "Lib"), q.Get(keys[1]).Scope);
        }
    }

    [Fact]
    public void HostSharedBranchBodies_DistinguishTheirPatternBindingRegions()
    {
        var (_, q) = Model("Template = { N = x\n0 }\n0");
        var body = q.BodyOf(q.Root).Properties.Single().Value;
        var xPattern = new Pattern.Bind("x");
        var yPattern = new Pattern.Bind("y");
        var xBody = q.BranchBodyIn(q.Root, body, xPattern);
        var yBody = q.BranchBodyIn(q.Root, body, yPattern);
        Assert.NotSame(xBody, yBody);
        Assert.Same(body.Declaration, xBody.Declaration);
        Assert.Same(xBody, q.BranchBodyIn(q.Root, body, xPattern));
        Assert.Empty(Inputs(q, xBody));
        Assert.Empty(Inputs(q, yBody));
        Assert.Equal(StaticFactKind.Parameter, q.Get(StaticQueryKey.Binding(xBody, "x", StaticCycleCheck.Formation)).Kind);
        Assert.Equal(StaticFactKind.Missing, q.Get(StaticQueryKey.Binding(yBody, "x", StaticCycleCheck.Formation)).Kind);
        Assert.Empty(Inputs(q, Child(q, xBody, "N")));
        Assert.Equal(new[] { "x" }, Inputs(q, Child(q, yBody, "N")));
    }

    [Fact]
    public void AlgorithmLinksThroughCallResults_RetainTheRuntimeStructureBoundary()
    {
        var (_, q) = Model("C(meta op) = op\nF(x) = x\nA = C(F(1)).Algorithm\nP = A.Q + 0\n0");
        var a = Child(q, q.Root, "A");
        var p = Child(q, q.Root, "P");
        Assert.Empty(Inputs(q, a));
        Assert.Equal(StaticFactKind.Runtime, q.Get(StaticQueryKey.TargetWalk(a, StaticCycleCheck.Formation)).Kind);
        var edge = Assert.IsType<Expr.DotCall>(((Expr.Binary)((Algorithm.User)q.BodyOf(p)).Output[0]).Left);
        Assert.Equal(StaticFactKind.May, q.Get(StaticQueryKey.MissSelection(p, edge)).Kind);
    }

    [Fact]
    public void ModuleExpansionMarksDoNotFreezeInference_AndModuleScopesAreHygienicAndShared()
    {
        var (_, q) = Model("x = 9\nHolder(a) = 0\nOther(b) = 0\n0");
        var holder = Child(q, q.Root, "Holder");
        var other = Child(q, q.Root, "Other");
        var module = ((Algorithm.User)SourceProvenance.ParseSyntaxValidRoot("x")) with { IsModuleElaborated = true };
        var first = q.BodyIn(holder, module);
        Assert.Same(first, q.BodyIn(other, module));
        Assert.Same(q.Keys.Root, first.Parent);
        Assert.Equal(new[] { "x" }, Inputs(q, first));
        var namespaceModule = ((Algorithm.User)SourceProvenance.ParseSyntaxValidRoot("count")) with { IsModuleElaborated = true };
        var scope = q.BodyIn(holder, namespaceModule);
        Assert.Same(scope, q.Get(StaticQueryKey.TargetWalk(scope, StaticCycleCheck.Formation)).Scope);
    }
}
