using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// AN EXPLICITLY EMPTY PARAMETER LIST (Q-46, owner decision 2026-11-28). A written parameter list is
/// complete and may be empty: a single <c>F() = body</c> declares an ordinary algorithm with zero
/// parameters, and <c>F = body</c> keeps the inference rules. Writing <c>()</c> closes the definition's
/// OWN inputs (PAR-04), so a name nothing defines is <see cref="DiagnosticCode.UndeclaredIdentifier"/> at
/// the definition instead of a parameter that formula lifting can carry into callers. The body still
/// reads visible properties and enclosing parameters, and a nested definition without a list keeps its
/// own inference.
///
/// <para>The declaration's parentheses do not choose the observation: <c>F</c> requests the ordinary
/// property value and <c>F()</c> invokes the algorithm freshly, whichever way a zero-argument
/// declaration was written. The whole same-name group is classified before anything else is decided
/// (PAT-01): two <c>F()</c> clauses are duplicate heads and <c>F()</c> beside a clause of another arity
/// violates the family's one arity, so no valid source family dispatches on zero arguments. A
/// host-built zero-arity family keeps its behavior, and <c>F(())</c> and <c>F([])</c> each keep ONE input
/// pattern.</para>
///
/// <para>Every expectation is hand-written from the decision. Evaluated programs run on the six
/// execution routes of <see cref="RepeatedNameConstraintTests.OnEveryRouteAsync"/>, which must agree.
/// Closedness is a C# front-end fact (<see cref="Algorithm.User.HasExplicitParameterList"/>); the Lean
/// model classifies the empty head the same way (<c>Pattern.plainClauseParameterPatterns?</c> is
/// <c>some []</c>; CoreTests <c>EmptyParameterLists</c>).</para>
/// </summary>
public class ExplicitEmptyParameterListTests
{
    private const string Closed = "BasePrice = 100\nUnitPrice() = BasePrice + 5\nPairPrice = UnitPrice + UnitPrice\n";
    private const string Misspelled = "BasePrice = 100\nUnitPrice() = BasePrce + 5\nPairPrice = UnitPrice + UnitPrice\n";
    private const string Inferring = "BasePrice = 100\nUnitPrice = BasePrce + 5\nPairPrice = UnitPrice + UnitPrice\n";

    private static async Task<string> RunAsync(string source)
        => RepeatedNameConstraintTests.Rendered(await RepeatedNameConstraintTests.OnEveryRouteAsync(source));

    private static Property PropertyOf(Algorithm.User root, string name)
        => Assert.Single(root.Properties, property => property.Name == name);

    private static Algorithm.User UserOf(Algorithm.User root, string name)
        => Assert.IsType<Algorithm.User>(PropertyOf(root, name).Value);

    private static string Describe(Diagnostic diagnostic) => $"[{diagnostic.Code}] {diagnostic.Span}";

    private static PropertyInfo InfoOf(string source, string name)
        => Assert.Single(SemanticModelBuilder.Build(SourceProvenance.ParseValid(source).Parsed).FindProperties(name));

    // ── 1. The head is admitted at the declaration boundary ─────────────────────────

    [Theory]
    [InlineData("F() = 1\nF")]
    [InlineData("F( ) = 1\nF")]
    [InlineData("F(\n) = 1\nF")]
    [InlineData("F( # no parameters\n) = 1\nF")]
    [InlineData("F() =\n    1\nF")]
    [InlineData("{\n    F() = 1\n    F + 0\n}")]
    public async Task EmptyHead_DeclaresAnOrdinaryAlgorithmWithAClosedEmptyList(string source)
    {
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal("ok 1", await RunAsync(source));

        // The declaration is the same closed, empty list in the raw syntax tree and after elaboration.
        foreach (var root in new[] { SourceProvenance.ParseSyntaxValidRoot(source), parsed.Root })
        {
            var owner = root.Properties.Count == 0
                ? Assert.IsType<Algorithm.User>(Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(root.Output)).Algorithm)
                : root;
            var declared = UserOf(owner, "F");
            Assert.True(declared.HasExplicitParameterList);
            Assert.Empty(declared.ParameterPatterns);
            Assert.Empty(declared.Parameters);
            Assert.Null(declared.OutputSpread);
            Assert.False(PropertyOf(owner, "F").IsPublic);
        }
    }

    [Fact]
    public void EmptyHead_IsTheClosedEmptyListAHostBuilds()
    {
        var hostBuilt = Assert.IsType<Algorithm.User>(Algorithm.ElaborateClauseDefinition(
            new Pattern.SequenceValue([]),
            new Algorithm.User(null, [], [], [], [new Expr.Num(1)])));
        var written = UserOf(SourceProvenance.ParseValid("F() = 1").Root, "F");

        Assert.Equal(hostBuilt.HasExplicitParameterList, written.HasExplicitParameterList);
        Assert.Equal(hostBuilt.ParameterPatterns.Count, written.ParameterPatterns.Count);
        Assert.Equal(
            CallableSignature.FromUserAlgorithm("F", hostBuilt).HasExplicitParameterList,
            CallableSignature.FromUserAlgorithm("F", written).HasExplicitParameterList);
        // A declaration without the list is the inferring one, and stays distinguishable.
        Assert.False(UserOf(SourceProvenance.ParseValid("F = 1").Root, "F").HasExplicitParameterList);
    }

    [Fact]
    public async Task EmptyHead_TakesPublicAndTheOutputSpreadingMarker()
    {
        var marked = SourceProvenance.ParseValid("Pair()* = 1, 2\nAdd(a, b) = a + b\nAdd(Pair())");
        var pair = UserOf(marked.Root, "Pair");
        Assert.True(pair.HasExplicitParameterList);
        Assert.Empty(pair.ParameterPatterns);
        // The marker is the star directly attached to the head's closing parenthesis.
        Assert.Equal(new SourceSpan(1, 7, 1, 8), Assert.IsType<OutputSpreadMarker>(pair.OutputSpread).Span);
        Assert.Equal("ok 3", await RunAsync(marked.Source));

        var library = "open Lib\nLib = {\n    public Pair()* = 1, 2\n    public Rate() = 21\n}\nAdd(a, b) = a + b\nAdd(Pair()), Rate, Rate(), Lib.Rate";
        var members = UserOf(SourceProvenance.ParseValid(library).Root, "Lib");
        Assert.True(PropertyOf(members, "Pair").IsPublic);
        Assert.True(PropertyOf(members, "Rate").IsPublic);
        Assert.True(UserOf(members, "Rate").HasExplicitParameterList);
        Assert.Equal("ok S[3, 21, 21, 21]", await RunAsync(library));
    }

    // ── 2. The acceptance examples: closed against inferred ─────────────────────────

    [Fact]
    public async Task ClosedDefinition_ReadsVisibleProperties()
    {
        Assert.Equal("ok 210", await RunAsync(Closed + "PairPrice"));
        Assert.Equal("ok S[105, 105]", await RunAsync(Closed + "UnitPrice, UnitPrice()"));

        var root = SourceProvenance.ParseValid(Closed + "PairPrice").Root;
        Assert.Empty(UserOf(root, "UnitPrice").Params);
        // The reader lifts nothing: a callable that accepts zero supplied arguments is read, never lifted.
        Assert.Empty(UserOf(root, "PairPrice").Params);
    }

    [Theory]
    [InlineData("PairPrice")]
    [InlineData("BasePrice")]
    [InlineData("1")]
    public void ClosedDefinition_ReportsAMisspelledName_EvenWhenItIsNeverUsed(string row)
    {
        var source = Misspelled + row;
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError(source));

        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        // Exactly the misspelled occurrence on line 2.
        Assert.Equal(new SourceSpan(2, 15, 2, 23), diagnostic.Span);
        Assert.Contains("'BasePrce'", diagnostic.Message, StringComparison.Ordinal);

        // The engine returns the front-end error before evaluation.
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.Equal(KatLangErrorCode.UndeclaredIdentifier, Assert.Single(failure.Errors).Code);
    }

    [Fact]
    public async Task InferringDefinition_TurnsTheMisspelling_IntoAParameterOfItsCallersToo()
    {
        // Elaboration only: with no such binding in scope, both definitions infer `BasePrce`.
        var root = SourceProvenance.ParseValid(Inferring + "1").Root;
        Assert.False(UserOf(root, "UnitPrice").HasExplicitParameterList);
        Assert.Equal(["BasePrce"], UserOf(root, "UnitPrice").Params);
        Assert.Equal(["BasePrce"], UserOf(root, "PairPrice").Params);
        Assert.Empty(UserOf(root, "BasePrice").Params);

        // The parameter propagated: the caller now needs the argument, and takes it.
        Assert.Equal("ok 12", await RunAsync(Inferring + "PairPrice(1)"));
        Assert.StartsWith(
            "err ArityMismatch: Property 'PairPrice' expects 1 parameter, but was called with 0 arguments.",
            await RunAsync(Inferring + "PairPrice"),
            StringComparison.Ordinal);
    }

    [Fact]
    public async Task EmptyList_StillCapturesAnEnclosingParameter()
    {
        const string source = "Invoice(amount) = {\n    Total() = amount\n    Total()\n}\nInvoice(7)";
        Assert.Equal("ok 7", await RunAsync(source));

        var total = UserOf(UserOf(SourceProvenance.ParseValid(source).Root, "Invoice"), "Total");
        Assert.True(total.HasExplicitParameterList);
        Assert.Empty(total.Params);
        // `amount` is the enclosing call's parameter, read through the lexical owner.
        Assert.Equal("amount", Assert.IsType<Expr.Param>(Assert.Single(total.Output)).Name);

        Assert.Equal("ok S[7, 7, 9]", await RunAsync("Invoice(amount) = {\n    Total() = amount\n    Total, Total(), Total + 2\n}\nInvoice(7)"));
    }

    [Fact]
    public async Task NestedDefinitionWithoutAList_KeepsItsOwnInference()
    {
        const string source = "P() = {\n    Q = z + 1\n    Q(5)\n}\nP";
        Assert.Equal("ok 6", await RunAsync(source));

        var p = UserOf(SourceProvenance.ParseValid(source).Root, "P");
        Assert.Empty(p.Params);
        Assert.Equal(["z"], UserOf(p, "Q").Params);

        // The closed level itself still infers nothing: a free name directly in its rows is an error.
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError("P() = {\n    Q = z + 1\n    Q(5) + w\n}\nP"));
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Equal(new SourceSpan(3, 12, 3, 13), diagnostic.Span);
    }

    // ── 3. Read versus call ─────────────────────────────────────────────────────────

    [Theory]
    [InlineData("Next, Next, Next()", "ok S[1, 1, 2]")]
    [InlineData("Next(), Next, Next(), Next", "ok S[1, 1, 2, 1]")]
    [InlineData("Next + Next", "ok 2")]
    [InlineData("Next() + Next()", "ok 3")]
    public async Task ARead_IsThePropertyValue_AndACall_IsFresh_InEitherSpelling(string row, string expected)
    {
        Assert.Equal(expected, await RunAsync("Next() = tick()\n" + row));
        Assert.Equal(expected, await RunAsync("Next = tick()\n" + row));
    }

    [Theory]
    [InlineData("Next(trace(1))")]
    [InlineData("Next(1 / 0)")]
    [InlineData("5.Next")]
    [InlineData("5.Next()")]
    public async Task SupplyingAnArgument_IsAnOrdinaryArityMismatch_BeforeAnyDemand(string row)
    {
        var source = "Next() = tick()\n" + row;
        // No host call: cardinality is decided before the argument is demanded.
        Assert.Equal(
            "err ArityMismatch: Callable `Next` expects 0 arguments, but was called with 1 argument.",
            await RunAsync(source));
    }

    [Fact]
    public void SupplyingAnArgument_ReportsTheStructuredCounts()
    {
        var mismatch = SourceProvenance.ParseValid("Next() = tick()\nNext(1 / 0)").ExpectEvaluationError<EvalError.ArityMismatch>();
        Assert.Equal(0, mismatch.Expected);
        Assert.Equal(1, mismatch.Actual);

        // An explicit spread is evaluated while forming the supply, before cardinality is known.
        SourceProvenance.ParseValid("Next() = tick()\nNext((1 / 0)*)").ExpectEvaluationError<EvalError.DivByZero>();
    }

    /// <summary>
    /// "Either declaration spelling can be used with either observation when its signature accepts zero
    /// arguments": for a body in which every name is defined, <c>N() = body</c> and <c>N = body</c> give the
    /// same outcome under every zero-argument observation. (A body that is ONE bare reference to a callable
    /// is the exception by design, section 4: an alias against closed bare forwarding.)
    /// </summary>
    [Theory]
    [InlineData("N<> = 40 + 2\n", "N", "ok 42")]
    [InlineData("N<> = 40 + 2\n", "N()", "ok 42")]
    [InlineData("N<> = 40 + 2\n", "N.string", "ok '42'")]
    [InlineData("N<> = 40 + 2\n", "if(true, N, 0), if(false, 0, N())", "ok S[42, 42]")]
    [InlineData("N<> = 40 + 2\nId(v) = v\n", "Id(N), Id(N())", "ok S[42, 42]")]
    [InlineData("N<> = 40 + 2\nApply(f) = f() + 1\n", "Apply(N)", "ok 43")]
    [InlineData("N<> = 10, 20, 30\n", "N.count, N[1], count(N), N", "ok S[3, 20, 3, S[10, 20, 30]]")]
    [InlineData("N<> = 10, 20, 30\nAdd(a, b, c) = a + b + c\n", "Add(N*), Add(N()*)", "ok S[60, 60]")]
    [InlineData("N<> = [1, 2, 3]\n", "N.map{x * 2}, N().sum", "ok S[L[2, 4, 6], 6]")]
    [InlineData("N<> = {\n    public Rate = 21\n    Rate * 2\n}\n", "N, N(), N.Rate", "ok S[42, 42, 21]")]
    [InlineData("N<> = trace(7)\n", "N, N, N(), N", "ok S[7, 7, 7, 7] [trace(7),trace(7)]")]
    [InlineData("Seed = 3\nN<> = Seed * Seed\nM = N + N()\n", "M", "ok 18")]
    public async Task EitherDeclarationSpelling_ServesEveryZeroArgumentObservation(string declarations, string row, string expected)
    {
        Assert.Contains("N<>", declarations, StringComparison.Ordinal);
        Assert.Equal(expected, await RunAsync(declarations.Replace("N<>", "N()", StringComparison.Ordinal) + row));
        Assert.Equal(expected, await RunAsync(declarations.Replace("N<>", "N", StringComparison.Ordinal) + row));
    }

    // ── 4. Forwarding and lifting under the closed empty list ───────────────────────

    [Fact]
    public async Task ALoneReference_WithoutAList_IsATransparentAlias()
    {
        const string source = "Inc(x) = x + 1\nA = Inc\nA(4), 6.A";
        Assert.IsType<Algorithm.Alias>(PropertyOf(SourceProvenance.ParseValid(source).Root, "A").Value);
        Assert.Equal("ok S[5, 7]", await RunAsync(source));
    }

    [Theory]
    [InlineData("A()")]
    [InlineData("1")]
    public void ALoneReference_UnderTheEmptyList_IsClosedBareForwarding(string row)
    {
        // In a separate program from the alias: no parameter named `x` exists, used or not.
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError("Inc(x) = x + 1\nA() = Inc\n" + row));

        Assert.Equal(DiagnosticCode.UnforwardableParameter, diagnostic.Code);
        // The forwarded reference `Inc` on line 2.
        Assert.Equal(new SourceSpan(2, 7, 2, 10), diagnostic.Span);
        Assert.Contains("its parameter 'x'", diagnostic.Message, StringComparison.Ordinal);
    }

    [Fact]
    public async Task ClosedBareForwarding_ReusesAnAccessibleBindingOfTheName()
    {
        // The existing law, unchanged: an enclosing parameter named `x` supplies the forward.
        const string source = "Wrap(x) = {\n    Inc(x) = x + 1\n    A() = Inc\n    A(), A\n}\nWrap(4)";
        Assert.Equal("ok S[5, 5]", await RunAsync(source));
        Assert.IsNotType<Algorithm.Alias>(PropertyOf(UserOf(SourceProvenance.ParseValid(source).Root, "Wrap"), "A").Value);
    }

    [Fact]
    public async Task ALoneReference_ToACallableThatNeedsNoArgument_ReadsItsValue()
    {
        Assert.Equal("ok S[0, 0]", await RunAsync("Zero() = 0\nA() = Zero\nA, A()"));
        Assert.Equal("ok S[L[], L[]]", await RunAsync("Only(*xs) = xs\nA() = Only\nA, A()"));
        // The closed body is never the alias: a call through it takes no argument.
        Assert.Equal(
            "err ArityMismatch: Callable `A` expects 0 arguments, but was called with 1 argument.",
            await RunAsync("Only(*xs) = xs\nA() = Only\nA(1)"));
        Assert.Equal("ok L[1]", await RunAsync("Only(*xs) = xs\nA = Only\nA(1)"));
    }

    [Fact]
    public async Task TheEmptyList_NeverGainsALiftedParameter()
    {
        const string closed = "Inc(x) = x + 1\nK() = Inc + 1\n";
        Assert.Empty(UserOf(SourceProvenance.ParseValid(closed + "1").Root, "K").Params);
        // Nothing is rejected statically: the blocked reference is a run-time zero-argument demand.
        Assert.Equal("ok 1", await RunAsync(closed + "1"));
        Assert.StartsWith(
            "err ArityMismatch: Property 'Inc' expects 1 parameter, but was called with 0 arguments.",
            await RunAsync(closed + "K"),
            StringComparison.Ordinal);

        const string inferring = "Inc(x) = x + 1\nK = Inc + 1\n";
        Assert.Equal(["x"], UserOf(SourceProvenance.ParseValid(inferring + "1").Root, "K").Params);
        Assert.Equal("ok 6", await RunAsync(inferring + "K(4)"));
    }

    [Theory]
    [InlineData("F() = ~x + 1")]
    [InlineData("F() = x~ + 1")]
    public void Grace_UnderTheEmptyList_IsRejectedLikeUnderAnyWrittenList(string source)
    {
        var codes = SourceProvenance.ExpectFrontEndError(source).Select(static d => d.Code).ToArray();
        Assert.Equal([DiagnosticCode.UndeclaredIdentifier, DiagnosticCode.InvalidGraceMarker], codes);
    }

    // ── 5. Ordinary definition versus conditional family ────────────────────────────

    [Fact]
    public void TwoEmptyHeads_AreDuplicateHeads()
    {
        // Equal output-row counts isolate the check.
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError("F() = 1\nF() = 2\nF()"));
        Assert.Equal(DiagnosticCode.DuplicateBranchPattern, diagnostic.Code);
        Assert.Equal(new SourceSpan(2, 1, 2, 8), diagnostic.Span);

        // Another declaration between the clauses leaves them in the same group.
        var separated = SourceProvenance.ExpectFrontEndError("F() = 1\nG = 5\nF() = 2\nG");
        Assert.Equal(DiagnosticCode.DuplicateBranchPattern, Assert.Single(separated).Code);
    }

    [Theory]
    [InlineData("F() = 0\nF(x) = x\nF(1)", 0, 1)]
    [InlineData("F(x) = x\nF() = 0\nF(1)", 1, 0)]
    [InlineData("F() = 0\nF(0) = 1\nF(0)", 0, 1)]
    [InlineData("F() = 0\nF(a, b) = a\nF(1, 2)", 0, 2)]
    [InlineData("F() = 0\nF(()) = 1\nF(())", 0, 1)]
    [InlineData("F() = 0\nF([]) = 1\nF([])", 0, 1)]
    [InlineData("F(0) = 0\nF() = 1\nF(0)", 1, 0)]
    public void AnEmptyHead_BesideAClauseOfAnotherArity_ViolatesTheSharedInputArity(string source, int expected, int actual)
    {
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal(DiagnosticCode.BranchArityMismatch, diagnostic.Code);
        Assert.Contains(
            $"Expected {expected} (from first branch), but branch 2 has arity {actual}.",
            diagnostic.Message,
            StringComparison.Ordinal);
        // Over the second clause, from its name to the end of its body.
        Assert.Equal(2, diagnostic.Span!.Value.Start.Line);
        Assert.Equal(1, diagnostic.Span!.Value.Start.Column);
    }

    /// <summary>
    /// NO VALID SOURCE FAMILY DISPATCHES ON ZERO ARGUMENTS, checked exhaustively over every group of one
    /// to three clauses drawn from eight head shapes: an accepted group that holds an empty head is that
    /// one clause alone, which is an ordinary algorithm, and no accepted clause family has a clause of
    /// top-level arity zero.
    /// </summary>
    [Fact]
    public void NoValidSourceFamily_HasAZeroArityClause()
    {
        string[] heads = ["F()", "F(x)", "F(0)", "F(())", "F([])", "F(x, y)", "F('a')", "F([h, *t])"];
        var groups = 0;
        var validFamilies = 0;
        var loneEmptyHeads = 0;
        for (var length = 1; length <= 3; length++)
        {
            var indices = new int[length];
            while (true)
            {
                var clauses = indices.Select(index => heads[index]).ToArray();
                var source = string.Join("\n", clauses.Select(static (head, position) => $"{head} = {position}"));
                var parsed = Parser.ParseSyntax(source);
                groups++;
                var holdsEmptyHead = clauses.Contains("F()");
                if (!parsed.HasErrors)
                {
                    var declared = Assert.Single(parsed.Root.Properties).Value;
                    if (holdsEmptyHead)
                    {
                        Assert.True(length == 1, $"An empty head was accepted beside another clause:\n{source}");
                        var ordinary = Assert.IsType<Algorithm.User>(declared);
                        Assert.True(ordinary.HasExplicitParameterList);
                        Assert.Empty(ordinary.ParameterPatterns);
                        loneEmptyHeads++;
                    }

                    if (declared is Algorithm.Conditional family)
                    {
                        validFamilies++;
                        Assert.All(family.Branches, branch => Assert.NotEqual(0, branch.Pattern.TopLevelArity()));
                        Assert.False(Evaluator.AcceptsZeroSuppliedArguments(family), source);
                    }
                }
                else if (holdsEmptyHead)
                {
                    // Every rejected group with an empty head is rejected by the group rules themselves.
                    Assert.Contains(parsed.Diagnostics, static d =>
                        d.Code is DiagnosticCode.DuplicateBranchPattern or DiagnosticCode.BranchArityMismatch);
                }

                var position = 0;
                while (position < length && ++indices[position] == heads.Length)
                    indices[position++] = 0;
                if (position == length)
                    break;
            }
        }

        Assert.Equal(8 + 64 + 512, groups);
        Assert.Equal(1, loneEmptyHeads);
        // The sweep is not vacuous: many accepted families were examined.
        Assert.True(validFamilies > 100, $"Only {validFamilies} valid families were examined.");
    }

    [Fact]
    public async Task HostBuiltZeroArityFamily_KeepsItsBehavior()
    {
        // The family arm that accepts a zero-argument demand is reachable only from a host-built tree.
        var family = new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.SequenceValue([]), new Algorithm.User(null, [], [], [], [new Expr.Num(7)]))]);
        Assert.True(Evaluator.AcceptsZeroSuppliedArguments(family));

        Expr Program(params Expr[] rows) => new Expr.AlgorithmExpr(
            new Algorithm.User(null, [], [], [new Property("Fam", family)], OutputBundle.From(rows)));
        var call = new Expr.Call(new Expr.Resolve("Fam"), OutputBundle.Empty);
        var read = new Expr.Resolve("Fam");

        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Program(call, read)));
        var sync = Evaluator.Run(Program(call, read));
        Assert.False(sync.IsError);
        Assert.Equal([7m, 7m], sync.Value.ToAtoms());
        var asynchronous = await Evaluator.RunAsync(Program(call, read));
        Assert.False(asynchronous.IsError);
        Assert.Equal([7m, 7m], asynchronous.Value.ToAtoms());

        // One supplied argument fails the family's cardinality check, as before.
        var supplied = Evaluator.Run(Program(new Expr.Call(new Expr.Resolve("Fam"), [new Expr.Num(1)])));
        Assert.True(supplied.IsError);
        var error = supplied.Error;
        while (error is EvalError.WithContext context)
            error = context.Inner;
        Assert.IsType<EvalError.ArityMismatch>(error);
    }

    // ── 6. `F(())` and `F([])` keep ONE input pattern ────────────────────────────────

    [Fact]
    public async Task EmptySequenceAndEmptyListPatterns_AreOneInputPatternEach()
    {
        var root = SourceProvenance.ParseValid("S(()) = 'sequence'\nL([]) = 'list'\nZ() = 'none'\nS(()), L([]), Z()").Root;
        Assert.Empty(Assert.IsType<SequenceValueParameterPattern>(Assert.Single(UserOf(root, "S").ParameterPatterns)).Items);
        Assert.Empty(Assert.IsType<ListValueParameterPattern>(Assert.Single(UserOf(root, "L").ParameterPatterns)).Items);
        Assert.Empty(UserOf(root, "Z").ParameterPatterns);

        Assert.Equal("ok S['sequence', 'list', 'none']", await RunAsync("S(()) = 'sequence'\nL([]) = 'list'\nZ() = 'none'\nS(()), L([]), Z()"));
        // Each structural pattern still needs its one argument, of its own kind; `Z` takes none.
        Assert.StartsWith("err ArityMismatch:", await RunAsync("S(()) = 'sequence'\nS()"), StringComparison.Ordinal);
        Assert.StartsWith("err ArityMismatch:", await RunAsync("L([]) = 'list'\nL()"), StringComparison.Ordinal);
        Assert.StartsWith("err TypeMismatch:", await RunAsync("S(()) = 'sequence'\nS([])"), StringComparison.Ordinal);
        Assert.StartsWith("err TypeMismatch:", await RunAsync("L([]) = 'list'\nL(())"), StringComparison.Ordinal);
        Assert.StartsWith("err ArityMismatch:", await RunAsync("Z() = 'none'\nZ(())"), StringComparison.Ordinal);
        Assert.StartsWith("err ArityMismatch:", await RunAsync("Z() = 'none'\nZ([])"), StringComparison.Ordinal);

        // In a family they stay distinct one-argument heads, selected by kind.
        Assert.Equal(
            "ok S['empty sequence', 'empty list', 'other']",
            await RunAsync("K(()) = 'empty sequence'\nK([]) = 'empty list'\nK(x) = 'other'\nK(()), K([]), K(0)"));
    }

    // ── 7. The declaration boundary and its malformed neighbours ────────────────────

    public static TheoryData<string, DiagnosticCode[]> MalformedNeighbours => new()
    {
        // A head never spans lines: the row above stays a call or a read, and the `=` is stray.
        { "F()\n= 1", [DiagnosticCode.UnexpectedToken] },
        { "F\n() = 1", [DiagnosticCode.UnexpectedToken] },
        // A declaration begins a row, and never stands inside parentheses.
        { "1 F() = 2", [DiagnosticCode.UnseparatedSameLineItem] },
        { "G = (F() = 1)\nG", [DiagnosticCode.DeclarationInParentheses] },
        // A missing body, a mismatched closer and an unclosed head are not empty lists.
        { "F() =", [DiagnosticCode.UnexpectedToken] },
        { "F(] = 1", [DiagnosticCode.UnexpectedToken, DiagnosticCode.UnexpectedToken] },
        { "F( = 1", [DiagnosticCode.UnexpectedToken, DiagnosticCode.UnexpectedToken] },
        // A separator with a missing item is a malformed list, never an empty one.
        { "F(,) = 1", [DiagnosticCode.UnexpectedToken] },
        { "F(x,) = x", [DiagnosticCode.UnexpectedToken] },
        { "F(,x) = x", [DiagnosticCode.UnexpectedToken] },
        // The reserved literals are never names, and Grace never decorates a declaration.
        { "true() = 1", [DiagnosticCode.UnexpectedToken] },
        { "public false() = 1", [DiagnosticCode.UnexpectedToken] },
        { "~F() = 1", [DiagnosticCode.UnexpectedToken] },
        // A call result is not callable, so a second group is no head.
        { "F()() = 1", [DiagnosticCode.UnseparatedSameLineItem, DiagnosticCode.UnexpectedToken] },
        // The output-spreading marker keeps its attachment and count rules after `)`.
        { "F()** = 1, 2", [DiagnosticCode.RepeatedOutputSpreadMarker] },
        { "F() * = 1, 2", [DiagnosticCode.DetachedOutputSpreadMarker] },
        // One name, one declaration: the two spellings of a zero-parameter definition collide.
        { "F = 1\nF() = 2", [DiagnosticCode.DuplicateProperty] },
        { "F() = 2\nF = 1", [DiagnosticCode.DuplicateProperty] },
        { "public F() = 1\nF() = 2", [DiagnosticCode.ClauseVisibilityMismatch, DiagnosticCode.DuplicateBranchPattern] },
        // The open list still precedes every declaration.
        { "F() = 1\nopen Math", [DiagnosticCode.InvalidOpenDeclaration] },
    };

    [Theory]
    [MemberData(nameof(MalformedNeighbours))]
    public void MalformedNeighbours_KeepTheirDiagnostics(string source, DiagnosticCode[] expected)
    {
        var parsed = Parser.ParseSyntax(source);
        Assert.Equal(expected, parsed.Diagnostics.Select(static d => d.Code).ToArray());
        Assert.All(parsed.Diagnostics, static d => Assert.Equal(DiagnosticSeverity.Error, d.Severity));
    }

    [Theory]
    [InlineData("F(@) = 1\nNext = 2\nNext", "[UnexpectedCharacter] [1:3, 1:4)")]
    [InlineData("F( @ ) = 1\nNext = 2\nNext", "[UnexpectedCharacter] [1:4, 1:5)")]
    [InlineData("F@() = 1\nNext = 2\nNext", "[UnexpectedCharacter] [1:2, 1:3)")]
    public void ARejectedCharacterInTheHead_IsInvisibleToTheGrammar(string source, string report)
    {
        // The lexer reported the character and the grammar never sees it: an empty list needs no item,
        // so the character stands in for none and the declaration is `F() = 1`, as everywhere else a
        // reported character changes nothing but the diagnostics.
        var parsed = Parser.ParseSyntax(source);
        Assert.Equal([report], parsed.Diagnostics.Select(Describe).ToArray());
        var declared = UserOf(parsed.Root, "F");
        Assert.True(declared.HasExplicitParameterList);
        Assert.Empty(declared.ParameterPatterns);
        Assert.Single(declared.Output);
        Assert.Equal(["F", "Next"], parsed.Root.Properties.Select(static p => p.Name).Order(StringComparer.Ordinal).ToArray());
        // The elaborated program is the one the clean source elaborates to.
        Assert.Equal(
            LeanAstEncoder.EncodeProgram(SourceProvenance.ParseValid("F() = 1\nNext = 2\nNext").Root),
            LeanAstEncoder.EncodeProgram(SourceProvenance.ParseAllowingDiagnostics(source).Root));
    }

    [Fact]
    public void AHeadThatHoldsARejectedCharacter_TakesPartInNoFamilyCheck()
    {
        // Such a head is a recovered head, so it is neither a duplicate nor an arity witness: the only
        // report is the lexer's, although the same clauses without the character are rejected.
        foreach (var source in new[] { "F(@) = 1\nF() = 2\nF()", "F() = 1\nF(@) = 2\nF()", "F(@) = 1\nF(x) = x\nF(2)" })
        {
            var diagnostic = Assert.Single(Parser.ParseSyntax(source).Diagnostics);
            Assert.Equal(DiagnosticCode.UnexpectedCharacter, diagnostic.Code);
        }
    }

    [Theory]
    [InlineData("F() = 1\nF() == 1, F == 1, F() != 2", "ok S[true, true, true]")]
    [InlineData("F = 3\nF() == 3", "ok true")]
    [InlineData("F() = 4\nF()", "ok 4")]
    [InlineData("F() = 4\nG(x) = x + F()\nG(1), G(F())", "ok S[5, 8]")]
    public async Task EqualityExpressionsAndOrdinaryCalls_AreNotDeclarations(string source, string expected)
        => Assert.Equal(expected, await RunAsync(source));

    [Fact]
    public void AnEqualityRow_OverAnEmptyCall_DeclaresNothing()
    {
        var root = SourceProvenance.ParseSyntaxValidRoot("F() == 1");
        Assert.Empty(root.Properties);
        Assert.IsType<Expr.Comparison>(Assert.Single(root.Output));
    }

    [Fact]
    public void EmptyHeads_DoNotLeakIntoFollowingRows()
    {
        // The clause body ends at its line; the rows after it stay root rows.
        var root = SourceProvenance.ParseValid("A() = 1\nB() = A + 1\nC(x) = x + B\nA, B, C(1)").Root;
        Assert.Equal(["A", "B", "C"], root.Properties.Select(static p => p.Name).Order(StringComparer.Ordinal).ToArray());
        Assert.Equal(3, root.Output.Count);
    }

    // ── 8. VAL-05: the output requirement reads the stored pattern list ─────────────

    [Fact]
    public async Task AnEmptyListContainer_NeedsNoOutput()
    {
        const string container = "Prices() = {\n    public Rate = 21\n}\n";
        Assert.Empty(SourceProvenance.ParseValid(container + "Prices.Rate").Diagnostics);
        Assert.Equal("ok 21", await RunAsync(container + "Prices.Rate"));
        // Read as a value it is the ordinary missing output, like `Prices = { … }`.
        Assert.StartsWith("err MissingOutput:", await RunAsync(container + "Prices"), StringComparison.Ordinal);
        Assert.StartsWith("err MissingOutput:", await RunAsync(container + "Prices()"), StringComparison.Ordinal);
        // An empty effective parameter list makes it an `open` provider (MOD-04), like `Prices = { … }`.
        Assert.Equal("ok 21", await RunAsync("open Prices\n" + container + "Rate"));

        // A written list that declares a pattern still requires an output.
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError("Prices(x) = {\n    public Rate = 21\n}\n1"));
        Assert.Equal(DiagnosticCode.ExplicitParametersRequireOutput, diagnostic.Code);

        // The host-tree gate reads the same stored list.
        var hostBuilt = Algorithm.ElaborateClauseDefinition(new Pattern.SequenceValue([]), new Algorithm.User(null, [], [], [], []));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(new Expr.AlgorithmExpr(
            new Algorithm.User(null, [], [], [new Property("Empty", hostBuilt)], [new Expr.Num(1)]))));
    }

    // ── 9. Editor signature information and the rendered head ───────────────────────

    [Theory]
    [InlineData("UnitPrice() = 105\nUnitPrice", "UnitPrice", "UnitPrice()")]
    [InlineData("public Rate() = 21\nRate", "Rate", "Rate()")]
    [InlineData("Pair()* = 1, 2\nPair", "Pair", "Pair()*")]
    [InlineData("Invoice(amount) = {\n    Total() = amount\n    Total()\n}\nInvoice(7)", "Total", "Total()")]
    public void EditorSignature_KeepsTheWrittenEmptyList(string source, string name, string display)
    {
        var info = InfoOf(source, name);

        Assert.Equal(PropertyShape.Ordinary, info.Shape);
        Assert.Equal(display, info.DisplaySignature);
        // One plain signature with no parameter; nothing takes a dot receiver.
        var signature = Assert.Single(info.Signatures);
        Assert.Equal(PropertyCallStyle.Plain, signature.CallStyle);
        Assert.Equal(name + "()", signature.DisplayText);
        Assert.Empty(signature.Parameters);
        Assert.Empty(info.Parameters);
        Assert.False(info.SupportsLexicalDotCall);
        Assert.Null(info.FindSignature(PropertyCallStyle.Dot));
    }

    [Theory]
    [InlineData("UnitPrice = 105\nUnitPrice", "UnitPrice", "UnitPrice")]
    [InlineData("Pair* = 1, 2\nPair", "Pair", "Pair*")]
    public void EditorSignature_OfADeclarationWithoutAList_ShowsNone(string source, string name, string display)
    {
        var info = InfoOf(source, name);
        Assert.Equal(display, info.DisplaySignature);
        Assert.Empty(info.Signatures);
        Assert.Empty(info.Parameters);
    }

    /// <summary>
    /// The head the editor renders is the head that was written: parsing the rendered signature as a
    /// declaration head gives back the same kind of list, written-and-empty or absent, and rendering that
    /// declaration gives the same text again.
    /// </summary>
    [Theory]
    [InlineData("F() = 1", "F()")]
    [InlineData("F = 1", "F")]
    [InlineData("F()* = 1, 2", "F()*")]
    [InlineData("F* = 1, 2", "F*")]
    [InlineData("F(a, (b, c), *rest) = a", "F(a, (b, c), *rest)")]
    [InlineData("F(()) = 1", "F(())")]
    [InlineData("F([]) = 1", "F([])")]
    public void RenderedHead_RoundTripsThroughTheParser(string declaration, string display)
    {
        var first = InfoOf(declaration + "\n1", "F");
        Assert.Equal(display, first.DisplaySignature);

        var reparsed = first.DisplaySignature + " = " + declaration[(declaration.IndexOf('=') + 1)..].Trim() + "\n1";
        var second = InfoOf(reparsed, "F");
        Assert.Equal(display, second.DisplaySignature);

        var original = UserOf(SourceProvenance.ParseValid(declaration + "\n1").Root, "F");
        var again = UserOf(SourceProvenance.ParseValid(reparsed).Root, "F");
        Assert.Equal(original.HasExplicitParameterList, again.HasExplicitParameterList);
        Assert.Equal(original.ParameterPatterns.Count, again.ParameterPatterns.Count);
        Assert.Equal(original.OutputSpread is null, again.OutputSpread is null);
    }

    [Fact]
    public void AnAlias_ShowsItsTargetsWrittenEmptyList_UnderItsOwnName()
    {
        const string source = "Rate() = 21\nShown = Rate\nShown";
        var alias = InfoOf(source, "Shown");

        Assert.Equal("Shown()", alias.DisplaySignature);
        Assert.Equal("Shown()", Assert.Single(alias.Signatures).DisplayText);
        Assert.Equal("Rate()", alias.AliasTarget?.DisplaySignature);
        // An alias of a declaration without a list shows none.
        Assert.Equal("Shown", InfoOf("Rate = 21\nShown = Rate\nShown", "Shown").DisplaySignature);
    }

    [Fact]
    public void RunTimeDiagnostics_NameTheCallable_WithoutTheParentheses()
    {
        // `CallableSignature.DisplayText` names a callee in run-time messages and is unchanged; only the
        // editor's head rendering shows the written empty list.
        var written = UserOf(SourceProvenance.ParseValid("F() = 1").Root, "F");
        var signature = CallableSignature.FromUserAlgorithm("F", written);
        Assert.True(signature.HasExplicitParameterList);
        Assert.Equal("F", signature.DisplayText);
        Assert.Equal("F()", CallableSignature.FormatWrittenEmptyListDisplayText("F"));
    }

    // ── 10. Neighbouring machinery ──────────────────────────────────────────────────

    [Fact]
    public async Task ALoopStepsLocalDefinition_MayBeWrittenWithTheEmptyList()
    {
        // The planned loop route falls back for the closed temp and must agree with the generic route.
        const string closed = "Step(i, acc) = {\n    Double() = i * 2\n    i + 1, acc + Double, i < 3\n}\nStep(0, 0).while";
        const string open = "Step(i, acc) = {\n    Double = i * 2\n    i + 1, acc + Double, i < 3\n}\nStep(0, 0).while";
        Assert.Equal("ok S[3, 6]", await RunAsync(closed));
        Assert.Equal("ok S[3, 6]", await RunAsync(open));
    }

    // ── 11. The Constitution's examples ─────────────────────────────────────────────

    /// <summary>
    /// The examples the Q-46 record added to CALL-05, PAR-04, PAT-01, SYN-09 and VAL-05 of
    /// <c>docs/constitution/constitution.md</c>, each as it is written there (<c>⏎</c> is a line break).
    /// </summary>
    [Fact]
    public async Task ConstitutionExamples_HoldAsWritten()
    {
        static DiagnosticCode OnlyError(string source)
            => Assert.Single(SourceProvenance.ExpectFrontEndError(source)).Code;

        // CALL-05: the parentheses of a declaration do not change what a demand or a call accepts.
        Assert.Equal("ok S[42, 42]", await RunAsync("Answer() = 42\nAnswer, Answer()"));

        // PAR-04: the closed empty list, and what it still reads.
        Assert.Equal("ok 210", await RunAsync(Closed + "PairPrice"));
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, OnlyError(Misspelled + "1"));
        Assert.Equal("ok 7", await RunAsync("Invoice(amount) = { Total() = amount\n Total() }\nInvoice(7)"));
        Assert.Equal("ok 6", await RunAsync("P() = { Q = z + 1\n Q(5) }\nP"));
        Assert.Equal(DiagnosticCode.UnforwardableParameter, OnlyError("Inc(x) = x + 1\nA() = Inc\nA()"));
        Assert.Equal("ok 5", await RunAsync("Inc(x) = x + 1\nA = Inc\nA(4)"));
        Assert.Equal("ok 1", await RunAsync("Inc(x) = x + 1\nK() = Inc + 1\n1"));
        var blocked = await RepeatedNameConstraintTests.OnEveryRouteAsync("Inc(x) = x + 1\nK() = Inc + 1\nK");
        Assert.StartsWith("err ArityMismatch:", blocked.Outcome, StringComparison.Ordinal);
        // "at `Inc`": the reference on line 2.
        Assert.Equal(new SourceSpan(2, 7, 2, 10).ToString(), blocked.Location);

        // PAT-01: the group verdicts, and an empty list against an empty pattern.
        Assert.Equal(DiagnosticCode.DuplicateBranchPattern, OnlyError("F() = 1\nF() = 2\nF()"));
        Assert.Equal(DiagnosticCode.BranchArityMismatch, OnlyError("F() = 0\nF(x) = x\nF(1)"));
        Assert.Equal(
            "ok S['sequence', 'list', 'none']",
            await RunAsync("S(()) = 'sequence'\nL([]) = 'list'\nZ() = 'none'\nS(()), L([]), Z()"));
        Assert.StartsWith("err ArityMismatch:", await RunAsync("S(()) = 'sequence'\nS()"), StringComparison.Ordinal);
        Assert.StartsWith("err ArityMismatch:", await RunAsync("Z() = 'none'\nZ(())"), StringComparison.Ordinal);

        // SYN-09: the head, its malformed neighbours, and the two forms of use.
        Assert.Equal(DiagnosticCode.UnexpectedToken, OnlyError("F(,) = 1"));
        Assert.Equal(DiagnosticCode.UnexpectedToken, OnlyError("F(x,) = x"));
        Assert.Equal("ok S[3, 3]", await RunAsync("A = 3\nA(), A"));
        Assert.Equal("ok S[3, 3]", await RunAsync("A() = 3\nA(), A"));
        Assert.Equal("ok S[1, 1, 2]", await RunAsync("Next() = tick()\nNext, Next, Next()"));
        Assert.StartsWith("err ArityMismatch:", await RunAsync("Next() = tick()\nNext(1)"), StringComparison.Ordinal);
        Assert.Equal(DiagnosticCode.UnexpectedToken, OnlyError("F()\n= 1"));
        Assert.Empty(SourceProvenance.ParseSyntaxValidRoot("F() == 1").Properties);

        // VAL-05: an empty written list declares no parameter, so a container needs no output.
        Assert.Equal("ok 5", await RunAsync("F() = { Q = 2 }\n5"));
        Assert.Equal("ok 2", await RunAsync("F() = { Q = 2 }\nF.Q"));
        Assert.Equal("ok 2", await RunAsync("F = { Q = 2 }\nF.Q"));
        Assert.StartsWith("err MissingOutput:", await RunAsync("F() = { Q = 2 }\nF"), StringComparison.Ordinal);
    }

    [Fact]
    public async Task SeededDraws_FollowTheReadAndCallRule()
    {
        // One draw for the two reads, a fresh draw for the call, for every seed.
        foreach (var seed in new long[] { 1, 42, 2026 })
        {
            var observation = await RepeatedNameConstraintTests.OnEveryRouteAsync(
                "Roll() = Math.RandomInt(1, 1000000000)\nRoll == Roll, Roll() == Roll", seed);
            Assert.Equal("ok S[true, false]", observation.Outcome);
        }
    }
}
