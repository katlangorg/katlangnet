using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// The empty sequence <c>()</c> as written: repeated ordinary parentheses add nothing to it, a written group keeps it
/// as an item, and only its spread <c>()*</c> supplies no item. Until December 2026 the API also held
/// <c>Expr.SequenceConstruct</c>, a host-only node the parser never produced, whose evaluation dropped a <c>()</c>
/// operand; <c>docs/dotnet.md</c> shows its replacements, which the host-built rows here run.
/// Lean: <c>lean/CoreTests/OutputSemantics.lean</c>.
/// </summary>
public class EmptySequenceItemTests
{
    private static Expr SingleRootOutput(string source)
        => Assert.Single(((Algorithm.User)SourceProvenance.ParseValid(source).Root).Output);

    private static SourceSpan OnLineOne(int startColumn, int endColumn)
        => new(new SourcePosition(1, startColumn), new SourcePosition(1, endColumn));

    /// <summary>The neutral observation of a parsed program: the synchronous route, required equal on the async twins.</summary>
    private static async Task<string> Observe(string source)
    {
        var sync = SemanticExplorerHarness.Observe("empty-item", source).Neutral;
        var twin = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedAsync(
            AsyncEvaluationHarness.Ast(source), new PassThroughAsyncZeroArgPropertyResultCache()));
        Assert.Equal(sync, AsyncEvaluationHarness.NeutralOf(twin));
        return sync;
    }

    // ----- the written forms and their nodes -------------------------------------

    [Theory]
    [InlineData("()", 3)]
    [InlineData("(())", 5)]
    [InlineData("((()))", 7)]
    public async Task RepeatedParentheses_AreOneEmptySequence_WhoseSpanKeepsTheGrouping(string source, int endColumn)
    {
        var empty = Assert.IsType<Expr.EmptySequence>(SingleRootOutput(source));
        Assert.Equal(OnLineOne(1, endColumn), empty.Span);
        Assert.Equal("ok raw=S[] n=1", await Observe(source));
    }

    [Fact]
    public void AGroupedEmptyItem_KeepsItsOwnGroupingSpan()
    {
        var group = Assert.IsType<Expr.Capture>(SingleRootOutput("((()), 1, ())"));
        Assert.Equal(OnLineOne(1, 14), group.Span);
        Assert.Collection(group.Body,
            item => Assert.Equal(OnLineOne(2, 6), Assert.IsType<Expr.EmptySequence>(item).Span),
            item => Assert.Equal(1m, Assert.IsType<Expr.Num>(item).Value),
            item => Assert.Equal(OnLineOne(11, 13), Assert.IsType<Expr.EmptySequence>(item).Span));
    }

    [Fact]
    public void ParenthesizedSequenceSyntax_UsesExpectedNodes()
    {
        // `()` is the empty-sequence literal node.
        Assert.IsType<Expr.EmptySequence>(SingleRootOutput("()"));

        // Scalar parentheses stay transparent.
        var one = Assert.IsType<Expr.Num>(SingleRootOutput("(1)"));
        Assert.Equal(1m, one.Value);

        // A parenthesized list is a capture whose body slots are the items;
        // a `()` item stays an EmptySequence slot.
        var pair = Assert.IsType<Expr.Capture>(SingleRootOutput("((), 1)"));
        Assert.Collection(pair.Body,
            item => Assert.IsType<Expr.EmptySequence>(item),
            item => Assert.Equal(1m, Assert.IsType<Expr.Num>(item).Value));

        // A spread item inside parentheses is a SequenceSpread slot in the capture.
        var spread = Assert.IsType<Expr.Capture>(SingleRootOutput("A = (1, 2)\n(A*, 99)"));
        Assert.Collection(spread.Body,
            item => Assert.IsType<Expr.SequenceSpread>(item),
            item => Assert.Equal(99m, Assert.IsType<Expr.Num>(item).Value));
    }

    // ----- items of a written group ----------------------------------------------

    /// <summary>Neutral encoding: <c>S[...]</c> is a sequence value, <c>L[...]</c> a list, <c>n</c> the root emitted count.</summary>
    [Theory]
    // A written `()` item stays an item.
    [InlineData("((), 1)", "ok raw=S[S[], 1] n=1")]
    [InlineData("(1, ())", "ok raw=S[1, S[]] n=1")]
    [InlineData("((), ())", "ok raw=S[S[], S[]] n=1")]
    [InlineData("((1, 2), ())", "ok raw=S[S[1, 2], S[]] n=1")]
    [InlineData("((), (1, 2))", "ok raw=S[S[], S[1, 2]] n=1")]
    [InlineData("((()), 1)", "ok raw=S[S[], 1] n=1")]
    // Its spread supplies no item, so one other item is the group's value.
    [InlineData("(()*, 1)", "ok raw=1 n=1")]
    [InlineData("(1, ()*)", "ok raw=1 n=1")]
    [InlineData("(()*, ()*)", "ok raw=S[] n=1")]
    // A spread supplies exactly its operand's items: an item that is itself `()`, a list or a pair stays whole.
    [InlineData("([()]*, 1)", "ok raw=S[S[], 1] n=1")]
    [InlineData("([()]*, 3)", "ok raw=S[S[], 3] n=1")]
    [InlineData("((1, 2)*, 3)", "ok raw=S[1, 2, 3] n=1")]
    [InlineData("([[7]]*, 3)", "ok raw=S[L[7], 3] n=1")]
    [InlineData("([(1, 2)]*, 3)", "ok raw=S[S[1, 2], 3] n=1")]
    [InlineData("([[[7]]]**, 3)", "ok raw=S[L[7], 3] n=1")]
    [InlineData("({A = 1}*, 3)", "err spreadMissingOutput")]
    [InlineData("((1, 2), (3, 4))", "ok raw=S[S[1, 2], S[3, 4]] n=1")]
    public async Task WrittenGroup_KeepsEveryWrittenItem_AndASpreadSuppliesItsItems(string source, string expected)
        => Assert.Equal(expected, await Observe(source));

    /// <summary>
    /// One written group is one argument: a collection parameter opens its lone value, so a <c>()</c> item is counted
    /// and taken like any other, and a missing second argument is an arity error.
    /// </summary>
    [Theory]
    [InlineData("take((1, 2, 5), 2)", "ok raw=L[1, 2] n=1")]
    [InlineData("take((1, (2, 5)), 2)", "ok raw=L[1, S[2, 5]] n=1")]
    [InlineData("take((1, 2, 5))", "err arity")]
    [InlineData("take(((), 1, 2), 2)", "ok raw=L[S[], 1] n=1")]
    [InlineData("take((()*, 1, 2), 2)", "ok raw=L[1, 2] n=1")]
    [InlineData("count(((), 1, 2))", "ok raw=3 n=1")]
    [InlineData("count((()*, 1, 2))", "ok raw=2 n=1")]
    [InlineData("sum((1, 2))", "ok raw=3 n=1")]
    public async Task WrittenGroup_IsOneBuiltinArgument(string source, string expected)
        => Assert.Equal(expected, await Observe(source));

    // ----- HOST-BUILT trees ------------------------------------------------------

    /// <summary>
    /// The host-built replacements of the removed join, as <c>docs/dotnet.md</c> writes them: a group keeps a <c>()</c>
    /// item that the join dropped; the spread of that item removes it; a flat group is one value and separate rows are
    /// separate outputs.
    /// </summary>
    [Fact]
    public void HostBuiltGroups_MatchTheirWrittenForms()
    {
        static Expr One() => new Expr.Num(1);

        Assert.Equal("ok raw=S[S[], 1] n=1",
            SemanticExplorerHarness.ObserveAst("group-keeps-empty", new Expr.Capture([new Expr.EmptySequence(), One()])).Neutral);
        Assert.Equal("ok raw=1 n=1",
            SemanticExplorerHarness.ObserveAst("spread-drops-empty",
                new Expr.Capture([new Expr.SequenceSpread(new Expr.EmptySequence()), One()])).Neutral);
        Assert.Equal("ok raw=S[1, 2, 3] n=1",
            SemanticExplorerHarness.ObserveAst("flat-group",
                new Expr.Capture([One(), new Expr.Num(2), new Expr.Num(3)])).Neutral);

        var rows = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [], [One(), new Expr.Num(2), new Expr.Num(3)]));
        Assert.Equal("ok raw=S[1, 2, 3] n=3", AsyncEvaluationHarness.NeutralOf(Evaluator.RunCounted(rows)));
    }

    /// <summary>The node has no operand of its own: two empty sequences are equal when their ordinary metadata is.</summary>
    [Fact]
    public void HostBuiltEmptySequence_HoldsOnlyOrdinaryNodeMetadata()
    {
        var parsed = (Expr.EmptySequence)SingleRootOutput("(())");
        Assert.Equal(new Expr.EmptySequence(), new Expr.EmptySequence());
        Assert.Equal(parsed, new Expr.EmptySequence { Span = OnLineOne(1, 5) });
        Assert.Equal(new Expr.EmptySequence(), parsed with { Span = null });
        Assert.Equal("()", ExprNameRenderer.Render(parsed, ExprNameMode.DiagnosticName));
    }
}
