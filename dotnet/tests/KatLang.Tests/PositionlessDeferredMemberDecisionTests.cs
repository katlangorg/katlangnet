namespace KatLang.Tests;

/// <summary>Characterizes the X-07 owner decision for host content added before a deferred branch materializes.</summary>
public sealed class PositionlessDeferredMemberDecisionTests
{
    private const string Url = "https://mods.test/plain.kat";
    private const string Unused = "{ 4 }";
    private const string Called = "{ M(n) }";
    private const string Navigated = "{ M.V }";
    // A closed parameter list keeps M bare in the formula, even when it takes a parameter.
    private const string BareReader = "Read() = M + 0\n    Read()";
    private const string ValueRead = "{ " + BareReader + " }";

    // The host can explicitly associate its declaration of M with the written D.
    private static readonly SourceSpan WrittenD = new(4, 3, 4, 4);

    private static string Program(string block, bool readsD, int selection, bool deferred = true)
    {
        var row = readsD ? "trace(1) + D" : "trace(1) + 6";
        var load = deferred ? $"  open '{Url}'\n" : "";
        return $"F(0) = 0\nF(n) = {{\n{load}  D = {block} + 1\n  {row}\n}}\nF({selection})";
    }

    private sealed class Host
    {
        public int Fetches { get; private set; }
        public List<string> Traces { get; } = [];
        public HostOperations Operations { get; }

        public Host()
            => Operations = HostOperations.Create(HostOperation.Create("trace", (args, _) =>
            {
                Traces.Add(SixRouteAgreement.Neutral(args[0]));
                return args[0];
            }, "x"));

        public RunOptions Options(bool loads) => new()
        {
            AllowedHosts = ["mods.test"],
            HostOperations = Operations,
            DownloadCode = loads ? (_, _) =>
            {
                Fetches++;
                return ValueTask.FromResult("public K = 1");
            } : null,
        };
    }

    // M has a stored parameter, a public V = 1, and no output. Only its location varies in the main comparison.
    private static Expr.AlgorithmExpr HostTarget(SourceSpan? declaration = null, ParameterPattern? pattern = null,
        SourceSpan? targetSpan = null, bool explicitList = false)
    {
        var value = new Algorithm.User(null, [], [], [], new OutputBundle([new Expr.Num(1)]));
        var member = new Algorithm.User(null, [pattern ?? new CaptureParameterPattern("x")], [],
            [new Property("V", value, IsPublic: true)], new OutputBundle([])) { HasExplicitParameterList = explicitList };
        var property = new Property("M", member, IsPublic: true) { DeclarationSpans = declaration is { } span ? [span] : [] };
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [property], new OutputBundle([]))) { Span = targetSpan };
    }

    private static async Task<(EvalResult<Result> Result, Host Host)> RunWithHostMember(
        string block, int selection, Expr.AlgorithmExpr target)
    {
        var host = new Host();
        var parsed = await SourceProvenance.ParseValidAsync(Program(block, readsD: block != Unused, selection), host.Options(loads: true));
        var family = Assert.IsType<Algorithm.Conditional>(parsed.Root.Properties.Single(static p => p.Name == "F").Value);
        var body = Assert.IsType<Algorithm.User>(family.Branches[1].Body);
        var d = Assert.IsType<Algorithm.User>(body.Properties.Single(static p => p.Name == "D").Value);
        var sum = Assert.IsType<Expr.Binary>(d.Output[0]);
        var written = Assert.IsType<Algorithm.User>(Assert.IsType<Expr.AlgorithmExpr>(sum.Left).Algorithm);
        // The placeholder retains the raw block's empty open list. The edit precedes evaluation.
        Assert.IsAssignableFrom<IList<Expr>>(written.Opens).Add(target);
        var result = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root), host.Operations,
            limits: null, randomSeed: null, CancellationToken.None);
        return (result, host);
    }

    private static string Value(EvalResult<Result> result)
    {
        Assert.False(result.IsError, result.IsError ? KatLangError.FromEvalError(result.Error).Message : null);
        return SixRouteAgreement.Neutral(result.Value!);
    }

    [Theory]
    [InlineData(Unused)]
    [InlineData(Called)]
    [InlineData(Navigated)]
    [InlineData(ValueRead)]
    public async Task AHostDeclarationPositionsTheMaterializationFailureBeforeAnyBodyEffect(string block)
    {
        var (result, host) = await RunWithHostMember(block, 1, HostTarget(WrittenD));
        Assert.True(result.IsError);
        var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(result.Error.UnwrapContext());
        var diagnostic = Assert.Single(failure.Diagnostics);
        Assert.Equal((DiagnosticCode.ExplicitParametersRequireOutput, WrittenD), (diagnostic.Code, diagnostic.Span));
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal((KatLangErrorCode.ExplicitParametersRequireOutput, WrittenD), (error.Code, error.Span));
        Assert.Contains("This algorithm takes the implicit parameter 'x'", error.Message, StringComparison.Ordinal);
        Assert.Empty(host.Traces);
        Assert.Equal(1, host.Fetches);
    }

    [Theory]
    [InlineData(Unused)]
    [InlineData(Called)]
    [InlineData(Navigated)]
    [InlineData(ValueRead)]
    public async Task AnUnselectedHostMemberIsSilentWithOrWithoutItsDeclarationSpan(string block)
    {
        foreach (SourceSpan? declaration in new SourceSpan?[] { null, WrittenD })
        {
            var (result, host) = await RunWithHostMember(block, 0, HostTarget(declaration));
            Assert.Equal("0", Value(result));
            Assert.Empty(host.Traces);
            Assert.Equal(0, host.Fetches);
        }
    }

    [Theory]
    [InlineData(Unused, "7")]
    [InlineData(Navigated, "3")]
    public async Task APositionlessMemberAllowsTheBodyToRunWhenItsOutputIsUnused(string block, string expected)
    {
        var (result, host) = await RunWithHostMember(block, 1, HostTarget());
        Assert.Equal(expected, Value(result));
        Assert.Equal(["1"], host.Traces);
        Assert.Equal(1, host.Fetches);
    }

    [Fact]
    public async Task ACallToThePositionlessMemberFailsAtTheWrittenCallAfterTheEarlierEffect()
    {
        var (result, host) = await RunWithHostMember(Called, 1, HostTarget());
        Assert.True(result.IsError);
        Assert.IsType<EvalError.MissingOutput>(result.Error.UnwrapContext());
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal((KatLangErrorCode.MissingOutput, new SourceSpan(4, 9, 4, 13)), (error.Code, error.Span));
        Assert.Equal(["1"], host.Traces);
        Assert.Equal(1, host.Fetches);
    }

    [Fact]
    public async Task ABareValueDemand_ForThePositionlessMember_IsJudgedDuringEvaluation()
    {
        var (result, host) = await RunWithHostMember(ValueRead, 1, HostTarget());
        Assert.True(result.IsError);
        var arity = Assert.IsType<EvalError.ArityMismatch>(result.Error.UnwrapContext());
        Assert.Equal((1, 0), (arity.Expected, arity.Actual));
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal((KatLangErrorCode.ArityMismatch, new SourceSpan(4, 18, 4, 19)), (error.Code, error.Span));
        Assert.Equal(["1"], host.Traces);
        Assert.Equal(1, host.Fetches);
    }

    [Fact]
    public async Task NeitherACaptureSpanNorTheOpenTargetsSpanLocatesTheInference()
    {
        foreach (var target in new[] { HostTarget(pattern: new CaptureParameterPattern("x", WrittenD)), HostTarget(targetSpan: WrittenD) })
        {
            var (result, host) = await RunWithHostMember(Unused, 1, target);
            Assert.Equal("7", Value(result));
            Assert.Equal(["1"], host.Traces);
        }
    }

    // q58 P6 used a capture-free group. Vary only sharing and the declaring property's location.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task ASharedPatternAndItsUnsharedTwinAgreeWithAndWithoutALocation(bool shared)
    {
        ParameterPattern Group()
        {
            var left = new ListValueParameterPattern([]);
            return new ListValueParameterPattern([left, shared ? left : new ListValueParameterPattern([])]);
        }

        var (unlocated, host) = await RunWithHostMember(Unused, 1, HostTarget(pattern: Group()));
        Assert.Equal("7", Value(unlocated));
        Assert.Equal(["1"], host.Traces);

        var (located, quiet) = await RunWithHostMember(Unused, 1, HostTarget(WrittenD, Group()));
        Assert.True(located.IsError);
        var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(located.Error.UnwrapContext());
        var diagnostic = Assert.Single(failure.Diagnostics);
        Assert.Equal((DiagnosticCode.ExplicitParametersRequireOutput, WrittenD), (diagnostic.Code, diagnostic.Span));
        Assert.Empty(quiet.Traces);
    }

    [Theory]
    [InlineData("4")]
    [InlineData("M(n)")]
    [InlineData("M.a")]
    [InlineData(BareReader)]
    public async Task TheSourceEquivalentIsAlwaysPositionedAndOnlyADeferredUnitWaitsForSelection(string reader)
    {
        var block = $"{{ open {{ public M = {{ a, b = x, 1 }} }}\n    {reader} }}";
        var readsD = reader != "4";
        var host = new Host();
        var selected = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(Program(block, readsD, 1), host.Options(loads: true)));
        var error = Assert.Single(selected.Errors);
        Assert.Equal((KatLangErrorCode.ExplicitParametersRequireOutput, new SourceSpan(4, 36, 4, 37)), (error.Code, error.Span));
        Assert.Empty(host.Traces);
        Assert.Equal(1, host.Fetches);

        var quiet = new Host();
        var unselected = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(Program(block, readsD, 0), quiet.Options(loads: true)));
        Assert.Equal("0", unselected.ToDisplayString());
        Assert.Empty(quiet.Traces);
        Assert.Equal(0, quiet.Fetches);

        foreach (var selection in new[] { 0, 1 })
        {
            var eagerHost = new Host();
            var eager = Assert.IsType<RunResult.ParseFailure>(
                await KatLangEngine.RunAsync(Program(block, readsD, selection, deferred: false), eagerHost.Options(loads: false)));
            var parseError = Assert.Single(eager.Errors);
            Assert.Equal((KatLangErrorCode.ExplicitParametersRequireOutput, new SourceSpan(3, 36, 3, 37)), (parseError.Code, parseError.Span));
            Assert.Empty(eagerHost.Traces);
        }
    }

    [Theory]
    [InlineData("unused")]
    [InlineData("called")]
    [InlineData("bare")]
    [InlineData("navigated")]
    public async Task TheWholeHostTreeFailsAtTheGateWithoutACallerSpan(string use)
    {
        Expr row = use switch
        {
            "unused" => new Expr.Num(7),
            "called" => new Expr.Call(new Expr.Resolve("M"), new OutputBundle([new Expr.Num(1)])),
            "bare" => new Expr.Resolve("M"),
            "navigated" => new Expr.DotCall(new Expr.Resolve("M"), "V"),
            _ => throw new ArgumentOutOfRangeException(nameof(use)),
        };
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [HostTarget()], [], new OutputBundle([row])));
        foreach (var result in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
        {
            Assert.True(result.IsError);
            Assert.IsType<EvalError.ExplicitParametersRequireOutput>(result.Error);
            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(KatLangErrorCode.ExplicitParametersRequireOutput, error.Code);
            Assert.Null(error.Span);
        }
    }

    // The parser already checked any written parameter lists before a host could add one.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task AHostAddedWrittenListSkipsTheInferredListCheckEvenWithADeclaration(bool declared)
    {
        SourceSpan? declaration = declared ? WrittenD : null;
        var (unused, host) = await RunWithHostMember(Unused, 1, HostTarget(declaration, explicitList: true));
        Assert.Equal("7", Value(unused));
        Assert.Equal(["1"], host.Traces);
        var (called, caller) = await RunWithHostMember(Called, 1, HostTarget(declaration, explicitList: true));
        Assert.True(called.IsError);
        Assert.IsType<EvalError.MissingOutput>(called.Error.UnwrapContext());
        Assert.Equal(new SourceSpan(4, 9, 4, 13), called.Error.Span);
        Assert.Equal(["1"], caller.Traces);
    }
}
